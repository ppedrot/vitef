From ZFKrivine Require Import core unscoped Formula Lambda Machine.

Import CombineNotations.

Fixpoint subst_ctx (σ : nat -> nat) (Γ : list formula) :=
match Γ with
| nil => nil
| cons A Γ => cons (subst_formula σ A) (subst_ctx σ Γ)
end.

Class Bot {I : Instr} := {
  bot : process -> Prop;
}.

Coercion bot : Bot >-> Funclass.

Arguments bot {I Bot} : rename.

Section Model.

Context {I : Instr} {F : Bot}.

Definition U := Type.

Inductive V := sup : forall (X : U) (f : X -> V) (fπ : X -> stack), V.

Definition dual (A : stack -> Prop) (t : term) : Prop := forall π, A π -> bot ⟨t | π⟩.

Inductive interp_impl (A B : stack -> Prop) : stack -> Prop :=
| interp_impl_intro : forall t π, dual A t -> B π -> interp_impl A B (t · π).

Inductive interp_mem : forall (a b : V) (π : stack), Prop :=
| interp_mem_intro : forall (X : U) f fπ x, interp_mem (f x) (sup X f fπ) (fπ x).

(* TODO *)
Axiom interp_equal : forall (a b : V) (π : stack), Prop.

Fixpoint interp (A : formula) (σ : nat -> V) : stack -> Prop :=
match A with
| fBot => fun π => True
| fForall A => fun π => exists a : V, interp A (scons a σ) π
| fImpl A B => fun π => interp_impl (interp A σ) (interp B σ) π
| fMem x y => fun π => interp_mem (σ x) (σ y) π
| fEqual x y => fun π => interp_equal (σ x) (σ y) π
end.

Fixpoint interp_env (Σ : list V) (σ : nat -> V) : Prop := match Σ with
| nil => True
| cons a Σ => σ 0 = a /\  interp_env Σ (funcomp σ shift)
end.

Fixpoint interp_ctx (Γ : list formula) (γ : nat -> term) (σ : nat -> V) : Prop := match Γ with
| nil => True
| cons A Γ => dual (interp A σ) (γ 0) /\ interp_ctx Γ (funcomp γ shift) σ
end.

Lemma interp_ext : forall A σ σ' π,
  (forall n, σ n = σ' n) -> interp A σ π -> interp A σ' π.
Proof.
induction A; intros * Hσ rπ; cbn in *; eauto.
+ destruct rπ as [a rπ]; exists a.
  eapply IHA, rπ.
  intros [|n]; cbn; eauto.
+ destruct rπ as [t π rt rπ]; constructor.
  - intros ρ rρ; eapply rt, IHA1; eauto.
  - eapply IHA2; eauto.
+ now rewrite <- !Hσ.
+ now rewrite <- !Hσ.
Qed.

Lemma interp_subst : forall A σ σ' π,
  interp (subst_formula σ A) σ' π <-> interp A (σ >> σ') π.
Proof.
induction A; intros; cbn in *; split; eauto.
+ intros [a Ha]; exists a.
  eapply interp_ext, IHA; [|eassumption].
  intros [|n]; cbn; reflexivity.
+ intros [a Ha]; exists a.
  eapply IHA, interp_ext; [|eassumption].
  intros [|n]; cbn; reflexivity.
+ intros rπ; destruct rπ as [t π rt rπ]; constructor.
  - intros ρ rρ; now apply rt, IHA1.
  - now apply IHA2.
+ intros rπ; destruct rπ as [t π rt rπ]; constructor.
  - intros ρ rρ; now apply rt, IHA1.
  - now apply IHA2.
Qed.

Lemma interp_ctx_ext : forall Γ γ γ' σ,
  (forall n, γ n = γ' n) ->
  interp_ctx Γ γ σ -> interp_ctx Γ γ' σ.
Proof.
induction Γ; intros * Heq Hγ; cbn in *; eauto; split.
+ rewrite <- Heq; apply Hγ.
+ eapply IHΓ; [|apply Hγ].
  unfold funcomp; intros; apply Heq.
Qed.

Lemma interp_ctx_subst : forall Γ γ σ σ',
  interp_ctx (subst_ctx σ Γ) γ σ' <-> interp_ctx Γ γ (σ >> σ').
Proof.
induction Γ; intros; cbn in *; split; eauto.
+ intros [H0]; split; [|now apply IHΓ].
  intros π rπ; apply H0.
  now apply interp_subst.
+ intros [H0]; split; [|now apply IHΓ].
  intros π rπ; apply H0.
  now apply interp_subst.
Qed.

Definition realizes (Σ : list V) (Γ : list formula) (A : formula) (t : term) :=
  forall σ γ π,
    interp_env Σ σ -> interp_ctx Γ γ σ -> interp A σ π -> bot ⟨subst_term γ t | π⟩.

End Model.

Declare Scope context_scope.
Declare Scope formula_scope.

Delimit Scope context_scope with context.

Notation "Γ ,, A" := (cons A Γ%context) (at level 20, A at next level) : context_scope.

Notation "[ Σ | Γ ⊢ t : A ]" := (realizes Σ%context Γ%context A t) (t at level 50, A at level 50, format "[  Σ  |  Γ  ⊢  t  :  A  ]").
Notation "p ∊ ⊥" := (bot p).

Class BotSpec {I : Instr} {IR : InstrReduction I} {F : Bot} := {
  bot_step : forall p q, step p q -> F q -> F p;
}.

Section Validity.

Context {I IR F} {BS : @BotSpec I IR F}.

Lemma realizes_lam : forall Σ Γ A B t, [ Σ | Γ,, A ⊢ t : B ] -> [ Σ | Γ ⊢ tLambda t : fImpl A B ].
Proof.
intros * rt σ γ π rσ rγ rπ; cbn.
destruct rπ as [u π ru rπ].
eapply bot_step; [constructor|].
rewrite substSubst_term.
eapply rt; try eassumption; split.
+ apply ru.
+ eapply interp_ctx_ext; [|eassumption].
  cbn; intros n; unfold funcomp.
  rewrite renSubst_term; unfold funcomp; cbn.
  symmetry; apply idSubst_term; reflexivity.
Qed.

Lemma realizes_app : forall Σ Γ A B t u, [ Σ | Γ ⊢ t : fImpl A B ] -> [ Σ | Γ ⊢ u : A ] -> [ Σ | Γ ⊢ tApp t u : B ].
Proof.
intros * rt ru σ π γ rσ rγ rπ; cbn.
eapply bot_step; [constructor|].
eapply rt with σ; cbn; try assumption.
constructor.
+ intros ρ; now apply ru.
+ now apply rπ.
Qed.

Lemma realizes_cc : forall Σ Γ A, [ Σ | Γ ⊢ tCallcc : fImpl (fImpl (fImpl A fBot) fBot) A ].
Proof.
intros * σ γ π rσ rγ rπ; cbn.
destruct rπ as [t π rt rπ].
eapply bot_step; [constructor|].
apply rt; constructor; [|constructor].
intros ρ rρ; destruct rρ as [r ρ rr rρ].
eapply bot_step; [constructor|].
now apply rr.
Qed.

Lemma realizes_forall_elim : forall Σ Γ A t a, [ Σ | Γ ⊢ t : fForall A ] -> [ Σ,, a | subst_ctx shift Γ ⊢ t : A ].
Proof.
intros * rt σ γ π rσ rγ rπ; cbn in *.
destruct rσ as [Ha rσ].
apply (rt (shift >> σ)); try assumption.
+ now apply interp_ctx_subst.
+ exists a; eapply interp_ext; [|eassumption].
  intros [|n]; eauto.
Qed.

Lemma realizes_forall_intro : forall Σ Γ A t, (forall a, [ Σ,, a | subst_ctx shift Γ ⊢ t : A]) -> [ Σ | Γ ⊢ t : fForall A ].
Proof.
intros * rt σ γ π rσ rγ rπ; cbn in *.
destruct rπ as [a rπ].
eapply (rt a) with (σ := a .: σ); cbn.
+ now eauto.
+ apply interp_ctx_subst; eassumption.
+ eassumption.
Qed.

Lemma realizes_exfalso : forall Σ Γ A, [Σ | Γ ⊢ tLambda (tRel 0) : fImpl fBot A].
Proof.
intros * σ γ π rσ rγ rπ; cbn in *.
destruct rπ as [u π ru rπ].
eapply bot_step; [constructor|]; cbn.
now apply ru.
Qed.

End Validity.
