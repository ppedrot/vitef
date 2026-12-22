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

Definition dom (a : V) : U := match a with sup X f fπ => X end.
Definition img (a : V) (x : dom a) : V := match a return dom a -> V with sup X f fπ => f end x.
Definition out (a : V) (x : dom a) : stack := match a return dom a -> stack with sup X f fπ => fπ end x.

Definition dual (A : stack -> Prop) (t : term) : Prop := forall π, A π -> bot ⟨t | π⟩.

Inductive interp_impl (A B : stack -> Prop) : stack -> Prop :=
| interp_impl_intro : forall t π, dual A t -> B π -> interp_impl A B (t · π).

Definition interp_mem (a b : V) (π : stack) : Prop :=
  match b with sup X f fπ => exists x, a = f x /\ π = fπ x end.

(*
Inductive interp_mem : forall (a b : V) (π : stack), Prop :=
| interp_mem_intro : forall (X : U) f fπ x, interp_mem (f x) (sup X f fπ) (fπ x).
*)

(** Extensional equality, as the bisimulation

    a ≈ b ≡ (∀x ε a) (∃y ε b) x ≈ y  ∧  (∀y ε b) (∃x ε a) x ≈ y

  with the relativized quantifiers (∀x ε a) φ ≡ ∀x (¬φ ⇒ x ε̸ a) and
  (∃y ε b) φ ≡ ¬∀y (φ ⇒ y ε̸ b), and up to a double negation. *)

Fixpoint interp_equal (a b : V) {struct a} : stack -> Prop :=
match a, b with
| sup X f fπ, sup Y g gπ =>
  let sub_l := fun π => exists x, interp_impl
    (fun π => exists y, interp_impl (interp_equal (f x) (g y)) (fun ρ => ρ = gπ y) π)
    (fun ρ => ρ = fπ x) π in
  let sub_r := fun π => exists y, interp_impl
    (fun π => exists x, interp_impl (interp_equal (f x) (g y)) (fun ρ => ρ = fπ x) π)
    (fun ρ => ρ = gπ y) π in
  interp_impl (interp_impl sub_l (interp_impl sub_r (fun _ => True))) (fun _ => True)
end.

Fixpoint interp (A : formula) (σ : nat -> V) : stack -> Prop :=
match A with
| fBot => fun π => True
| fForall A => fun π => exists a : V, interp A (scons a σ) π
| fImpl A B => interp_impl (interp A σ) (interp B σ)
| fMem x y => interp_mem (σ x) (σ y)
| fEqual x y => interp_equal (σ x) (σ y)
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

Lemma dual_interp_ext : forall A σ σ' t,
  (forall n, σ n = σ' n) -> dual (interp A σ) t -> dual (interp A σ') t.
Proof.
intros * Hσ rt π rπ.
eapply rt, interp_ext, rπ.
intros; auto.
Qed.

Lemma dual_interp_subst : forall A σ σ' t,
  dual (interp (subst_formula σ A) σ') t <-> dual (interp A (σ >> σ')) t.
Proof.
intros *; split; intros rt π rπ.
+ apply interp_subst in rπ; eauto.
+ apply rt, interp_subst; eauto.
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

Fixpoint fv_formula (A : formula) (n : nat) : Prop :=
match A with
| fBot => False
| fForall A => fv_formula A (S n)
| fImpl A B => fv_formula A n \/ fv_formula B n
| fMem x y => n = x \/ n = y
| fEqual x y => n = x \/ n = y
end.

Lemma interp_fv_ext : forall A σ σ' π,
  (forall n, fv_formula A n -> σ n = σ' n) -> interp A σ π -> interp A σ' π.
Proof.
induction A; intros σ σ' π Hσ rπ; cbn in *; auto.
+ destruct rπ as [x rπ]; exists x; eapply IHA; [|eauto].
  intros [|n]; eauto.
+ destruct rπ as [t π rt rπ]; constructor.
  - intros ρ rρ; eapply rt, IHA1; [|eauto].
    intros; symmetry; eauto.
  - eapply IHA2; [|eauto]; eauto.
+ rewrite <- (Hσ n); [|auto].
  rewrite <- (Hσ n0); auto.
+ rewrite <- (Hσ n); [|auto].
  rewrite <- (Hσ n0); auto.
Qed.

Lemma dual_interp_fv_ext : forall A σ σ' t,
  (forall n, fv_formula A n -> σ n = σ' n) -> dual (interp A σ) t -> dual (interp A σ') t.
Proof.
intros * Hσ rt π rπ.
eapply rt, interp_fv_ext, rπ.
intros; symmetry; auto.
Qed.

Lemma interp_env_unique : forall Σ σ τ n,
  interp_env Σ σ -> interp_env Σ τ -> n < length Σ -> σ n = τ n.
Proof.
induction Σ as [|X Σ]; intros * Hσ Hτ Hlen; cbn in *.
+ inversion Hlen.
+ destruct Hσ as [Hσ0 Hσ], Hτ as [Hτ0 Hτ], n as [|n].
  - congruence.
  - apply (IHΣ (shift >> σ) (shift >> τ)); auto.
    apply le_S_n in Hlen; assumption.
Qed.

Definition realizes (Σ : list V) (Γ : list formula) (A : formula) (t : term) :=
  forall σ γ π,
    interp_env Σ σ -> interp_ctx Γ γ σ -> interp A σ π -> bot ⟨subst_term γ t | π⟩.

Definition subtype (Σ : list V) (Γ : list formula) (A B : formula):=
  forall σ γ π,
    interp_env Σ σ -> interp_ctx Γ γ σ -> interp B σ π -> interp A σ π.

End Model.

Declare Scope context_scope.
Declare Scope formula_scope.

Delimit Scope context_scope with context.

Notation "Γ ,, A" := (cons A Γ%context) (at level 20, left associativity, A at next level) : context_scope.

Notation "[ Σ | Γ ⊢ t : A ]" := (realizes Σ%context Γ%context A t) (t at level 50, A at level 50, format "[  Σ  |  Γ  ⊢  t  :  A  ]").
Notation "[ Σ | Γ ⊢ A ≤ B ]" := (subtype Σ%context Γ%context A B) (at level 0, A at level 50, B at level 50, format "[  Σ  |  Γ  ⊢  A  ≤  B  ]").
Notation "p ∊ ⊥" := (bot p).
Notation "a ε[ π ] b" := (interp_mem a b π) (at level 70, no associativity, format "a  ε[  π  ]  b").

Class BotSpec {I : Instr} {IR : InstrReduction I} {F : Bot} := {
  bot_step : forall p q, step p q -> F q -> F p;
}.
