From ZFKrivine Require Import core unscoped Formula Lambda Machine Model Validity.

Import CombineNotations.

Definition dom {I : Instr} (a : V) : U := match a with sup X f fπ => X end.
Definition img {I : Instr} (a : V) (x : dom a) : V := match a return dom a -> V with sup X f fπ => f end x.
Definition out {I : Instr} (a : V) (x : dom a) : stack := match a return dom a -> stack with sup X f fπ => fπ end x.

Definition fNot A := fImpl A fBot.
Definition fMemP x y := fImpl (fMem x y) fBot.
Definition fExists A := fNot (fForall (fNot A)).
Definition fAnd A B := fNot (fImpl A (fImpl B fBot)).
Definition fIff A B := fAnd (fImpl A B) (fImpl B A).

Definition tUnit {I : Instr} := tLambda (tRel 0).
Definition tExists {I : Instr} t := tLambda (tApp (tRel 0) (ren_term shift t)).
Definition tPair {I : Instr} t u := tLambda (tApp (tApp (tRel 0) (ren_term shift t)) (ren_term shift u)).

Section Validity.

Context {I IR F} {BS : @BotSpec I IR F}.

Lemma realizes_wkn : forall Σ Γ A X t,
  [ Σ | Γ ⊢ t : A ] -> [ Σ | Γ,, X ⊢ ren_term shift t : A ].
Proof.
intros * rt σ γ π rσ rγ rπ; cbn in *.
destruct rγ as [r0 rγ].
rewrite renSubst_term; eapply rt; eauto.
Qed.

Lemma realizes_exists_intro : forall Σ Γ A t a,
  [ Σ,, a | subst_ctx shift Γ ⊢ t : A] -> [ Σ | Γ ⊢ tExists t : fExists A ].
Proof.
intros * rt.
eapply realizes_lam.
intros σ γ π rσ rγ rπ; cbn in *.
destruct rγ as [r0 rγ].
eapply bot_step; [constructor|].
apply r0; exists a; constructor; [|auto].
intros ρ rρ; rewrite renSubst_term; eapply rt with (σ := a .: σ).
- constructor; auto.
- apply interp_ctx_subst, rγ.
- auto.
Qed.

Lemma realizes_and_intro : forall Σ Γ A B t u,
  [ Σ | Γ ⊢ t : A ] -> [ Σ | Γ ⊢ u : B ] ->
  [ Σ | Γ ⊢ tPair t u : fAnd A B ].
Proof.
intros * rt ru.
apply realizes_lam.
eapply realizes_app; [|apply realizes_wkn; eassumption].
eapply realizes_app; [|apply realizes_wkn; eassumption].
apply realizes_var; reflexivity.
Qed.

Lemma interp_mem_spec : forall a b π,
  interp_mem a b π <-> exists x : dom b, a = img b x /\ π = out b x.
Proof.
intros a [X f fπ]; split; cbn; auto.
Qed.

Lemma interp_env_mem : forall Σ σ n a,
  List.nth_error Σ n = Some a -> interp_env Σ σ -> σ n = a.
Proof.
intros Σ σ n; revert Σ σ; induction n as [|n]; intros * rn rσ.
+ destruct Σ as [|x Σ]; cbn in *; [congruence|].
  injection rn; intros; subst x; apply rσ.
+ destruct Σ as [|x Σ]; cbn in *; [congruence|].
  eapply IHn with (σ := shift >> σ); [eauto|eapply rσ].
Qed.

Lemma realizes_mem : forall Σ Γ m n a b t,
  List.nth_error Σ m = Some a ->
  List.nth_error Σ n = Some b ->
  (forall σ γ π, interp_env Σ σ -> interp_ctx Γ γ σ -> interp_mem a b π -> ⟨subst_term γ t | π⟩ ∊ ⊥) ->
  [ Σ | Γ ⊢ t : fMem m n ].
Proof.
intros * ra rb H σ γ π rσ rγ rπ; cbn in *.
assert (Ha : σ m = a) by (eapply interp_env_mem; eauto).
assert (Hb : σ n = b) by (eapply interp_env_mem; eauto).
rewrite Ha, Hb in rπ; destruct b as [X f fπ]; cbn in rπ.
destruct rπ as (x&?&?); subst π.
eapply H; try eassumption.
exists x; eauto.
Qed.

Lemma realizes_memP : forall Σ Γ m n a b,
  List.nth_error Σ m = Some a ->
  List.nth_error Σ n = Some b ->
  (forall σ γ π, interp_env Σ σ -> interp_ctx Γ γ σ -> interp_mem a b π) -> [ Σ | Γ ⊢ tUnit : fMemP m n ].
Proof.
intros * ra rb H σ γ π rσ rγ rπ; cbn in *.
destruct rπ as [t π rt rπ].
eapply bot_step; [constructor|]; cbn.
apply rt.
replace (σ m) with a by (symmetry; eapply interp_env_mem; eassumption).
replace (σ n) with b by (symmetry; eapply interp_env_mem; eassumption).
eapply H; eassumption.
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

Definition tContra t := tLambda (tLambda (tApp (tRel 1) (tApp (ren_term (shift >> shift) t) (tRel 0)))).

Lemma realizes_contrapositive : forall Σ Γ A B t,
  [Σ | Γ ⊢ t : fImpl A B] ->
  [Σ | Γ ⊢ tContra t : fImpl (fNot B) (fNot A)].
Proof.
intros * rt.
do 2 apply realizes_lam.
eapply realizes_app; [apply realizes_var; reflexivity|].
eapply realizes_app; [|apply realizes_var; reflexivity].
rewrite <- renRen_term.
now do 2 eapply realizes_wkn.
Qed.

Lemma realizes_inst : forall Σ Γ A a t,
  [Σ | Γ ⊢ t : A] -> [Σ,, a | subst_ctx shift Γ ⊢ t : subst_formula shift A].
Proof.
intros * rt σ γ π rσ rγ rπ.
apply rt with (σ := shift >> σ).
+ apply rσ.
+ now apply interp_ctx_subst.
+ now apply interp_subst.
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

End Validity.
