From ZFKrivine Require Import core unscoped Formula Lambda Machine Model Validity.

Import CombineNotations.

Definition fNot A := fImpl A fBot.
Definition fMemP x y := fImpl (fMem x y) fBot.
Definition fExists A := fNot (fForall (fNot A)).
Definition fAnd A B := fNot (fImpl A (fImpl B fBot)).
Definition fIff A B := fAnd (fImpl A B) (fImpl B A).

Definition tUnit {I : Instr} := tLambda (tRel 0).
Definition tExists {I : Instr} t := tLambda (tApp (tRel 0) (ren_term shift t)).
Definition tPair {I : Instr} t u := tLambda (tApp (tApp (tRel 0) (ren_term shift t)) (ren_term shift u)).
Definition tDelta {I : Instr} := tLambda (tLambda (tApp (tRel 0) (tApp (tApp (tRel 1) (tRel 1)) (tRel 0)))).
Definition tFix {I : Instr} := tApp tDelta tDelta.

Lemma subst_formula_compose : forall A σ σ',
  subst_formula σ (subst_formula σ' A) = subst_formula (σ' >> σ) A.
Proof.
intros; apply substSubst_formula.
Qed.

Lemma subst_ctx_nil : forall σ, subst_ctx σ nil = nil.
Proof.
reflexivity.
Qed.

Lemma subst_ctx_cons : forall Γ A σ, subst_ctx σ (Γ,, A)%context = ((subst_ctx σ Γ),, subst_formula σ A)%context.
Proof.
reflexivity.
Qed.

Lemma fForall_subst : forall A σ, subst_formula σ (fForall A) = fForall (subst_formula (up_ren σ) A).
Proof.
reflexivity.
Qed.

Lemma fImpl_subst : forall A B σ, subst_formula σ (fImpl A B) = fImpl (subst_formula σ A) (subst_formula σ B).
Proof.
reflexivity.
Qed.

Lemma fMem_subst : forall m n σ, subst_formula σ (fMem m n) = fMem (σ m) (σ n).
Proof.
reflexivity.
Qed.

Lemma fNot_subst : forall A σ, subst_formula σ (fNot A) = fNot (subst_formula σ A).
Proof.
reflexivity.
Qed.

Lemma fMemP_subst : forall m n σ, subst_formula σ (fMemP m n) = fMemP (σ m) (σ n).
Proof.
reflexivity.
Qed.

Lemma fExists_subst : forall A σ, subst_formula σ (fExists A) = fExists (subst_formula (up_ren σ) A).
Proof.
reflexivity.
Qed.

Lemma fAnd_subst : forall A B σ, subst_formula σ (fAnd A B) = fAnd (subst_formula σ A) (subst_formula σ B).
Proof.
reflexivity.
Qed.

Lemma fIff_subst : forall A B σ, subst_formula σ (fIff A B) = fIff (subst_formula σ A) (subst_formula σ B).
Proof.
reflexivity.
Qed.

Create Rewrite HintDb subst.

Hint Rewrite subst_formula_compose : subst.
Hint Rewrite subst_ctx_nil : subst.
Hint Rewrite subst_ctx_cons : subst.
Hint Rewrite fForall_subst : subst.
Hint Rewrite fImpl_subst : subst.
Hint Rewrite fMem_subst : subst.
Hint Rewrite fNot_subst : subst.
Hint Rewrite fMemP_subst : subst.
Hint Rewrite fExists_subst : subst.
Hint Rewrite fAnd_subst : subst.
Hint Rewrite fIff_subst : subst.

(** One-step unfolding of extensional equality:
    x ≈ y ⇔ ∀x' ((∀y' (x' ≈ y' ⇒ y' ε̸ y)) ⇒ x' ε̸ x) ∧ ∀y' ((∀x' (x' ≈ y' ⇒ x' ε̸ x)) ⇒ y' ε̸ y). *)
Definition fEqual_unfold m n :=
  fAnd
    (fForall (fImpl (fForall (fImpl (fEqual 1 0) (fMem 0 (S (S n))))) (fMem 0 (S m))))
    (fForall (fImpl (fForall (fImpl (fEqual 0 1) (fMem 0 (S (S m))))) (fMem 0 (S n)))).

Lemma interp_fEqual_unfold {I : Instr} {F : Bot} : forall m n σ π,
  interp (fEqual m n) σ π <-> interp (fEqual_unfold m n) σ π.
Proof.
intros m n σ π; cbn [interp fEqual_unfold fAnd fNot].
remember (σ m) as a; remember (σ n) as b.
destruct a as [X f fπ], b as [Y g gπ]; cbn [interp_equal].
assert (Hl : forall π,
  (exists x, interp_impl (fun π => exists y, interp_impl (interp_equal (f x) (g y)) (fun ρ => ρ = gπ y) π) (fun ρ => ρ = fπ x) π) <->
  interp (fForall (fImpl (fForall (fImpl (fEqual 1 0) (fMem 0 (S (S n))))) (fMem 0 (S m)))) σ π).
{ intros ρ; cbn; rewrite <- Heqa, <- Heqb; cbn; split.
  + intros (x&rρ); destruct rρ as [t ρ rt ->]; exists (f x); constructor; [|now exists x].
    intros ρ (d&rρ); destruct rρ as [u ρ ru (y&->&->)].
    apply rt; exists y; constructor; auto.
  + intros (c&rρ); destruct rρ as [t ρ rt (x&->&->)].
    exists x; constructor; [|reflexivity].
    intros ρ (y&rρ); destruct rρ as [u ρ ru ->]; apply rt.
    exists (g y); constructor; [auto|now exists y]. }
assert (Hr : forall π,
  (exists y, interp_impl (fun π => exists x, interp_impl (interp_equal (f x) (g y)) (fun ρ => ρ = fπ x) π) (fun ρ => ρ = gπ y) π) <->
  interp (fForall (fImpl (fForall (fImpl (fEqual 0 1) (fMem 0 (S (S m))))) (fMem 0 (S n)))) σ π).
{ intros ρ; cbn; rewrite <- Heqa, <- Heqb; cbn; split.
  + intros (y&rρ); destruct rρ as [t ρ rt ->]; exists (g y); constructor; [|now exists y].
    intros ρ (c&rρ); destruct rρ as [u ρ ru (x&->&->)].
    apply rt; exists x; constructor; auto.
  + intros (d&rρ); destruct rρ as [t ρ rt (y&->&->)].
    exists y; constructor; [|reflexivity].
    intros ρ (x&rρ); destruct rρ as [u ρ ru ->]; apply rt.
    exists (f x); constructor; [auto|now exists x]. }
split; intros rπ; destruct rπ as [t π rt _]; constructor; auto;
intros ρ rρ; apply rt; destruct rρ as [u ρ ru rρ]; destruct rρ as [v ρ rv _];
(constructor; [|constructor; [|constructor]]); intros ρ' rρ';
first [apply ru, Hl, rρ'|apply rv, Hr, rρ'].
Qed.

Ltac simpl_subst := autorewrite with subst.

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

Lemma realizes_forall_map : forall Σ Γ A B f t,
  [Σ | Γ ⊢ t : fForall A] -> (forall a, [Σ,, a | subst_ctx shift Γ ⊢ f : fImpl A B]) ->
  [Σ | Γ ⊢ tApp f t : fForall B].
Proof.
intros * rt rf.
apply realizes_forall_intro; intros a.
eapply realizes_app; [apply rf|].
now apply realizes_forall_elim.
Qed.

End Validity.
