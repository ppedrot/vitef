From ZFKrivine Require Import core unscoped Formula Lambda Machine Model.

Import CombineNotations.

Section Validity.

Context {I IR F} {BS : @BotSpec I IR F}.

Lemma realizes_var : forall Σ Γ A n, List.nth_error Γ n = Some A -> [ Σ | Γ ⊢ tRel n : A ].
Proof.
intros Σ Γ A n; revert Σ Γ A; induction n as [|n];
intros * rn σ γ π rσ rγ rπ; cbn in *.
+ destruct Γ as [|X Γ]; [congruence|]; cbn in *.
  injection rn; intros; subst X; now apply rγ.
+ destruct Γ as [|X Γ]; [congruence|]; cbn in *.
  assert (rr : [ Σ | Γ ⊢ tRel n : A ]) by eauto.
  apply (rr σ (shift >> γ) π); eauto.
  apply rγ.
Qed.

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

Lemma realizes_subtype : forall Σ Γ A B t, [ Σ | Γ ⊢ A ≤ B ] -> [ Σ | Γ ⊢ t : A ] -> [ Σ | Γ ⊢ t : B ].
Proof.
intros * HAB rt.
intros σ γ π rσ rγ rπ; cbn in *.
eapply rt; try eassumption.
eapply HAB; eassumption.
Qed.

Lemma subtype_forall_impl : forall Σ Γ A B, [ Σ | Γ ⊢ fForall (fImpl (subst_formula shift A) B) ≤ fImpl A (fForall B) ].
Proof.
intros * σ γ π rσ rγ rπ; cbn in *.
destruct rπ as [t π rt [a rπ]].
exists a; constructor; [|assumption].
intros ρ rρ; apply rt.
apply -> interp_subst in rρ; apply rρ.
Qed.

Lemma subtype_impl_forall : forall Σ Γ A B, [ Σ | Γ ⊢ fImpl A (fForall B) ≤ fForall (fImpl (subst_formula shift A) B) ].
Proof.
intros * σ γ π rσ rγ rπ; cbn in *.
destruct rπ as [a rπ], rπ as [t π rt rπ].
constructor; [|now exists a].
intros ρ rρ; apply rt.
apply interp_subst, rρ.
Qed.

End Validity.
