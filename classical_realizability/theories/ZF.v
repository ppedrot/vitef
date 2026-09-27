From ZFKrivine Require Import core unscoped Formula Lambda Machine Model Validity Macros.

Import CombineNotations.

Section Validity.

Context {I IR F} {BS : @BotSpec I IR F}.

(* (∀x. (∀y. φ{y} → y ε̷ x) → ¬φ{x}) → (∀x. ¬φ{x}) *)
Lemma vfoundation_aux : forall Σ Γ φ,
  [Σ | Γ ⊢ tFix : fImpl (fForall (fImpl (fForall (fImpl (subst_formula (up_ren shift) φ) (fMem 0 1))) (fNot φ))) (fForall (fNot φ))].
Proof.
intros * σ γ π rσ rγ rπ; cbn - [tFix] in *.
change (subst_term γ tFix) with tFix.
destruct rπ as [t π rt rπ].
destruct rπ as [a rπ].
revert π rπ.
(* destruct rπ as [u π ru _]. *)
(* revert t u π rt ru. *)
induction a as [X f IHf fπ].
(* intros t u π rt ru. *)
intros π rπ.
unfold tFix; eapply bot_step; [constructor|].
unfold tDelta at 1; eapply bot_step; [constructor|]; cbn; eapply bot_step; [constructor|]; cbn.
eapply bot_step; [constructor|].
change ⟨t | (tApp tFix t) · π⟩ ∊ ⊥.
apply rt; clear rt.
eexists (sup X f fπ).
constructor; [|auto].
intros ρ rρ; eapply bot_step; [constructor|].
destruct rρ as [a rρ].
destruct rρ as [u ρ ru rρ]; cbn in *.
destruct rρ as (x&?&?); subst.
apply (IHf x); constructor; [|auto].
apply -> dual_interp_subst in ru; cbn in *.
eapply dual_interp_ext; [|exact ru].
intros [|n]; reflexivity.
Qed.

Definition vcompr (a : V) (P : V -> stack -> Prop) :=
  match a with sup X f fπ =>
    sup {x : X & { π : stack | interp_impl (P (f x)) (interp_mem (f x) a) π }}
      (fun p => f (projT1 p)) (fun p => proj1_sig (projT2 p))
  end.

Lemma vcompr_spec : forall a P φ,
  (forall σ π, P (σ 0) π <-> interp φ σ π) ->
  [ nil,, a,, vcompr a P | nil ⊢
    tPair (tLambda (tPair
      (tLambda (tApp (tRel 1) (tLambda (tRel 1))))
      (tApp tCallcc (tLambda (tApp (tRel 1) (tRel 0))))))
        (tLambda (tLambda (tApp (tRel 1) (tLambda (tLambda (tApp (tRel 1) (tApp (tRel 2) (tRel 0)))))))) :
    fForall (fIff (fMemP 0 1) (fAnd (fMemP 0 2) φ)) ].
Proof.
intros * Hφ; apply realizes_forall_intro; intros b.
apply realizes_and_intro; apply realizes_lam; [apply realizes_and_intro|].
+ eapply realizes_lam.
  eapply realizes_app; [eapply realizes_var; reflexivity|].
  eapply realizes_mem; try reflexivity.
  intros σ γ π rσ rγ rπ; cbn in *.
  destruct rσ as (σ0&σ1&?&?); cbn in *. subst.
  destruct rγ as (r0&_&?).
  unfold funcomp, shift in *; cbn in *.
  remember (σ 2) as a in *; destruct a as [X f]; cbn in rπ.
  destruct rπ as [(x&ρ&rρ) [Heq]]; cbn in *; subst ρ.
  destruct rρ as [t π rt rπ]; cbn in *; subst.
  destruct rπ as (x'&?&?); subst π.
  eapply bot_step; [constructor|]; cbn.
  unfold funcomp; rewrite renSubst_term.
  rewrite idSubst_term; [|auto].
  apply r0; exists x'; split; congruence.
+ eapply realizes_app; [eapply realizes_cc|].
  eapply realizes_lam.
  eapply realizes_app; [eapply realizes_var; reflexivity|].
  eapply realizes_mem; try reflexivity.
  intros σ γ π rσ rγ rπ; cbn in *.
  destruct rσ as (σ0&σ1&?&?); cbn in *; subst.
  destruct rγ as (r0&_&?).
  unfold funcomp, shift in *; cbn in *.
  remember (σ 2) as a in *; destruct a as [X f]; cbn in rπ.
  destruct rπ as [(x&ρ&rρ) [Heq]].
  destruct rρ as [t ρ rt rρ]; cbn in *; subst.
  destruct rρ as (x'&?&?); subst.
  apply r0; constructor; [|auto].
  intros ρ rρ; apply rt; rewrite <- Heq; apply Hφ, rρ.
+ eapply realizes_lam.
  eapply realizes_app; [eapply realizes_var; reflexivity|].
  eapply realizes_lam, realizes_lam.
  eapply realizes_app; [eapply realizes_var; reflexivity|].
  eapply realizes_mem; try reflexivity.
  intros σ γ π rσ rγ rπ; cbn in *.
  destruct rσ as (σ0&σ1&?&?); cbn in *; subst.
  destruct rγ as (r0&_&r2&_&?).
  unfold funcomp, shift in *; cbn in *.
  rewrite σ1 in *; cbn in *.
  remember (σ 2) as a in *; destruct a as [X f]; cbn in rπ.
  destruct rπ as [x [Heq]]; subst.
  eapply bot_step; [constructor|].
  apply r2; cbn.
  unshelve econstructor.
  - exists x, (γ 0 · fπ x).
    constructor; cbn; [|eauto].
    intros ρ rρ; apply r0, Hφ.
    now rewrite Heq.
  - cbn; split; auto.
Qed.

Definition vpair (a b : V) : V := sup (prod bool stack) (fun x => if fst x then a else b) snd.

Lemma vpair_spec : forall a b, [ nil,, a,, b,, vpair a b | nil ⊢ tPair tUnit tUnit : fAnd (fMemP 2 0) (fMemP 1 0) ].
Proof.
intros *; apply realizes_and_intro.
+ eapply realizes_memP; try reflexivity.
  intros σ γ π rσ rγ; cbn in *.
  destruct rσ as (Hp&Hb&Ha&?); unfold shift, funcomp in *; subst.
  exists (true, π); cbn; auto.
+ eapply realizes_memP; try reflexivity.
  intros σ γ π rσ rγ; cbn in *.
  destruct rσ as (Hp&Hb&Ha&?); unfold shift, funcomp in *; subst.
  exists (false, π); cbn; auto.
Qed.

Definition vunion (a : V) : V :=
  sup {x : dom a & dom (img a x)} (fun p => img (img a (projT1 p)) (projT2 p))
    (fun p => out (img a (projT1 p)) (projT2 p)).

Lemma vunion_spec : forall a,
  [ nil,, a,, vunion a | nil ⊢
    tLambda (tLambda (tLambda (tApp (tRel 2) (tApp (tRel 1) (tRel 0))))) :
    fForall (fImpl (fMemP 0 2) (fForall (fImpl (fMemP 0 1) (fMemP 0 2)))) ].
Proof.
intros *.
apply realizes_forall_intro; intros b; cbn.
apply realizes_lam.
apply realizes_forall_intro; intros c; cbn.
do 2 apply realizes_lam.
unfold Core.subst_term, shift; cbn.
eapply realizes_app; [eapply realizes_var; reflexivity|].
eapply realizes_mem; try reflexivity.
intros σ γ π rσ rγ rπ; cbn in *.
destruct rσ as (σ0&σ1&σ2&σ3&?); cbn in *; subst.
destruct rγ as (r0&r1&r2&_).
unfold funcomp, shift in *; cbn in *.
apply interp_mem_spec in rπ; destruct rπ as (x&Hσ1&?); subst π.
eapply bot_step; [constructor|].
cbn; eapply r1.
constructor; [|auto].
intros ρ rρ.
apply interp_mem_spec in rρ; destruct rρ as (y&?&?); subst ρ.
apply r0, interp_mem_spec; rewrite σ2; cbn.
unshelve eexists; [exists x|].
+ rewrite <- Hσ1; exact y.
+ cbn; split.
  - destruct Hσ1; cbn; auto.
  - destruct Hσ1; cbn; auto.
Qed.

Definition vsubpow (X : U) (f : X -> V) (fπ : X -> stack) (P : X -> stack -> Prop) : V :=
  sup {x : X & {π : stack | P x π}} (fun p => f (projT1 p)) (fun p => proj1_sig (projT2 p)).

Definition vpower (a : V) :=
  match a with sup X f fπ =>
    sup (prod (X -> stack -> Prop) stack) (fun P => vsubpow X f fπ (fst P)) snd
  end.

Lemma vpower_spec : forall a,
  [ nil,, a,, vpower a | nil ⊢
    tExists (tPair
      tUnit
      (tPair
        (tLambda (tPair (tLambda (tApp (tRel 1) (tLambda (tApp (tRel 0) (tRel 1)))))
          (tLambda (tApp (tRel 1) (tLambda (tRel 1))))))
        (tLambda (tLambda (tApp (tRel 1) (tLambda (tLambda (tApp (tRel 0) (tApp (tRel 2) (tRel 1)))))))))) :
    fForall (fExists (fAnd (fMemP 0 2)
      (fForall (fIff (fMemP 0 1) (fAnd (fMemP 0 2) (fMemP 0 4)))))) ].
Proof.
intros.
destruct a as [X f fπ].
apply realizes_forall_intro; intros b.
pose (v := vsubpow X f fπ (fun x π =>
  interp_impl (interp_impl (interp_mem (f x) b) (fun π => True)) (interp_mem (f x) (sup X f fπ)) π)).
eapply realizes_exists_intro with v.
eapply realizes_and_intro.
+ eapply realizes_memP; try reflexivity.
  intros σ γ π rσ rγ.
  cbn in *.
  destruct rσ as (?&?&?&?&?); cbn in *; subst.
  unfold funcomp, shift in *; cbn in *.
  eexists (_, π); split; reflexivity.
+ apply realizes_forall_intro; intros c.
  apply realizes_and_intro; [apply realizes_lam, realizes_and_intro; cbn|].
  - eapply realizes_lam.
    eapply realizes_app; [eapply realizes_var; reflexivity|].
    eapply realizes_mem; try reflexivity.
    intros σ γ π rσ rγ rπ; cbn in *.
    destruct rσ as (σ0&σ1&?&?&?&_); cbn in *; subst.
    destruct rγ as (r0&r1&_).
    unfold funcomp, shift in *; cbn in *.
    destruct rπ as [(x&ρ&rρ) [Hσ0]]; cbn in *; subst ρ.
    destruct rρ as [t π rt rπ]; cbn in *.
    destruct rπ as (x'&?&?); subst.
    eapply bot_step; [constructor|]; cbn.
    eapply bot_step; [constructor|]; cbn.
    apply rt; constructor; [|auto].
    intros ρ rρ.
    rewrite renSubst_term; cbn.
    rewrite idSubst_term; [|auto].
    apply r0.
    now rewrite Hσ0.
  - eapply realizes_lam.
    eapply realizes_app; [eapply realizes_var; reflexivity|].
    eapply realizes_mem; try reflexivity.
    intros σ γ π rσ rγ rπ; cbn in *.
    destruct rσ as (σ0&σ1&σ2&σ3&σ4&_); cbn in *; subst.
    destruct rγ as (r0&r1&_).
    unfold funcomp, shift in *; cbn in *.
    destruct rπ as [(x&ρ&rρ) [Hσ0]]; cbn in *; subst ρ.
    destruct rρ as [t π rt rπ]; cbn in *.
    destruct rπ as (x'&?&?); subst.
    eapply bot_step; [constructor|].
    rewrite renSubst_term; cbn.
    rewrite idSubst_term; [|auto].
    apply r0.
    rewrite Hσ0, σ4; cbn; eauto.
  - apply realizes_lam, realizes_lam.
    eapply realizes_app; [apply realizes_var; reflexivity|].
    apply realizes_lam, realizes_lam.
    eapply realizes_app; [apply realizes_var; reflexivity|].
    eapply realizes_mem; try reflexivity.
    intros σ γ π rσ rγ rπ; cbn in *.
    destruct rσ as (σ0&σ1&σ2&σ3&σ4&_); cbn in *; subst.
    destruct rγ as (_&r1&r2&_&?); cbn in *.
    unfold funcomp, shift in *; cbn in *.
    destruct rπ as (x&?&?).
    eapply bot_step; [constructor|].
    apply r2; rewrite σ1; cbn.
    unshelve eexists; [exists x, (γ 1 · π)|split; cbn; auto].
    cbn; constructor; cbn; [|now eauto].
    rewrite <- H0; apply r1.
Qed.

Definition vcoll (a : V) (P : dom a -> term -> V) : V :=
  sup (prod (dom a) term) (fun p => P (fst p) (snd p)) (fun p => out a (fst p)).
(* vcoll a φ := { d : V | forall c : dom a, forall t : term, ⊩ t : φ{img a c, d} *)

(* [P] is such that [⊢ xεa → (∃y. φ{x, y}) → φ{x, P x t}] *)
Definition reflectf Σ a (P : dom a -> term -> V) (φ : formula) : Prop :=
  (forall (x : dom a) σ c t, interp_env Σ σ -> dual (interp φ (c .: (img a x .: σ))) t -> dual (interp φ (P x t .: (img a x .: σ))) t).

Lemma vcoll_spec_aux : forall Σ Γ a (P : dom a -> term -> V) φ (τ := Core.up_term_term (Core.up_term_term (shift >> shift))),
  reflectf Σ a P φ ->
  [ Σ,, a,, vcoll a P | Γ ⊢ tUnit :
    fForall (fImpl (fForall (fImpl (subst_formula τ φ) (fMem 0 2))) (fForall (fImpl (subst_formula τ φ) (fMem 1 3)))) ].
Proof.
intros * HP.
apply realizes_forall_intro; intros b.
apply realizes_lam.
eapply realizes_subtype; [|apply realizes_var; reflexivity].
intros σ γ π rσ rγ rπ; cbn in *.
destruct rσ as (σ0&σ1&σ2&?); cbn in *.
destruct rγ as (_&?); cbn in *.
unfold funcomp, shift in *; cbn in *.
destruct rπ as [c rπ].
destruct rπ as [t π rt rπ].
rewrite σ2 in rπ; apply interp_mem_spec in rπ.
destruct rπ as (x&Hσ0&?); subst.
exists (P x t); constructor.
+ apply dual_interp_subst.
  apply -> dual_interp_subst in rt.
  eapply dual_interp_ext, HP with (σ := shift >> shift >> shift >> σ), dual_interp_ext, rt.
  - intros [|[|]]; cbn; [reflexivity| |]; auto.
  - cbn; auto.
  - intros [|[|]]; cbn; [reflexivity| |]; auto.
+ rewrite σ1; cbn; exists (x, t); auto.
Qed.

Definition em := forall A, A + (A -> False).

Lemma pick_reflectf {em : em} : forall Σ a φ,
  (forall n, fv_formula φ (S (S n)) -> n < length Σ) ->
  {P : dom a -> term -> V | reflectf Σ a P φ}.
Proof.
intros Σ a φ Hφ.
unfold reflectf.
pose (v₀ := sup False (False_rect _) (False_rect _)).
assert (dp : forall (P : V -> Prop), {b | (exists c, P c) -> P b}).
{ intros P.
  destruct (em {b | P b}) as [[b]|k].
  + exists b; intuition.
  + exists v₀; intros [c Hc]; destruct (em (P v₀)); [auto|].
    elim k; exists c; auto. }
pose (Q := fun (x : dom a) (t : term) (p : V) =>
  forall (c := p) σ, interp_env Σ σ -> dual (interp φ (c .: (img a x .: σ))) t).
assert (f : forall (x : dom a) (t : term), {b | (exists c, Q x t c) -> Q x t b}).
{ intros x t; apply dp. }
exists (fun x t => proj1_sig (f x t)).
intros x σ c t rσ rt.
destruct (f x) as [b Hb]; cbn in *.
apply Hb; [|auto]; exists c; unfold Q.
intros τ rτ; eapply dual_interp_fv_ext; [|apply rt].
intros [|[|n]] Hn; auto; cbn.
apply Hφ in Hn; eapply interp_env_unique; eauto.
Qed.

Lemma vcoll_spec : forall Σ a (P : dom a -> term -> V) φ (τ := Core.up_term_term (Core.up_term_term (shift >> shift))),
  reflectf Σ a P φ ->
  [Σ,, a,, vcoll a P | nil ⊢
    tLambda (tContra (tLambda (tLambda (tApp (tRel 2)
      (tApp (tApp tUnit (tApp (tLambda (tLambda (tApp tCallcc (tLambda (tApp (tRel 2) (tPair (tRel 0) (tRel 1))))))) (tRel 1))) (tRel 0)))))) :
      fForall (fImpl (fMemP 0 2) (fImpl (fExists (subst_formula τ φ)) (fExists (fAnd (fMemP 0 2) (subst_formula τ φ))))) ].
Proof.
intros * HP.
eapply realizes_forall_intro; intros b; cbn.
apply realizes_lam.
unfold fExists; apply realizes_contrapositive.
apply realizes_lam. apply realizes_forall_intro; intros c; apply realizes_lam; simpl_subst.
eapply realizes_app with (fMem 1 3); [eapply realizes_var; reflexivity|].
match goal with [ |- [_ | ?Γ ⊢ _ : _ ] ] =>
assert (prf : [Σ,, a,, vcoll a P | nil ⊢ tUnit : fForall (fImpl (fForall (fImpl (subst_formula τ φ) (fMem 0 2))) (fForall (fImpl (subst_formula τ φ) (fMem 1 3)))) ])
end.
{ apply vcoll_spec_aux; auto. }
eapply realizes_forall_elim with (a := b) in prf.
autorewrite with subst in prf.
eapply realizes_subtype in prf; [|apply subtype_impl_forall].
eapply realizes_forall_elim with (a := c) in prf.
autorewrite with subst in prf.
eapply realizes_app; [eapply realizes_app|].
+ do 3 (change tUnit with (ren_term shift tUnit); eapply realizes_wkn).
  apply prf.
+ clear prf.
  eapply realizes_forall_map; [eapply realizes_var; reflexivity|].
  intros d; simpl_subst.
  do 2 apply realizes_lam.
  eapply realizes_app; [apply realizes_cc|].
  apply realizes_lam.
  eapply realizes_app; [apply realizes_var; reflexivity|].
  eapply realizes_and_intro.
  - eapply realizes_var; reflexivity.
  - eapply realizes_var; reflexivity.
+ apply realizes_var; reflexivity.
Qed.

(* (forall x ε a, exists y ε b, φ{x, y}) -> exists f, forall x ε a, φ{x, f x} *)
(* (forall x ε a, exists y ε b, φ{x, y}) <-> (forall x, (forall y, φ{x, y} -> y ε̷ b) -> x ε̷ a) *)
Lemma vchoice : forall a b φ XXX,
  [nil,, a,, b | nil ⊢ tLambda XXX : fImpl (fForall (fImpl (fForall (fImpl φ (fMem 0 1))) (fMem 0 2))) fBot].
Proof.
intros *.
apply realizes_lam.
intros σ γ π rσ rγ rπ.
destruct rσ as (σ0&σ1&?); cbn in *.
destruct rγ as (r0&?); cbn in *.
unfold funcomp, shift in *; cbn in *.
Abort.

End Validity.
