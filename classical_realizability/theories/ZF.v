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

(* [P] is such that [⊢ ∀xεa. φ{x, P x}] *)
Definition reflectf Σ a (P : dom a -> term -> V) (φ : formula) : Prop :=
  (forall (x : dom a) σ c t, interp_env Σ σ -> dual (interp φ (c .: (img a x .: σ))) t -> dual (interp φ (P x t .: (img a x .: σ))) t).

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

Definition em := forall A, A + (A -> False).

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

Lemma vcoll_spec : forall Σ a (P : dom a -> term -> V) φ XXX (τ := Core.up_term_term (Core.up_term_term (shift >> shift))),
  reflectf Σ a P φ ->
  [Σ,, a,, vcoll a P | nil ⊢
    tLambda (tContra (tLambda (tLambda (tApp (tRel 2) (tApp (tApp (tApp tUnit XXX) XXX) XXX))))) :
      fForall (fImpl (fMemP 0 2) (fImpl (fExists (subst_formula τ φ)) (fExists (fAnd (fMemP 0 2) (subst_formula τ φ))))) ].
Proof.
intros * HP.
eapply realizes_forall_intro; intros b.
apply realizes_lam.
unfold fExists; apply realizes_contrapositive.
apply realizes_lam, realizes_forall_intro; intros c; apply realizes_lam.
match goal with [ |- [_ | ?Γ ⊢ _ : _ ] ] =>
assert (prf : [Σ,, a,, vcoll a P | Γ ⊢ tUnit : fForall (fImpl (fForall (fImpl (subst_formula τ φ) (fMem 0 2))) (fForall (fImpl (subst_formula τ φ) (fMem 1 3)))) ])
end.
{ apply vcoll_spec_aux; auto. }
apply realizes_inst with (a := b) in prf.
apply realizes_inst with (a := c) in prf.
cbn in prf.
eapply realizes_app; [apply realizes_var; reflexivity|]; unfold Core.subst_term, shift.
eapply realizes_app; [eapply realizes_app; [eapply realizes_app|]|].
+ eapply realizes_subtype.
  2:{ unfold Core.subst_term, funcomp, shift in *; cbn in *.
Abort.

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
