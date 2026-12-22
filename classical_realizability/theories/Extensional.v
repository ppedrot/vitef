From ZFKrivine Require Import core unscoped Formula Lambda Machine Model Validity Macros ZF.

Import CombineNotations.

(** * Extensional peeling

  We prove that extensional equality ≈ is a congruence for extensional formulas:

      ⊩ ∀z⃗ ∀x ∀y [x ≈ y ⇒ (φ(x, z⃗) ⇔ φ(y, z⃗))]     for φ extensional.

  Extensional formulas are those built from ⊥, ⇒, ∀, ≈ and ∉, where
  x ∉ y ≡ ∀z (x ≈ z ⇒ z ε̸ y) is extensional non-membership (see [fNotin]).

  The realizer depends on the structure of φ (the proof is not parametric).
  It is built from realizers of symmetry and transitivity of ≈, which are
  defined by fixpoints and proved correct by induction on names.

  To avoid reasoning about substitutions in machine steps, realizers are
  checked against a small "semantic type system" [sreal], whose types are
  falsity values (sets of stacks), with the usual rules for variables,
  abstraction, application, call/cc and subsumption.
*)

(** ** Semantic typing *)

Section Typing.

Context {I : Instr} {IR : InstrReduction I} {F : Bot} {BS : BotSpec}.

Notation impl := interp_impl.

Fixpoint sctx (Γ : list (stack -> Prop)) (γ : nat -> term) : Prop :=
match Γ with
| nil => True
| cons A Γ => dual A (γ 0) /\ sctx Γ (funcomp γ shift)
end.

Definition sreal (Γ : list (stack -> Prop)) (t : term) (A : stack -> Prop) :=
  forall γ, sctx Γ γ -> dual A (subst_term γ t).

Lemma sctx_ext : forall Γ γ γ', (forall n, γ n = γ' n) -> sctx Γ γ -> sctx Γ γ'.
Proof.
induction Γ; intros * Heq Hγ; cbn in *; eauto; split.
+ rewrite <- Heq; apply Hγ.
+ eapply IHΓ; [|apply Hγ].
  unfold funcomp; intros; apply Heq.
Qed.

Lemma sreal_var : forall Γ n A, List.nth_error Γ n = Some A -> sreal Γ (tRel n) A.
Proof.
intros Γ n; revert Γ; induction n as [|n IHn]; intros [|B Γ] A H γ rγ; cbn in *; try congruence.
+ injection H; intros ->; apply rγ.
+ apply (IHn Γ A H (funcomp γ shift)), rγ.
Qed.

Lemma sreal_lam : forall Γ A B t, sreal (cons A Γ) t B -> sreal Γ (tLambda t) (impl A B).
Proof.
intros * rt γ rγ π rπ; cbn.
destruct rπ as [u π ru rπ].
eapply bot_step; [constructor|].
rewrite substSubst_term.
eapply rt; [|exact rπ]; split.
+ apply ru.
+ eapply sctx_ext; [|eassumption].
  cbn; intros n; unfold funcomp.
  rewrite renSubst_term; unfold funcomp; cbn.
  symmetry; apply idSubst_term; reflexivity.
Qed.

Lemma sreal_app : forall Γ A B t u, sreal Γ t (impl A B) -> sreal Γ u A -> sreal Γ (tApp t u) B.
Proof.
intros * rt ru γ rγ π rπ; cbn.
eapply bot_step; [constructor|].
apply (rt γ rγ); constructor; [|assumption].
apply ru, rγ.
Qed.

Lemma sreal_sub : forall Γ (A B : stack -> Prop) t,
  (forall π, B π -> A π) -> sreal Γ t A -> sreal Γ t B.
Proof.
intros * HAB rt γ rγ π rπ; apply rt; auto.
Qed.

Lemma sreal_ex : forall Γ X (P : X -> stack -> Prop) t,
  (forall x, sreal Γ t (P x)) -> sreal Γ t (fun π => exists x, P x π).
Proof.
intros * rt γ rγ π [x rπ]; eapply rt; eauto.
Qed.

Lemma sreal_cc : forall Γ A B, sreal Γ tCallcc (impl (impl (impl A B) A) A).
Proof.
intros * γ rγ π rπ; cbn.
destruct rπ as [t π rt rπ].
eapply bot_step; [constructor|].
apply rt; constructor; [|assumption].
intros ρ rρ; destruct rρ as [u ρ ru _].
eapply bot_step; [constructor|].
now apply ru.
Qed.

Lemma sreal_closed : forall Γ A t, dual A t -> (forall γ, subst_term γ t = t) -> sreal Γ t A.
Proof.
intros * rt Ht γ _; rewrite Ht; assumption.
Qed.

Lemma sreal_nil : forall A t, sreal nil t A -> dual A t.
Proof.
intros A t rt; specialize (rt tRel Logic.I); rewrite instId'_term in rt; assumption.
Qed.

Lemma dual_app : forall A B t u, dual (impl A B) t -> dual A u -> dual B (tApp t u).
Proof.
intros * rt ru π rπ.
eapply bot_step; [constructor|].
apply rt; constructor; assumption.
Qed.

Lemma dual_sub : forall (A B : stack -> Prop) t, (forall π, B π -> A π) -> dual A t -> dual B t.
Proof.
intros * HAB rt π rπ; apply rt; auto.
Qed.

Lemma fix_red : forall t π, ⟨t | tApp tFix t · π⟩ ∊ ⊥ -> ⟨tApp tFix t | π⟩ ∊ ⊥.
Proof.
intros t π H; unfold tFix.
do 2 (eapply bot_step; [constructor|]).
eapply bot_step; [constructor|]; cbn.
eapply bot_step; [constructor|]; cbn.
eapply bot_step; [constructor|].
exact H.
Qed.

End Typing.

(** Using a variable of the context at a smaller type. *)
Ltac svar := apply sreal_var; reflexivity.
Ltac suse w := eapply sreal_sub; [|svar]; let π := fresh "π" in let H := fresh "H" in
  intros π H; exists w; exact H.
Ltac suse2 w1 w2 := eapply sreal_sub; [|svar]; let π := fresh "π" in let H := fresh "H" in
  intros π H; exists w1, w2; exact H.
Ltac suse3 w1 w2 w3 := eapply sreal_sub; [|svar]; let π := fresh "π" in let H := fresh "H" in
  intros π H; exists w1, w2, w3; exact H.

(** ** Symmetry and transitivity of ≈ *)

(** fix s. λe K. e (λl r. K (λq. r (λv. q (s v))) (λq. l (λv. q (s v)))) *)
Definition tSymBody {I : Instr} : term :=
  (tLambda (tLambda (tLambda (tApp (tRel 1) (tLambda (tLambda (tApp (tApp (tRel 2) (tLambda (tApp (tRel 1) (tLambda (tApp (tRel 1) (tApp (tRel 6) (tRel 0))))))) (tLambda (tApp (tRel 2) (tLambda (tApp (tRel 1) (tApp (tRel 6) (tRel 0))))))))))))).

Definition tSym {I : Instr} : term := tApp tFix tSymBody.

(** fix t. λe₁ e₂ K. e₁ (λl₁ r₁. e₂ (λl₂ r₂.
      K (λq. l₁ (λv₁. l₂ (λv₂. q (t v₁ v₂)))) (λq. r₂ (λv₂. r₁ (λv₁. q (t v₁ v₂)))))) *)
Definition tTransBody {I : Instr} : term :=
  (tLambda (tLambda (tLambda (tLambda (tApp (tRel 2) (tLambda (tLambda (tApp (tRel 3) (tLambda (tLambda (tApp (tApp (tRel 4) (tLambda (tApp (tRel 4) (tLambda (tApp (tRel 3) (tLambda (tApp (tRel 2) (tApp (tApp (tRel 10) (tRel 1)) (tRel 0))))))))) (tLambda (tApp (tRel 1) (tLambda (tApp (tRel 4) (tLambda (tApp (tRel 2) (tApp (tApp (tRel 10) (tRel 0)) (tRel 1))))))))))))))))))).

Definition tTrans {I : Instr} : term := tApp tFix tTransBody.

Section Equality.

Context {I : Instr} {IR : InstrReduction I} {F : Bot} {BS : BotSpec}.

Notation impl := interp_impl.

Lemma tSym_spec : forall a b, dual (impl (interp_equal a b) (interp_equal b a)) tSym.
Proof.
induction a as [X f IH fπ]; intros [Y g gπ] π rπ.
apply fix_red.
assert (Hs : dual (fun π => exists x y, impl (interp_equal (f x) y) (interp_equal y (f x)) π) tSym).
{ intros ρ (x&y&rρ); apply (IH x y), rρ. }
enough (H : sreal nil tSymBody
  (impl (fun π => exists x y, impl (interp_equal (f x) y) (interp_equal y (f x)) π)
    (impl (interp_equal (sup X f fπ) (sup Y g gπ)) (interp_equal (sup Y g gπ) (sup X f fπ))))).
{ apply sreal_nil in H; apply H; constructor; [exact Hs|exact rπ]. }
cbn [interp_equal].
unfold tSymBody; do 3 apply sreal_lam.
eapply sreal_app; [svar|].
do 2 apply sreal_lam.
eapply sreal_app; [eapply sreal_app; [svar|]|].
+ apply sreal_ex; intros y; apply sreal_lam.
  eapply sreal_app; [suse y|].
  apply sreal_ex; intros x; apply sreal_lam.
  eapply sreal_app; [suse x|].
  eapply sreal_app; [suse2 x (g y)|svar].
+ apply sreal_ex; intros x; apply sreal_lam.
  eapply sreal_app; [suse x|].
  apply sreal_ex; intros y; apply sreal_lam.
  eapply sreal_app; [suse y|].
  eapply sreal_app; [suse2 x (g y)|svar].
Qed.

Lemma tTrans_spec : forall a b c,
  dual (impl (interp_equal a b) (impl (interp_equal b c) (interp_equal a c))) tTrans.
Proof.
induction a as [X f IH fπ]; intros [Y g gπ] [Z h hπ] π rπ.
apply fix_red.
assert (Ht : dual (fun π => exists x y z, impl (interp_equal (f x) y) (impl (interp_equal y z) (interp_equal (f x) z)) π) tTrans).
{ intros ρ (x&y&z&rρ); apply (IH x y z), rρ. }
enough (H : sreal nil tTransBody
  (impl (fun π => exists x y z, impl (interp_equal (f x) y) (impl (interp_equal y z) (interp_equal (f x) z)) π)
    (impl (interp_equal (sup X f fπ) (sup Y g gπ))
      (impl (interp_equal (sup Y g gπ) (sup Z h hπ)) (interp_equal (sup X f fπ) (sup Z h hπ)))))).
{ apply sreal_nil in H; apply H; constructor; [exact Ht|exact rπ]. }
cbn [interp_equal].
unfold tTransBody; do 4 apply sreal_lam.
eapply sreal_app; [svar|].
do 2 apply sreal_lam.
eapply sreal_app; [svar|].
do 2 apply sreal_lam.
eapply sreal_app; [eapply sreal_app; [svar|]|].
+ apply sreal_ex; intros x; apply sreal_lam.
  eapply sreal_app; [suse x|].
  apply sreal_ex; intros y; apply sreal_lam.
  eapply sreal_app; [suse y|].
  apply sreal_ex; intros z; apply sreal_lam.
  eapply sreal_app; [suse z|].
  eapply sreal_app; [eapply sreal_app; [suse3 x (g y) (h z)|svar]|svar].
+ apply sreal_ex; intros z; apply sreal_lam.
  eapply sreal_app; [suse z|].
  apply sreal_ex; intros y; apply sreal_lam.
  eapply sreal_app; [suse y|].
  apply sreal_ex; intros x; apply sreal_lam.
  eapply sreal_app; [suse x|].
  eapply sreal_app; [eapply sreal_app; [suse3 x (g y) (h z)|svar]|svar].
Qed.

End Equality.

(** ** Congruence combinators *)

(** λe h. h *)
Definition cId {I : Instr} : term := (tLambda (tLambda (tRel 0))).

(** λpa pb e h x. pb e (h (pa (tSym e) x)) *)
Definition cImpl {I : Instr} : term :=
  (tLambda (tLambda (tLambda (tLambda (tLambda (tApp (tApp (tRel 3) (tRel 2)) (tApp (tRel 1) (tApp (tApp (tRel 4) (tApp tSym (tRel 2))) (tRel 0))))))))).

(** λe h. tTrans (tSym e) h *)
Definition cEqL {I : Instr} : term := (tLambda (tLambda (tApp (tApp tTrans (tApp tSym (tRel 1))) (tRel 0)))).

(** λe h. tTrans h e *)
Definition cEqR {I : Instr} : term := (tLambda (tLambda (tApp (tApp tTrans (tRel 0)) (tRel 1)))).

(** λe h. tTrans (tSym e) (tTrans h e) *)
Definition cEqLR {I : Instr} : term :=
  (tLambda (tLambda (tApp (tApp tTrans (tApp tSym (tRel 1))) (tApp (tApp tTrans (tRel 0)) (tRel 1))))).

(** λe h u. h (tTrans e u) *)
Definition cNotinL {I : Instr} : term :=
  (tLambda (tLambda (tLambda (tApp (tRel 1) (tApp (tApp tTrans (tRel 2)) (tRel 0)))))).

(** λe h u. cc (λk. e (λl r. k (r (λv. h (tTrans u (tSym v)))))) *)
Definition cNotinR {I : Instr} : term :=
  (tLambda (tLambda (tLambda (tApp tCallcc (tLambda (tApp (tRel 3) (tLambda (tLambda (tApp (tRel 2) (tApp (tRel 0) (tLambda (tApp (tRel 5) (tApp (tApp tTrans (tRel 4)) (tApp tSym (tRel 0))))))))))))))).

(** λe h. cNotinR e (cNotinL e h) *)
Definition cNotinLR {I : Instr} : term :=
  (tLambda (tLambda (tApp (tApp cNotinR (tRel 1)) (tApp (tApp cNotinL (tRel 1)) (tRel 0))))).

Section Combinators.

Context {I : Instr} {IR : InstrReduction I} {F : Bot} {BS : BotSpec}.

Notation impl := interp_impl.
Notation eqv := interp_equal.

(** Falsity value of x ∉ z ≡ ∀y (x ≈ y ⇒ y ε̸ z) *)
Definition snotin (a z : V) : stack -> Prop :=
  fun π => exists c, impl (eqv a c) (interp_mem c z) π.

Lemma tSym_closed : forall γ, subst_term γ tSym = tSym.
Proof. reflexivity. Qed.

Lemma tTrans_closed : forall γ, subst_term γ tTrans = tTrans.
Proof. reflexivity. Qed.

Ltac sclosed H := apply sreal_closed; [apply H|intros; reflexivity].

Lemma cId_spec : forall E A, dual (impl E (impl A A)) cId.
Proof.
intros; apply sreal_nil.
unfold cId; do 2 apply sreal_lam; svar.
Qed.

Lemma cImpl_spec : forall a b A A' B B' pa pb,
  dual (impl (eqv b a) (impl A' A)) pa ->
  dual (impl (eqv a b) (impl B B')) pb ->
  dual (impl (eqv a b) (impl (impl A B) (impl A' B'))) (tApp (tApp cImpl pa) pb).
Proof.
intros * rpa rpb.
apply (dual_app (impl (eqv a b) (impl B B'))); [apply (dual_app (impl (eqv b a) (impl A' A)))|]; auto.
apply sreal_nil; unfold cImpl; do 5 apply sreal_lam.
eapply sreal_app; [eapply sreal_app; [svar|svar]|].
eapply sreal_app; [svar|].
eapply sreal_app; [eapply sreal_app; [svar|]|svar].
eapply sreal_app; [sclosed tSym_spec|svar].
Qed.

Lemma cEqL_spec : forall a b c, dual (impl (eqv a b) (impl (eqv a c) (eqv b c))) cEqL.
Proof.
intros; apply sreal_nil; unfold cEqL; do 2 apply sreal_lam.
eapply sreal_app; [eapply sreal_app; [sclosed (tTrans_spec b a c)|]|svar].
eapply sreal_app; [sclosed tSym_spec|svar].
Qed.

Lemma cEqR_spec : forall a b c, dual (impl (eqv a b) (impl (eqv c a) (eqv c b))) cEqR.
Proof.
intros; apply sreal_nil; unfold cEqR; do 2 apply sreal_lam.
eapply sreal_app; [eapply sreal_app; [sclosed (tTrans_spec c a b)|svar]|svar].
Qed.

Lemma cEqLR_spec : forall a b, dual (impl (eqv a b) (impl (eqv a a) (eqv b b))) cEqLR.
Proof.
intros; apply sreal_nil; unfold cEqLR; do 2 apply sreal_lam.
eapply sreal_app; [eapply sreal_app; [sclosed (tTrans_spec b a b)|]|].
+ eapply sreal_app; [sclosed tSym_spec|svar].
+ eapply sreal_app; [eapply sreal_app; [sclosed (tTrans_spec a a b)|svar]|svar].
Qed.

Lemma cNotinL_spec : forall a b z, dual (impl (eqv a b) (impl (snotin a z) (snotin b z))) cNotinL.
Proof.
intros; apply sreal_nil; unfold cNotinL; do 2 apply sreal_lam.
apply sreal_ex; intros c; apply sreal_lam.
eapply sreal_app; [suse c|].
eapply sreal_app; [eapply sreal_app; [sclosed (tTrans_spec a b c)|svar]|svar].
Qed.

Lemma cNotinR_spec : forall a b w, dual (impl (eqv a b) (impl (snotin w a) (snotin w b))) cNotinR.
Proof.
intros [X f fπ] [Y g gπ] w; apply sreal_nil; unfold cNotinR.
cbn [interp_equal]; do 2 apply sreal_lam.
apply sreal_ex; intros c; apply sreal_lam.
eapply sreal_sub with (A := fun π => exists y : {y | c = g y}, π = gπ (proj1_sig y)).
{ intros π (y&Hy&->); now exists (exist _ y Hy). }
apply sreal_ex; intros [y Hy]; cbn [proj1_sig]; subst c.
eapply sreal_app; [apply sreal_cc|].
apply sreal_lam.
eapply sreal_sub with (A := fun _ => True); [now auto|].
eapply sreal_app; [svar|].
do 2 apply sreal_lam.
eapply sreal_app; [svar|].
eapply sreal_app; [suse y|].
apply sreal_ex; intros x; apply sreal_lam.
eapply sreal_app.
{ eapply sreal_sub; [|svar]; intros π H; exists (f x).
  destruct H as [t π rt ->]; constructor; [exact rt|now exists x]. }
eapply sreal_app; [eapply sreal_app; [sclosed (tTrans_spec w (g y) (f x))|svar]|].
eapply sreal_app; [sclosed tSym_spec|svar].
Qed.

Lemma cNotinLR_spec : forall a b, dual (impl (eqv a b) (impl (snotin a a) (snotin b b))) cNotinLR.
Proof.
intros; apply sreal_nil; unfold cNotinLR; do 2 apply sreal_lam.
eapply sreal_app; [eapply sreal_app; [apply sreal_closed; [apply (cNotinR_spec a b b)|intros; reflexivity]|svar]|].
eapply sreal_app; [eapply sreal_app; [apply sreal_closed; [apply (cNotinL_spec a b a)|intros; reflexivity]|svar]|svar].
Qed.

End Combinators.

(** ** Extensional formulas *)

(** x ∉ y ≡ ∀z (x ≈ z ⇒ z ε̸ y) *)
Definition fNotin (x y : nat) : formula := fForall (fImpl (fEqual (S x) 0) (fMem 0 (S y))).

Inductive eformula :=
| eBot : eformula
| eImpl : eformula -> eformula -> eformula
| eForall : eformula -> eformula
| eEqual : nat -> nat -> eformula
| eNotin : nat -> nat -> eformula.

Fixpoint embed (φ : eformula) : formula :=
match φ with
| eBot => fBot
| eImpl A B => fImpl (embed A) (embed B)
| eForall A => fForall (embed A)
| eEqual p q => fEqual p q
| eNotin p q => fNotin p q
end.

(** The peeling realizer for the variable k of φ. *)
Fixpoint tPeel {I : Instr} (φ : eformula) (k : nat) : term :=
match φ with
| eBot => cId
| eImpl A B => tApp (tApp cImpl (tPeel A k)) (tPeel B k)
| eForall A => tPeel A (S k)
| eEqual p q =>
  if Nat.eqb p k then (if Nat.eqb q k then cEqLR else cEqL) else (if Nat.eqb q k then cEqR else cId)
| eNotin p q =>
  if Nat.eqb p k then (if Nat.eqb q k then cNotinLR else cNotinL) else (if Nat.eqb q k then cNotinR else cId)
end.

(** λe k. k (P e) (P (tSym e)) where P is the peeling realizer for variable 0 *)
Definition tPeelIff {I : Instr} (φ : eformula) : term :=
  tLambda (tLambda (tApp (tApp (tRel 0) (tApp (tPeel φ 0) (tRel 1))) (tApp (tPeel φ 0) (tApp tSym (tRel 1))))).

Section Peeling.

Context {I : Instr} {IR : InstrReduction I} {F : Bot} {BS : BotSpec}.

Notation impl := interp_impl.
Notation eqv := interp_equal.

Lemma tPeel_closed : forall φ k γ, subst_term γ (tPeel φ k) = tPeel φ k.
Proof.
induction φ; intros k γ; cbn [tPeel].
+ reflexivity.
+ cbn [subst_term]; rewrite IHφ1, IHφ2; reflexivity.
+ apply IHφ.
+ destruct Nat.eqb, Nat.eqb; reflexivity.
+ destruct Nat.eqb, Nat.eqb; reflexivity.
Qed.

(** Peeling: if ξ and ξ' only differ on k, then
    tPeel φ k ⊩ ξ k ≈ ξ' k ⇒ φ[ξ] ⇒ φ[ξ'] *)
Lemma peel_spec : forall φ k (ξ ξ' : nat -> nat) i j σ,
  ξ k = i -> ξ' k = j -> (forall n, n <> k -> ξ n = ξ' n) ->
  dual (impl (eqv (σ i) (σ j))
    (impl (interp (subst_formula ξ (embed φ)) σ) (interp (subst_formula ξ' (embed φ)) σ)))
    (tPeel φ k).
Proof.
induction φ as [|A IHA B IHB|A IHA|p q|p q]; intros k ξ ξ' i j σ Hi Hj Hξ; cbn [tPeel embed].
+ apply cId_spec.
+ apply cImpl_spec.
  - apply IHA; auto; intros n Hn; symmetry; auto.
  - apply IHB; auto.
+ intros π rπ.
  destruct rπ as [e π re rπ]; destruct rπ as [h π rh rπ].
  cbn [subst_formula] in rh, rπ.
  destruct rπ as [c rπ].
  lazymatch type of rπ with interp (subst_formula ?u' _) _ _ =>
  lazymatch type of rh with dual (interp (fForall (subst_formula ?u _)) _) _ =>
    apply (IHA (S k) u u' (S i) (S j) (c .: σ)); [| | |constructor; [exact re|constructor; [|exact rπ]]]
  end end.
  - cbn; unfold shift, funcomp; rewrite Hi; reflexivity.
  - cbn; unfold shift, funcomp; rewrite Hj; reflexivity.
  - intros [|n] Hn; [reflexivity|].
    cbn; unfold shift, funcomp; rewrite (Hξ n); [reflexivity|congruence].
  - intros ρ rρ; apply rh; exists c; exact rρ.
+ change (interp (subst_formula ξ (fEqual p q)) σ) with (eqv (σ (ξ p)) (σ (ξ q))).
  change (interp (subst_formula ξ' (fEqual p q)) σ) with (eqv (σ (ξ' p)) (σ (ξ' q))).
  destruct (PeanoNat.Nat.eqb_spec p k) as [->|Hp], (PeanoNat.Nat.eqb_spec q k) as [->|Hq];
  try rewrite (Hξ p Hp); try rewrite (Hξ q Hq); try rewrite Hi; try rewrite Hj.
  - apply cEqLR_spec.
  - apply cEqL_spec.
  - apply cEqR_spec.
  - apply cId_spec.
+ change (interp (subst_formula ξ (fNotin p q)) σ) with (snotin (σ (ξ p)) (σ (ξ q))).
  change (interp (subst_formula ξ' (fNotin p q)) σ) with (snotin (σ (ξ' p)) (σ (ξ' q))).
  destruct (PeanoNat.Nat.eqb_spec p k) as [->|Hp], (PeanoNat.Nat.eqb_spec q k) as [->|Hq];
  try rewrite (Hξ p Hp); try rewrite (Hξ q Hq); try rewrite Hi; try rewrite Hj.
  - apply cNotinLR_spec.
  - apply cNotinL_spec.
  - apply cNotinR_spec.
  - apply cId_spec.
Qed.

(** Extensional peeling, ZFε ⊢ ∀z⃗ ∀x ∀y [x ≈ y ⇒ (φ(x, z⃗) ⇔ φ(y, z⃗))],
    where x is variable 0 of φ and z⃗ are the other ones. *)
Theorem extensional_peeling : forall φ : eformula,
  [nil | nil ⊢ tPeelIff φ :
    fForall (fForall (fImpl (fEqual 1 0)
      (fIff (subst_formula (1 .: shift >> shift) (embed φ)) (subst_formula (0 .: shift >> shift) (embed φ)))))].
Proof.
intros φ σ γ π _ _ rπ.
destruct rπ as [a [b rπ]].
enough (H : sreal nil (tPeelIff φ) (interp (fImpl (fEqual 1 0)
  (fIff (subst_formula (1 .: shift >> shift) (embed φ)) (subst_formula (0 .: shift >> shift) (embed φ))))
  (b .: (a .: σ)))) by exact (H γ Logic.I π rπ).
cbn [interp fIff fAnd fNot]; unfold tPeelIff.
do 2 apply sreal_lam.
eapply sreal_app; [eapply sreal_app; [svar|]|].
+ eapply sreal_app; [|svar].
  apply sreal_closed; [|apply tPeel_closed].
  apply peel_spec; [reflexivity|reflexivity|].
  intros [|n] Hn; [congruence|reflexivity].
+ eapply sreal_app; [|eapply sreal_app; [apply sreal_closed; [apply tSym_spec|apply tSym_closed]|svar]].
  apply sreal_closed; [|apply tPeel_closed].
  apply peel_spec; [reflexivity|reflexivity|].
  intros [|n] Hn; [congruence|reflexivity].
Qed.

End Peeling.
