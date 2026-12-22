From ZFKrivine Require Import core unscoped Formula Lambda Machine Model Validity Macros ZF.

Import CombineNotations.

(** The non-extensional axiom of choice (NEAC).

  The machine is extended with an instruction [quote] such that
      quote ⋆ t · u · π  ≻  u ⋆ n̄_t · π
  where n̄_t is the Church numeral of the index of t.

  For every formula φ(x⃗, y) one then defines a non-extensional function
  f_φ(x⃗, n) and proves

      λxy. quote y (x y) ⊩ ∀x⃗ [∀n (φ(x⃗, f_φ(x⃗, n)) ⇒ n ε̸ ω̃) ⇒ ∀y ¬φ(x⃗, y)]

  whose contrapositive is NEAC:

      ∀x⃗ [∃y φ(x⃗, y) ⇒ (∃n ε ω̃) φ(x⃗, f_φ(x⃗, n))].

  Formulas are not equipped with function symbols, so statements mentioning
  f_φ are given directly through their falsity values. *)

(** Church numerals *)

Fixpoint tIter {I : Instr} (n : nat) : term :=
match n with
| 0 => tRel 0
| S n => tApp (tRel 1) (tIter n)
end.

Definition tNum {I : Instr} (n : nat) : term := tLambda (tLambda (tIter n)).

(** The quote instruction *)

Class Quote {I : Instr} {IR : InstrReduction I} := {
  quote_code : term -> nat;
  quote_code_inj : forall t u, quote_code t = quote_code u -> t = u;
  iquote : instr;
  quote_red : forall t u π, instr_red iquote (t · u · π) ⟨u | tNum (quote_code t) · π⟩;
}.

Arguments Quote I IR : clear implicits.

Section Choice.

Context {I : Instr} {IR : InstrReduction I} {F : Bot} {BS : BotSpec} {Q : Quote I IR}.

(** ** Natural numbers *)

(** s(a) = {(b, 0̄ · π) : (b, π) ∈ a} ∪ {(a, 1̄ · π) : π ∈ Π} *)
Definition vsucc (a : V) : V :=
  sup (dom a + stack)%type
    (fun x => match x with inl x => img a x | inr _ => a end)
    (fun x => match x with inl x => tNum 0 · out a x | inr π => tNum 1 · π end).

Definition vzero : V := sup False (False_rect _) (False_rect _).

Fixpoint vnum (n : nat) : V :=
match n with
| 0 => vzero
| S n => vsucc (vnum n)
end.

(** ω̃ = {(ñ, n̄ · π) : n ∈ ω, π ∈ Π} *)
Definition vomega : V :=
  sup (prod nat stack) (fun p => vnum (fst p)) (fun p => tNum (fst p) · snd p).

Lemma vsucc_mem : forall a π, interp_mem a (vsucc a) (tNum 1 · π).
Proof.
intros a π; exists (inr π); split; reflexivity.
Qed.

Lemma vsucc_inj : forall a b, vsucc a = vsucc b -> a = b.
Proof.
intros a b Heq.
pose proof (vsucc_mem a sNil) as H; rewrite Heq in H.
destruct H as [[x|ρ] [Ha Hπ]]; cbn in *.
+ unfold tNum in Hπ; cbn in Hπ; congruence.
+ assumption.
Qed.

Lemma vsucc_neq_vzero : forall a, vsucc a <> vzero.
Proof.
intros a Heq.
pose proof (vsucc_mem a sNil) as H; rewrite Heq in H.
destruct H as [[] _].
Qed.

Lemma vnum_inj : forall m n, vnum m = vnum n -> m = n.
Proof.
induction m as [|m IHm]; intros [|n] Heq; cbn in *.
+ reflexivity.
+ symmetry in Heq; elim (vsucc_neq_vzero _ Heq).
+ elim (vsucc_neq_vzero _ Heq).
+ f_equal; apply IHm, vsucc_inj, Heq.
Qed.

Lemma vomega_mem : forall n π, interp_mem (vnum n) vomega (tNum n · π).
Proof.
intros n π; exists (n, π); split; reflexivity.
Qed.

(** ** The choice function f_φ *)

Context {EM : em}.

(** Hilbert's ε-operator on names, obtained from excluded middle in the
    ground model *)
Lemma vepsilon : forall (P : V -> Prop), {b | (exists c, P c) -> P b}.
Proof.
intros P.
destruct (EM {b | P b}) as [[b]|k].
+ exists b; intuition.
+ exists vzero; intros [c Hc]; elim k; exists c; auto.
Qed.

(** f_φ(x⃗, ñ) = some b such that t_n ⊩ φ(x⃗, b) if there is such a name,
    and anything otherwise. *)
Definition vchoice (φ : formula) (σ : nat -> V) (c : V) : V :=
  proj1_sig (vepsilon (fun b => exists t, c = vnum (quote_code t) /\ dual (interp φ (b .: σ)) t)).

Lemma vchoice_spec : forall φ σ b t,
  dual (interp φ (b .: σ)) t -> dual (interp φ (vchoice φ σ (vnum (quote_code t)) .: σ)) t.
Proof.
intros φ σ b t rt; unfold vchoice.
destruct vepsilon as [b' Hb']; cbn.
destruct Hb' as (u&Hu&ru); [now exists b, t|].
apply vnum_inj, quote_code_inj in Hu; subst u; assumption.
Qed.

(** ** The realizers *)

(** λxy. quote y (x y) *)
Definition tQuoteChoice : term :=
  tLambda (tLambda (tApp (tApp (tInstr iquote) (tRel 0)) (tApp (tRel 1) (tRel 0)))).

(** λzh. z (λxy. quote y (x y)) h) *)
Definition tNEAC : term :=
  tLambda (tLambda (tApp (tRel 1) (tApp tQuoteChoice (tRel 0)))).

(** Falsity value of ∀n (φ(x⃗, f_φ(x⃗, n)) ⇒ n ε̸ ω̃) *)
Definition neac_premise (φ : formula) (σ : nat -> V) : stack -> Prop :=
  fun π => exists c, interp_impl (interp φ (vchoice φ σ c .: σ)) (interp_mem c vomega) π.

(** Falsity value of (∃n ε ω̃) φ(x⃗, f_φ(x⃗, n)) := ¬∀n (φ(x⃗, f_φ(x⃗, n)) ⇒ n ε̸ ω̃) *)
Definition neac_concl (φ : formula) (σ : nat -> V) : stack -> Prop :=
  interp_impl (neac_premise φ σ) (fun _ => True).

(** λxy. quote y (x y) ⊩ ∀x⃗ [∀n (φ(x⃗, f_φ(x⃗, n)) ⇒ n ε̸ ω̃) ⇒ ∀y ¬φ(x⃗, y)] *)
Lemma realizes_quote_choice : forall φ σ,
  dual (interp_impl (neac_premise φ σ) (interp (fForall (fNot φ)) σ)) tQuoteChoice.
Proof.
intros φ σ π rπ.
destruct rπ as [t π rt [b rπ]].
destruct rπ as [u π ru _].
unfold tQuoteChoice.
eapply bot_step; [constructor|]; cbn.
eapply bot_step; [constructor|]; cbn.
unfold funcomp; rewrite renSubst_term, idSubst_term; [|reflexivity].
eapply bot_step; [constructor|].
eapply bot_step; [constructor|].
eapply bot_step; [constructor; apply quote_red|].
eapply bot_step; [constructor|].
apply rt; exists (vnum (quote_code u)); constructor.
+ eapply vchoice_spec, ru.
+ apply vomega_mem.
Qed.

(** NEAC: λzh. z (λxy. quote y (x y)) h) ⊩ ∀x⃗ [∃y φ(x⃗, y) ⇒ (∃n ε ω̃) φ(x⃗, f_φ(x⃗, n))] *)
Lemma realizes_neac : forall φ σ,
  dual (interp_impl (interp (fExists φ) σ) (neac_concl φ σ)) tNEAC.
Proof.
intros φ σ π rπ.
destruct rπ as [z π rz rπ].
destruct rπ as [h π rh _].
unfold tNEAC.
eapply bot_step; [constructor|]; cbn.
eapply bot_step; [constructor|]; cbn.
unfold funcomp; rewrite renSubst_term, idSubst_term; [|reflexivity].
eapply bot_step; [constructor|].
apply rz; cbn; constructor; [|constructor].
intros ρ rρ.
eapply bot_step; [constructor|].
apply (realizes_quote_choice φ σ); constructor; assumption.
Qed.

End Choice.
