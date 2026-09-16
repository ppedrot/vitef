Require Import Setoid Morphisms.

Definition U := Type.

Inductive V := sup : forall (X : U) (f : X -> V), V.

Definition imem (a b : V) : Prop := match b with sup X f => exists x : X, f x = a end.

Notation "a 'ε' b" := (imem a b) (at level 70).

Fixpoint eqv (a b : V) : Prop :=
  match a with sup X f =>
    match b with sup Y g =>
      (forall x : X, exists y : Y, eqv (f x) (g y)) /\
      (forall y : Y, exists x : X, eqv (f x) (g y))
    end
  end.

Notation "x ≅ y" := (eqv x y) (at level 70).

Lemma eqv_refl : forall a, a ≅ a.
Proof.
induction a; cbn; split; intros x; exists x; auto.
Qed.

Lemma eqv_sym : forall a b, a ≅ b -> b ≅ a.
Proof.
induction a as [X f]; intros [Y g] [Hl Hr]; cbn in *; split.
+ intros y; destruct (Hr y) as [x]; eauto.
+ intros x; destruct (Hl x) as [y]; eauto.
Qed.

Lemma eqv_trans : forall a b c, a ≅ b -> b ≅ c -> a ≅ c.
Proof.
induction a as [X f]; intros [Y g] [Z h] [Habl Habr] [Hbcl Hbcr]; cbn in *; split.
+ intros x; destruct (Habl x) as [y Hy], (Hbcl y) as [z Hz]; eauto.
+ intros z; destruct (Hbcr z) as [y Hy], (Habr y) as [x Hx]; eauto.
Qed.

Instance Equivalence_eqv : Equivalence eqv.
Proof.
split.
+ intro a; apply eqv_refl.
+ intros a b; apply eqv_sym.
+ intros a b c; apply eqv_trans.
Qed.

(* Definition mem (a b : V) : Prop := exists c, a ε c /\ b ≅ c. *)
Definition mem (a b : V) : Prop := exists c, c ε b /\ a ≅ c.

Notation "a ∈ b" := (mem a b) (at level 70).

Lemma imem_mem : forall a b, a ε b -> a ∈ b.
Proof.
intros; exists a; split; eauto; reflexivity.
Qed.

Lemma mem_eqv_l : forall a a' b, a ≅ a' -> a ∈ b -> a' ∈ b.
Proof.
intros * Ha [c []].
exists c; split; eauto.
transitivity a; [symmetry|]; eauto.
Qed.

Lemma mem_eqv_r : forall a b b', b ≅ b' -> a ∈ b -> a ∈ b'.
Proof.
intros a b; revert a; destruct b as [X f]; intros a [Y g] [Hl Hr] Ha; cbn in *.
destruct Ha as [c [[x]]]; cbn in *; subst.
destruct (Hl x) as [y Hy].
exists (g y); split.
+ cbn; eauto.
+ now transitivity (f x).
Qed.

Instance Proper_mem : Proper (eqv ==> eqv ==> iff) mem.
Proof.
intros a a' Ha b b' Hb; split; intros.
+ eapply mem_eqv_l; [eassumption|].
  eapply mem_eqv_r; eassumption.
+ symmetry in Ha, Hb.
  eapply mem_eqv_l; [eassumption|].
  eapply mem_eqv_r; eassumption.
Qed.

Definition vcompr (a : V) (P : V -> Prop) :=
  match a with sup X f => sup {x : X | P (f x)} (fun p => f (proj1_sig p)) end.

Lemma vcompr_spec : forall (a : V) (P : V -> Prop),
  forall u, u ε vcompr a P <-> u ε a /\ P u.
Proof.
intros; split.
+ destruct a as [X f]; cbn; intros [[x] Hx]; cbn in *; subst; eauto.
+ destruct a as [X f]; cbn; intros [[x]]; cbn in *.
  unshelve eexists; [exists x|]; subst; eauto.
Qed.

Definition vpair (a b : V) := sup bool (fun s => if s then a else b).

Lemma vpair_spec : forall a b, a ε vpair a b /\ b ε vpair a b.
Proof.
intros; cbn; split; [exists true|exists false]; auto.
Qed.

Definition vunion (a : V) :=
  match a with sup X f =>
    sup {x : X & match f x with sup Y g => Y end}
      (fun p => match p with existT _ x y =>
        match f x as z return match z with sup Y _ => Y end -> V with sup Y g => g end y end)
  end.

Lemma vunion_spec : forall a, forall u v, u ε a -> v ε u -> v ε vunion a.
Proof.
intros [X f] u v [x Hx] Hv; cbn in *; subst.
assert (H : exists y : match f x with sup Y _ => Y end, match f x as z return match z with sup Y _ => Y end -> V with sup Y g => g end y = v).
{ destruct (f x) as [Y g]; cbn in *.
  destruct Hv as [y Hy]; eauto. }
destruct H as [y Hy].
unshelve eexists; [exists x; auto|]; cbn.
now destruct (f x).
Qed.

Definition vpower (a : V) :=
  match a with sup X f =>
    sup (X -> Prop) (fun P => sup {x : X | P x} (fun p => f (proj1_sig p)))
  end.

Lemma vpower_spec : forall (a : V),
  forall u, exists v, v ε (vpower a) /\ forall w, (w ε v <-> (w ε u /\ w ε a)).
Proof.
intros [X f] u; cbn.
pose (v := sup {x : X | f x ε u} (fun p => f (proj1_sig p))).
exists v; split.
+ eexists; reflexivity.
+ intros w; cbn; split.
  - intros [[x]]; cbn in *; subst; eauto.
  - intros [? [x]]; cbn in *; subst.
    unshelve eexists; eauto.
Qed.

Definition vcoll (a : V) (φ : V -> V) : V :=
  match a with sup X f => sup X (fun x => φ (f x)) end.

Lemma vcoll_spec : forall a φ,
  (forall u, u ε a -> exists v, v ε vcoll a φ /\ φ u = v).
Proof.
intros [X f] φ u [x]; cbn in *; subst.
exists (φ (f x)); eauto.
Qed.

(* Axiom EM : forall A : Type, A + (A -> False). *)
Axiom AC : forall A B (R : A -> B -> Prop),
  (forall x : A, exists y : B, R x y) -> exists f : A -> B, forall x, R x (f x).

Definition isSingleton a := forall u v, u ∈ a -> v ∈ a -> u ≅ v.
Definition isInhabited a := exists u, u ∈ a.
Definition isSubset a b := forall u, u ∈ a -> u ∈ b.

Lemma vchoice : forall a,
  (forall u, u ∈ a -> isInhabited u) ->
    exists c, forall u, u ∈ a -> exists v, v ∈ c /\ isInhabited v /\ isSingleton v /\ isSubset v u.
Proof.
intros [X f] Ha; cbn in *.
assert (Hc : exists h : X -> V, forall x, isInhabited (h x) /\ isSingleton (h x) /\ isSubset (h x) (f x)).
{ refine (AC X V (fun x y => isInhabited y /\ isSingleton y /\ isSubset y (f x)) _).
  intros x; destruct (Ha (f x)) as [v].
  + apply imem_mem; now exists x.
  + exists (sup unit (fun _ => v)); split; [|split].
    - exists v; apply imem_mem; now exists tt.
    - intros w z [w' [[]]] [z' [[]]]; cbn in *; subst.
      transitivity z'; [|symmetry]; eauto.
    - intros w [w' [[] Heq]]; subst.
      now rewrite Heq. }
destruct Hc as [h Hh]; exists (sup X h).
intros u [u' [[x] Heq]]; subst.
exists (h x); split; [|split; [|split]].
+ apply imem_mem; now exists x.
+ apply Hh.
+ apply Hh.
+ intros v Hv; rewrite Heq.
  now apply Hh.
Qed.
