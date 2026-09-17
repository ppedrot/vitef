From ZFKrivine Require Import core unscoped.
From Stdlib Require Import Setoid Morphisms Relation_Definitions.

Module Core.

Local Notation term := nat.
Local Notation var_term := (fun (x : nat) => x).

Definition subst_term (sigma_term : nat -> term) (s : term) : term := sigma_term s.

Lemma up_term_term (sigma : nat -> term) : nat -> term.
Proof.
exact (scons (var_term var_zero)
         (funcomp (subst_term (funcomp (var_term) shift)) sigma)).
Defined.

Lemma upId_term_term (sigma : nat -> term)
  (Eq : forall x, sigma x = var_term x) :
  forall x, up_term_term sigma x = var_term x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (subst_term (funcomp (var_term) shift)) (Eq n')
       | O => eq_refl
       end).
Qed.

Definition idSubst_term (sigma_term : nat -> term)
  (Eq_term : forall x, sigma_term x = var_term x) (s : term) :
  subst_term sigma_term s = s := Eq_term s.

Lemma upExt_term_term (sigma : nat -> term) (tau : nat -> term)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_term_term sigma x = up_term_term tau x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (subst_term (funcomp (var_term) shift)) (Eq n')
       | O => eq_refl
       end).
Qed.

Definition ext_term (sigma_term : nat -> term) (tau_term : nat -> term)
  (Eq_term : forall x, sigma_term x = tau_term x) (s : term) :
  subst_term sigma_term s = subst_term tau_term s :=
  Eq_term s.

Definition compSubstSubst_term (sigma_term : nat -> term)
  (tau_term : nat -> term) (theta_term : nat -> term)
  (Eq_term : forall x,
             funcomp (subst_term tau_term) sigma_term x = theta_term x)
  (s : term) :
  subst_term tau_term (subst_term sigma_term s) = subst_term theta_term s :=
  Eq_term s.

Lemma up_subst_subst_term_term (sigma : nat -> term) (tau_term : nat -> term)
  (theta : nat -> term)
  (Eq : forall x, funcomp (subst_term tau_term) sigma x = theta x) :
  forall x,
  funcomp (subst_term (up_term_term tau_term)) (up_term_term sigma) x =
  up_term_term theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compSubstSubst_term (funcomp (var_term) shift)
                (up_term_term tau_term)
                (funcomp (up_term_term tau_term) shift) (fun x => eq_refl)
                (sigma n'))
             (eq_trans
                (eq_sym
                   (compSubstSubst_term tau_term (funcomp (var_term) shift)
                      (funcomp (subst_term (funcomp (var_term) shift))
                         tau_term)
                      (fun x => eq_refl) (sigma n')))
                (ap (subst_term (funcomp (var_term) shift)) (Eq n')))
       | O => eq_refl
       end).
Qed.

Lemma substSubst_term (sigma_term : nat -> term) (tau_term : nat -> term)
  (s : term) :
  subst_term tau_term (subst_term sigma_term s) =
  subst_term (funcomp (subst_term tau_term) sigma_term) s.
Proof.
exact (compSubstSubst_term sigma_term tau_term _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_term_pointwise (sigma_term : nat -> term)
  (tau_term : nat -> term) :
  pointwise_relation _ eq
    (funcomp (subst_term tau_term) (subst_term sigma_term))
    (subst_term (funcomp (subst_term tau_term) sigma_term)).
Proof.
exact (fun s =>
       compSubstSubst_term sigma_term tau_term _ (fun n => eq_refl) s).
Qed.

Lemma instId'_term (s : term) : subst_term (var_term) s = s.
Proof.
exact (idSubst_term (var_term) (fun n => eq_refl) s).
Qed.

Lemma instId'_term_pointwise :
  pointwise_relation _ eq (subst_term (var_term)) id.
Proof.
exact (fun s => idSubst_term (var_term) (fun n => eq_refl) s).
Qed.

Lemma varL'_term (sigma_term : nat -> term) (x : nat) :
  subst_term sigma_term (var_term x) = sigma_term x.
Proof.
exact (eq_refl).
Qed.

Lemma varL'_term_pointwise (sigma_term : nat -> term) :
  pointwise_relation _ eq (funcomp (subst_term sigma_term) (var_term))
    sigma_term.
Proof.
exact (fun x => eq_refl).
Qed.

Inductive formula : Type :=
  | fBot : formula
  | fForall : formula -> formula
  | fImpl : formula -> formula -> formula
  | fMem : term -> term -> formula
  | fEqual : term -> term -> formula.

Lemma congr_fBot : fBot = fBot.
Proof.
exact (eq_refl).
Qed.

Lemma congr_fForall {s0 : formula} {t0 : formula} (H0 : s0 = t0) :
  fForall s0 = fForall t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => fForall x) H0)).
Qed.

Lemma congr_fImpl {s0 : formula} {s1 : formula} {t0 : formula} {t1 : formula}
  (H0 : s0 = t0) (H1 : s1 = t1) : fImpl s0 s1 = fImpl t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => fImpl x s1) H0))
         (ap (fun x => fImpl t0 x) H1)).
Qed.

Lemma congr_fMem {s0 : term} {s1 : term} {t0 : term} {t1 : term}
  (H0 : s0 = t0) (H1 : s1 = t1) : fMem s0 s1 = fMem t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => fMem x s1) H0))
         (ap (fun x => fMem t0 x) H1)).
Qed.

Lemma congr_fEqual {s0 : term} {s1 : term} {t0 : term} {t1 : term}
  (H0 : s0 = t0) (H1 : s1 = t1) : fEqual s0 s1 = fEqual t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => fEqual x s1) H0))
         (ap (fun x => fEqual t0 x) H1)).
Qed.

Fixpoint subst_formula (sigma_term : nat -> term) (s : formula) {struct s} :
formula :=
  match s with
  | fBot => fBot
  | fForall s0 => fForall (subst_formula (up_term_term sigma_term) s0)
  | fImpl s0 s1 =>
      fImpl (subst_formula sigma_term s0) (subst_formula sigma_term s1)
  | fMem s0 s1 => fMem (subst_term sigma_term s0) (subst_term sigma_term s1)
  | fEqual s0 s1 =>
      fEqual (subst_term sigma_term s0) (subst_term sigma_term s1)
  end.

Fixpoint idSubst_formula (sigma_term : nat -> term)
(Eq_term : forall x, sigma_term x = var_term x) (s : formula) {struct s} :
subst_formula sigma_term s = s :=
  match s with
  | fBot => congr_fBot
  | fForall s0 =>
      congr_fForall
        (idSubst_formula (up_term_term sigma_term) (upId_term_term _ Eq_term)
           s0)
  | fImpl s0 s1 =>
      congr_fImpl (idSubst_formula sigma_term Eq_term s0)
        (idSubst_formula sigma_term Eq_term s1)
  | fMem s0 s1 =>
      congr_fMem (idSubst_term sigma_term Eq_term s0)
        (idSubst_term sigma_term Eq_term s1)
  | fEqual s0 s1 =>
      congr_fEqual (idSubst_term sigma_term Eq_term s0)
        (idSubst_term sigma_term Eq_term s1)
  end.

Fixpoint ext_formula (sigma_term : nat -> term) (tau_term : nat -> term)
(Eq_term : forall x, sigma_term x = tau_term x) (s : formula) {struct s} :
subst_formula sigma_term s = subst_formula tau_term s :=
  match s with
  | fBot => congr_fBot
  | fForall s0 =>
      congr_fForall
        (ext_formula (up_term_term sigma_term) (up_term_term tau_term)
           (upExt_term_term _ _ Eq_term) s0)
  | fImpl s0 s1 =>
      congr_fImpl (ext_formula sigma_term tau_term Eq_term s0)
        (ext_formula sigma_term tau_term Eq_term s1)
  | fMem s0 s1 =>
      congr_fMem (ext_term sigma_term tau_term Eq_term s0)
        (ext_term sigma_term tau_term Eq_term s1)
  | fEqual s0 s1 =>
      congr_fEqual (ext_term sigma_term tau_term Eq_term s0)
        (ext_term sigma_term tau_term Eq_term s1)
  end.

Fixpoint compSubstSubst_formula (sigma_term : nat -> term)
(tau_term : nat -> term) (theta_term : nat -> term)
(Eq_term : forall x,
           funcomp (subst_term tau_term) sigma_term x = theta_term x)
(s : formula) {struct s} :
subst_formula tau_term (subst_formula sigma_term s) =
subst_formula theta_term s :=
  match s with
  | fBot => congr_fBot
  | fForall s0 =>
      congr_fForall
        (compSubstSubst_formula (up_term_term sigma_term)
           (up_term_term tau_term) (up_term_term theta_term)
           (up_subst_subst_term_term _ _ _ Eq_term) s0)
  | fImpl s0 s1 =>
      congr_fImpl
        (compSubstSubst_formula sigma_term tau_term theta_term Eq_term s0)
        (compSubstSubst_formula sigma_term tau_term theta_term Eq_term s1)
  | fMem s0 s1 =>
      congr_fMem
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0)
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s1)
  | fEqual s0 s1 =>
      congr_fEqual
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0)
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s1)
  end.

Lemma substSubst_formula (sigma_term : nat -> term) (tau_term : nat -> term)
  (s : formula) :
  subst_formula tau_term (subst_formula sigma_term s) =
  subst_formula (funcomp (subst_term tau_term) sigma_term) s.
Proof.
exact (compSubstSubst_formula sigma_term tau_term _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_formula_pointwise (sigma_term : nat -> term)
  (tau_term : nat -> term) :
  pointwise_relation _ eq
    (funcomp (subst_formula tau_term) (subst_formula sigma_term))
    (subst_formula (funcomp (subst_term tau_term) sigma_term)).
Proof.
exact (fun s =>
       compSubstSubst_formula sigma_term tau_term _ (fun n => eq_refl) s).
Qed.

Lemma instId'_formula (s : formula) : subst_formula (var_term) s = s.
Proof.
exact (idSubst_formula (var_term) (fun n => eq_refl) s).
Qed.

Lemma instId'_formula_pointwise :
  pointwise_relation _ eq (subst_formula (var_term)) id.
Proof.
exact (fun s => idSubst_formula (var_term) (fun n => eq_refl) s).
Qed.

Class Up_formula X Y :=
    up_formula : X -> Y.

Class Up_term X Y :=
    up_term : X -> Y.

#[global] Instance Subst_formula : (Subst1 _ _ _) := @subst_formula.

#[global] Instance Up_term_term : (Up_term _ _) := @up_term_term.

#[global] Instance Subst_term : (Subst1 _ _ _) := @subst_term.

#[global]
Instance VarInstance_term : (Var _ _) := @var_term.

Notation "s [ sigma_term ]" := (subst_formula sigma_term s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__formula" := up_formula (only printing)  : subst_scope.

Notation "↑__term" := up_term_term (only printing)  : subst_scope.

Notation "s [ sigma_term ]" := (subst_term sigma_term s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__term" := up_term (only printing)  : subst_scope.

Notation "'var'" := var_term ( at level 1, only printing)  : subst_scope.

Notation "x '__term'" := (@ids _ _ VarInstance_term x)
( at level 5, format "x __term", only printing)  : subst_scope.

Notation "x '__term'" := (var_term x) ( at level 5, format "x __term")  :
subst_scope.

#[global]
Instance subst_formula_morphism :
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq))
    (@subst_formula)).
Proof.
exact (fun f_term g_term Eq_term s t Eq_st =>
       eq_ind s (fun t' => subst_formula f_term s = subst_formula g_term t')
         (ext_formula f_term g_term Eq_term s) t Eq_st).
Qed.

#[global]
Instance subst_formula_morphism2 :
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@subst_formula)).
Proof.
exact (fun f_term g_term Eq_term s => ext_formula f_term g_term Eq_term s).
Qed.

#[global]
Instance subst_term_morphism :
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq))
    (@subst_term)).
Proof.
exact (fun f_term g_term Eq_term s t Eq_st =>
       eq_ind s (fun t' => subst_term f_term s = subst_term g_term t')
         (ext_term f_term g_term Eq_term s) t Eq_st).
Qed.

#[global]
Instance subst_term_morphism2 :
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@subst_term)).
Proof.
exact (fun f_term g_term Eq_term s => ext_term f_term g_term Eq_term s).
Qed.

Ltac auto_unfold := repeat
                     unfold VarInstance_term, Var, ids, Subst_term, Subst1,
                      subst1, Up_term_term, Up_term, up_term, Subst_formula,
                      Subst1, subst1.

Tactic Notation "auto_unfold" "in" "*" := repeat
                                           unfold VarInstance_term, Var, ids,
                                            Subst_term, Subst1, subst1,
                                            Up_term_term, Up_term, up_term,
                                            Subst_formula, Subst1, subst1
                                            in *.

Ltac asimpl' := repeat (first
                 [ progress setoid_rewrite substSubst_formula_pointwise
                 | progress setoid_rewrite substSubst_formula
                 | progress setoid_rewrite substSubst_term_pointwise
                 | progress setoid_rewrite substSubst_term
                 | progress setoid_rewrite instId'_formula_pointwise
                 | progress setoid_rewrite instId'_formula
                 | progress setoid_rewrite varL'_term_pointwise
                 | progress setoid_rewrite varL'_term
                 | progress setoid_rewrite instId'_term_pointwise
                 | progress setoid_rewrite instId'_term
                 | progress unfold up_term_term, up_ren
                 | progress cbn[subst_formula subst_term]
                 | progress fsimpl ]).

Ltac asimpl := check_no_evars;
                repeat
                 unfold VarInstance_term, Var, ids, Subst_term, Subst1,
                  subst1, Up_term_term, Up_term, up_term, Subst_formula,
                  Subst1, subst1 in *;
                asimpl'; minimize.

Tactic Notation "asimpl" "in" hyp(J) := revert J; asimpl; intros J.

Tactic Notation "auto_case" := auto_case ltac:(asimpl; cbn; eauto).

Ltac substify := auto_unfold.

Ltac renamify := auto_unfold.

End Core.

Module Extra.

Import Core.

#[global] Hint Opaque subst_formula: rewrite.

#[global] Hint Opaque subst_term: rewrite.

End Extra.

Module interface.

Export Core.

Export Extra.

End interface.

Export interface.
