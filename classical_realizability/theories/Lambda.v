From Corelib Require Import Equality.
From Stdlib Require Import Setoid Morphisms Relation_Definitions.
From ZFKrivine Require Import core unscoped.

Lemma ap : forall {A B} (f : A -> B) {x y : A} (e : x = y), f x = f y.
Proof.
intros; now destruct e.
Qed.

Class Instr := { instr : Set }.

Coercion instr : Instr >-> Sortclass.

Section Core.

Variable instr : Instr.

Inductive term : Type :=
  | tRel : nat -> term
  | tInstr : instr -> term
  | tLambda : term -> term -> term
  | tApp : term -> term -> term
  | tCallcc : term
  | tThrow : stack -> term
with stack : Type :=
  | sNil : stack
  | sCons : term -> stack -> stack.

Lemma congr_tInstr {s0 : instr} {t0 : instr} (H0 : s0 = t0) :
  tInstr s0 = tInstr t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => tInstr x) H0)).
Qed.

Lemma congr_tLambda {s0 : term} {s1 : term} {t0 : term} {t1 : term}
  (H0 : s0 = t0) (H1 : s1 = t1) : tLambda s0 s1 = tLambda t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => tLambda x s1) H0))
         (ap (fun x => tLambda t0 x) H1)).
Qed.

Lemma congr_tApp {s0 : term} {s1 : term} {t0 : term} {t1 : term}
  (H0 : s0 = t0) (H1 : s1 = t1) : tApp s0 s1 = tApp t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => tApp x s1) H0))
         (ap (fun x => tApp t0 x) H1)).
Qed.

Lemma congr_tCallcc : tCallcc = tCallcc.
Proof.
exact (eq_refl).
Qed.

Lemma congr_tThrow {s0 : stack} {t0 : stack} (H0 : s0 = t0) :
  tThrow s0 = tThrow t0.
Proof.
exact (eq_trans eq_refl (ap (fun x => tThrow x) H0)).
Qed.

Lemma congr_sNil : sNil = sNil.
Proof.
exact (eq_refl).
Qed.

Lemma congr_sCons {s0 : term} {s1 : stack} {t0 : term} {t1 : stack}
  (H0 : s0 = t0) (H1 : s1 = t1) : sCons s0 s1 = sCons t0 t1.
Proof.
exact (eq_trans (eq_trans eq_refl (ap (fun x => sCons x s1) H0))
         (ap (fun x => sCons t0 x) H1)).
Qed.

Lemma upRen_term_term (xi : nat -> nat) : nat -> nat.
Proof.
exact (up_ren xi).
Defined.

Fixpoint ren_term (xi_term : nat -> nat) (s : term) {struct s} : term :=
  match s with
  | tRel s0 => tRel (xi_term s0)
  | tInstr s0 => tInstr s0
  | tLambda s0 s1 =>
      tLambda (ren_term xi_term s0) (ren_term (upRen_term_term xi_term) s1)
  | tApp s0 s1 => tApp (ren_term xi_term s0) (ren_term xi_term s1)
  | tCallcc => tCallcc
  | tThrow s0 => tThrow (ren_stack xi_term s0)
  end
with ren_stack (xi_term : nat -> nat) (s : stack) {struct s} : stack :=
  match s with
  | sNil => sNil
  | sCons s0 s1 => sCons (ren_term xi_term s0) (ren_stack xi_term s1)
  end.

Lemma up_term_term (sigma : nat -> term) : nat -> term.
Proof.
exact (scons (tRel var_zero) (funcomp (ren_term shift) sigma)).
Defined.

Fixpoint subst_term (sigma_term : nat -> term) (s : term) {struct s} : 
term :=
  match s with
  | tRel s0 => sigma_term s0
  | tInstr s0 => tInstr s0
  | tLambda s0 s1 =>
      tLambda (subst_term sigma_term s0)
        (subst_term (up_term_term sigma_term) s1)
  | tApp s0 s1 => tApp (subst_term sigma_term s0) (subst_term sigma_term s1)
  | tCallcc => tCallcc
  | tThrow s0 => tThrow (subst_stack sigma_term s0)
  end
with subst_stack (sigma_term : nat -> term) (s : stack) {struct s} : 
stack :=
  match s with
  | sNil => sNil
  | sCons s0 s1 =>
      sCons (subst_term sigma_term s0) (subst_stack sigma_term s1)
  end.

Lemma upId_term_term (sigma : nat -> term) (Eq : forall x, sigma x = tRel x)
  : forall x, up_term_term sigma x = tRel x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_term shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint idSubst_term (sigma_term : nat -> term)
(Eq_term : forall x, sigma_term x = tRel x) (s : term) {struct s} :
subst_term sigma_term s = s :=
  match s with
  | tRel s0 => Eq_term s0
  | tInstr s0 => congr_tInstr (eq_refl s0)
  | tLambda s0 s1 =>
      congr_tLambda (idSubst_term sigma_term Eq_term s0)
        (idSubst_term (up_term_term sigma_term) (upId_term_term _ Eq_term) s1)
  | tApp s0 s1 =>
      congr_tApp (idSubst_term sigma_term Eq_term s0)
        (idSubst_term sigma_term Eq_term s1)
  | tCallcc => congr_tCallcc
  | tThrow s0 => congr_tThrow (idSubst_stack sigma_term Eq_term s0)
  end
with idSubst_stack (sigma_term : nat -> term)
(Eq_term : forall x, sigma_term x = tRel x) (s : stack) {struct s} :
subst_stack sigma_term s = s :=
  match s with
  | sNil => congr_sNil
  | sCons s0 s1 =>
      congr_sCons (idSubst_term sigma_term Eq_term s0)
        (idSubst_stack sigma_term Eq_term s1)
  end.

Lemma upExtRen_term_term (xi : nat -> nat) (zeta : nat -> nat)
  (Eq : forall x, xi x = zeta x) :
  forall x, upRen_term_term xi x = upRen_term_term zeta x.
Proof.
exact (fun n => match n with
                | S n' => ap shift (Eq n')
                | O => eq_refl
                end).
Qed.

Fixpoint extRen_term (xi_term : nat -> nat) (zeta_term : nat -> nat)
(Eq_term : forall x, xi_term x = zeta_term x) (s : term) {struct s} :
ren_term xi_term s = ren_term zeta_term s :=
  match s with
  | tRel s0 => ap (tRel) (Eq_term s0)
  | tInstr s0 => congr_tInstr (eq_refl s0)
  | tLambda s0 s1 =>
      congr_tLambda (extRen_term xi_term zeta_term Eq_term s0)
        (extRen_term (upRen_term_term xi_term) (upRen_term_term zeta_term)
           (upExtRen_term_term _ _ Eq_term) s1)
  | tApp s0 s1 =>
      congr_tApp (extRen_term xi_term zeta_term Eq_term s0)
        (extRen_term xi_term zeta_term Eq_term s1)
  | tCallcc => congr_tCallcc
  | tThrow s0 => congr_tThrow (extRen_stack xi_term zeta_term Eq_term s0)
  end
with extRen_stack (xi_term : nat -> nat) (zeta_term : nat -> nat)
(Eq_term : forall x, xi_term x = zeta_term x) (s : stack) {struct s} :
ren_stack xi_term s = ren_stack zeta_term s :=
  match s with
  | sNil => congr_sNil
  | sCons s0 s1 =>
      congr_sCons (extRen_term xi_term zeta_term Eq_term s0)
        (extRen_stack xi_term zeta_term Eq_term s1)
  end.

Lemma upExt_term_term (sigma : nat -> term) (tau : nat -> term)
  (Eq : forall x, sigma x = tau x) :
  forall x, up_term_term sigma x = up_term_term tau x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_term shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint ext_term (sigma_term : nat -> term) (tau_term : nat -> term)
(Eq_term : forall x, sigma_term x = tau_term x) (s : term) {struct s} :
subst_term sigma_term s = subst_term tau_term s :=
  match s with
  | tRel s0 => Eq_term s0
  | tInstr s0 => congr_tInstr (eq_refl s0)
  | tLambda s0 s1 =>
      congr_tLambda (ext_term sigma_term tau_term Eq_term s0)
        (ext_term (up_term_term sigma_term) (up_term_term tau_term)
           (upExt_term_term _ _ Eq_term) s1)
  | tApp s0 s1 =>
      congr_tApp (ext_term sigma_term tau_term Eq_term s0)
        (ext_term sigma_term tau_term Eq_term s1)
  | tCallcc => congr_tCallcc
  | tThrow s0 => congr_tThrow (ext_stack sigma_term tau_term Eq_term s0)
  end
with ext_stack (sigma_term : nat -> term) (tau_term : nat -> term)
(Eq_term : forall x, sigma_term x = tau_term x) (s : stack) {struct s} :
subst_stack sigma_term s = subst_stack tau_term s :=
  match s with
  | sNil => congr_sNil
  | sCons s0 s1 =>
      congr_sCons (ext_term sigma_term tau_term Eq_term s0)
        (ext_stack sigma_term tau_term Eq_term s1)
  end.

Lemma up_ren_ren_term_term (xi : nat -> nat) (zeta : nat -> nat)
  (rho : nat -> nat) (Eq : forall x, funcomp zeta xi x = rho x) :
  forall x,
  funcomp (upRen_term_term zeta) (upRen_term_term xi) x =
  upRen_term_term rho x.
Proof.
exact (up_ren_ren xi zeta rho Eq).
Qed.

Fixpoint compRenRen_term (xi_term : nat -> nat) (zeta_term : nat -> nat)
(rho_term : nat -> nat)
(Eq_term : forall x, funcomp zeta_term xi_term x = rho_term x) (s : term)
{struct s} : ren_term zeta_term (ren_term xi_term s) = ren_term rho_term s :=
  match s with
  | tRel s0 => ap (tRel) (Eq_term s0)
  | tInstr s0 => congr_tInstr (eq_refl s0)
  | tLambda s0 s1 =>
      congr_tLambda (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
        (compRenRen_term (upRen_term_term xi_term)
           (upRen_term_term zeta_term) (upRen_term_term rho_term)
           (up_ren_ren _ _ _ Eq_term) s1)
  | tApp s0 s1 =>
      congr_tApp (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
        (compRenRen_term xi_term zeta_term rho_term Eq_term s1)
  | tCallcc => congr_tCallcc
  | tThrow s0 =>
      congr_tThrow (compRenRen_stack xi_term zeta_term rho_term Eq_term s0)
  end
with compRenRen_stack (xi_term : nat -> nat) (zeta_term : nat -> nat)
(rho_term : nat -> nat)
(Eq_term : forall x, funcomp zeta_term xi_term x = rho_term x) (s : stack)
{struct s} : ren_stack zeta_term (ren_stack xi_term s) = ren_stack rho_term s
:=
  match s with
  | sNil => congr_sNil
  | sCons s0 s1 =>
      congr_sCons (compRenRen_term xi_term zeta_term rho_term Eq_term s0)
        (compRenRen_stack xi_term zeta_term rho_term Eq_term s1)
  end.

Lemma up_ren_subst_term_term (xi : nat -> nat) (tau : nat -> term)
  (theta : nat -> term) (Eq : forall x, funcomp tau xi x = theta x) :
  forall x,
  funcomp (up_term_term tau) (upRen_term_term xi) x = up_term_term theta x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_term shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint compRenSubst_term (xi_term : nat -> nat) (tau_term : nat -> term)
(theta_term : nat -> term)
(Eq_term : forall x, funcomp tau_term xi_term x = theta_term x) (s : term)
{struct s} :
subst_term tau_term (ren_term xi_term s) = subst_term theta_term s :=
  match s with
  | tRel s0 => Eq_term s0
  | tInstr s0 => congr_tInstr (eq_refl s0)
  | tLambda s0 s1 =>
      congr_tLambda
        (compRenSubst_term xi_term tau_term theta_term Eq_term s0)
        (compRenSubst_term (upRen_term_term xi_term) (up_term_term tau_term)
           (up_term_term theta_term) (up_ren_subst_term_term _ _ _ Eq_term)
           s1)
  | tApp s0 s1 =>
      congr_tApp (compRenSubst_term xi_term tau_term theta_term Eq_term s0)
        (compRenSubst_term xi_term tau_term theta_term Eq_term s1)
  | tCallcc => congr_tCallcc
  | tThrow s0 =>
      congr_tThrow
        (compRenSubst_stack xi_term tau_term theta_term Eq_term s0)
  end
with compRenSubst_stack (xi_term : nat -> nat) (tau_term : nat -> term)
(theta_term : nat -> term)
(Eq_term : forall x, funcomp tau_term xi_term x = theta_term x) (s : stack)
{struct s} :
subst_stack tau_term (ren_stack xi_term s) = subst_stack theta_term s :=
  match s with
  | sNil => congr_sNil
  | sCons s0 s1 =>
      congr_sCons (compRenSubst_term xi_term tau_term theta_term Eq_term s0)
        (compRenSubst_stack xi_term tau_term theta_term Eq_term s1)
  end.

Lemma up_subst_ren_term_term (sigma : nat -> term) (zeta_term : nat -> nat)
  (theta : nat -> term)
  (Eq : forall x, funcomp (ren_term zeta_term) sigma x = theta x) :
  forall x,
  funcomp (ren_term (upRen_term_term zeta_term)) (up_term_term sigma) x =
  up_term_term theta x.
Proof.
exact (fun n =>
       match n with
       | S n' =>
           eq_trans
             (compRenRen_term shift (upRen_term_term zeta_term)
                (funcomp shift zeta_term) (fun x => eq_refl) (sigma n'))
             (eq_trans
                (eq_sym
                   (compRenRen_term zeta_term shift (funcomp shift zeta_term)
                      (fun x => eq_refl) (sigma n')))
                (ap (ren_term shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstRen_term (sigma_term : nat -> term)
(zeta_term : nat -> nat) (theta_term : nat -> term)
(Eq_term : forall x, funcomp (ren_term zeta_term) sigma_term x = theta_term x)
(s : term) {struct s} :
ren_term zeta_term (subst_term sigma_term s) = subst_term theta_term s :=
  match s with
  | tRel s0 => Eq_term s0
  | tInstr s0 => congr_tInstr (eq_refl s0)
  | tLambda s0 s1 =>
      congr_tLambda
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0)
        (compSubstRen_term (up_term_term sigma_term)
           (upRen_term_term zeta_term) (up_term_term theta_term)
           (up_subst_ren_term_term _ _ _ Eq_term) s1)
  | tApp s0 s1 =>
      congr_tApp
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0)
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s1)
  | tCallcc => congr_tCallcc
  | tThrow s0 =>
      congr_tThrow
        (compSubstRen_stack sigma_term zeta_term theta_term Eq_term s0)
  end
with compSubstRen_stack (sigma_term : nat -> term) (zeta_term : nat -> nat)
(theta_term : nat -> term)
(Eq_term : forall x, funcomp (ren_term zeta_term) sigma_term x = theta_term x)
(s : stack) {struct s} :
ren_stack zeta_term (subst_stack sigma_term s) = subst_stack theta_term s :=
  match s with
  | sNil => congr_sNil
  | sCons s0 s1 =>
      congr_sCons
        (compSubstRen_term sigma_term zeta_term theta_term Eq_term s0)
        (compSubstRen_stack sigma_term zeta_term theta_term Eq_term s1)
  end.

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
             (compRenSubst_term shift (up_term_term tau_term)
                (funcomp (up_term_term tau_term) shift) (fun x => eq_refl)
                (sigma n'))
             (eq_trans
                (eq_sym
                   (compSubstRen_term tau_term shift
                      (funcomp (ren_term shift) tau_term) (fun x => eq_refl)
                      (sigma n')))
                (ap (ren_term shift) (Eq n')))
       | O => eq_refl
       end).
Qed.

Fixpoint compSubstSubst_term (sigma_term : nat -> term)
(tau_term : nat -> term) (theta_term : nat -> term)
(Eq_term : forall x,
           funcomp (subst_term tau_term) sigma_term x = theta_term x)
(s : term) {struct s} :
subst_term tau_term (subst_term sigma_term s) = subst_term theta_term s :=
  match s with
  | tRel s0 => Eq_term s0
  | tInstr s0 => congr_tInstr (eq_refl s0)
  | tLambda s0 s1 =>
      congr_tLambda
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0)
        (compSubstSubst_term (up_term_term sigma_term)
           (up_term_term tau_term) (up_term_term theta_term)
           (up_subst_subst_term_term _ _ _ Eq_term) s1)
  | tApp s0 s1 =>
      congr_tApp
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0)
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s1)
  | tCallcc => congr_tCallcc
  | tThrow s0 =>
      congr_tThrow
        (compSubstSubst_stack sigma_term tau_term theta_term Eq_term s0)
  end
with compSubstSubst_stack (sigma_term : nat -> term) (tau_term : nat -> term)
(theta_term : nat -> term)
(Eq_term : forall x,
           funcomp (subst_term tau_term) sigma_term x = theta_term x)
(s : stack) {struct s} :
subst_stack tau_term (subst_stack sigma_term s) = subst_stack theta_term s :=
  match s with
  | sNil => congr_sNil
  | sCons s0 s1 =>
      congr_sCons
        (compSubstSubst_term sigma_term tau_term theta_term Eq_term s0)
        (compSubstSubst_stack sigma_term tau_term theta_term Eq_term s1)
  end.

Lemma renRen_term (xi_term : nat -> nat) (zeta_term : nat -> nat) (s : term)
  :
  ren_term zeta_term (ren_term xi_term s) =
  ren_term (funcomp zeta_term xi_term) s.
Proof.
exact (compRenRen_term xi_term zeta_term _ (fun n => eq_refl) s).
Qed.

Lemma renRen'_term_pointwise (xi_term : nat -> nat) (zeta_term : nat -> nat)
  :
  pointwise_relation _ eq (funcomp (ren_term zeta_term) (ren_term xi_term))
    (ren_term (funcomp zeta_term xi_term)).
Proof.
exact (fun s => compRenRen_term xi_term zeta_term _ (fun n => eq_refl) s).
Qed.

Lemma renRen_stack (xi_term : nat -> nat) (zeta_term : nat -> nat)
  (s : stack) :
  ren_stack zeta_term (ren_stack xi_term s) =
  ren_stack (funcomp zeta_term xi_term) s.
Proof.
exact (compRenRen_stack xi_term zeta_term _ (fun n => eq_refl) s).
Qed.

Lemma renRen'_stack_pointwise (xi_term : nat -> nat) (zeta_term : nat -> nat)
  :
  pointwise_relation _ eq (funcomp (ren_stack zeta_term) (ren_stack xi_term))
    (ren_stack (funcomp zeta_term xi_term)).
Proof.
exact (fun s => compRenRen_stack xi_term zeta_term _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_term (xi_term : nat -> nat) (tau_term : nat -> term)
  (s : term) :
  subst_term tau_term (ren_term xi_term s) =
  subst_term (funcomp tau_term xi_term) s.
Proof.
exact (compRenSubst_term xi_term tau_term _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_term_pointwise (xi_term : nat -> nat) (tau_term : nat -> term)
  :
  pointwise_relation _ eq (funcomp (subst_term tau_term) (ren_term xi_term))
    (subst_term (funcomp tau_term xi_term)).
Proof.
exact (fun s => compRenSubst_term xi_term tau_term _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_stack (xi_term : nat -> nat) (tau_term : nat -> term)
  (s : stack) :
  subst_stack tau_term (ren_stack xi_term s) =
  subst_stack (funcomp tau_term xi_term) s.
Proof.
exact (compRenSubst_stack xi_term tau_term _ (fun n => eq_refl) s).
Qed.

Lemma renSubst_stack_pointwise (xi_term : nat -> nat)
  (tau_term : nat -> term) :
  pointwise_relation _ eq
    (funcomp (subst_stack tau_term) (ren_stack xi_term))
    (subst_stack (funcomp tau_term xi_term)).
Proof.
exact (fun s => compRenSubst_stack xi_term tau_term _ (fun n => eq_refl) s).
Qed.

Lemma substRen_term (sigma_term : nat -> term) (zeta_term : nat -> nat)
  (s : term) :
  ren_term zeta_term (subst_term sigma_term s) =
  subst_term (funcomp (ren_term zeta_term) sigma_term) s.
Proof.
exact (compSubstRen_term sigma_term zeta_term _ (fun n => eq_refl) s).
Qed.

Lemma substRen_term_pointwise (sigma_term : nat -> term)
  (zeta_term : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_term zeta_term) (subst_term sigma_term))
    (subst_term (funcomp (ren_term zeta_term) sigma_term)).
Proof.
exact (fun s => compSubstRen_term sigma_term zeta_term _ (fun n => eq_refl) s).
Qed.

Lemma substRen_stack (sigma_term : nat -> term) (zeta_term : nat -> nat)
  (s : stack) :
  ren_stack zeta_term (subst_stack sigma_term s) =
  subst_stack (funcomp (ren_term zeta_term) sigma_term) s.
Proof.
exact (compSubstRen_stack sigma_term zeta_term _ (fun n => eq_refl) s).
Qed.

Lemma substRen_stack_pointwise (sigma_term : nat -> term)
  (zeta_term : nat -> nat) :
  pointwise_relation _ eq
    (funcomp (ren_stack zeta_term) (subst_stack sigma_term))
    (subst_stack (funcomp (ren_term zeta_term) sigma_term)).
Proof.
exact (fun s =>
       compSubstRen_stack sigma_term zeta_term _ (fun n => eq_refl) s).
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

Lemma substSubst_stack (sigma_term : nat -> term) (tau_term : nat -> term)
  (s : stack) :
  subst_stack tau_term (subst_stack sigma_term s) =
  subst_stack (funcomp (subst_term tau_term) sigma_term) s.
Proof.
exact (compSubstSubst_stack sigma_term tau_term _ (fun n => eq_refl) s).
Qed.

Lemma substSubst_stack_pointwise (sigma_term : nat -> term)
  (tau_term : nat -> term) :
  pointwise_relation _ eq
    (funcomp (subst_stack tau_term) (subst_stack sigma_term))
    (subst_stack (funcomp (subst_term tau_term) sigma_term)).
Proof.
exact (fun s =>
       compSubstSubst_stack sigma_term tau_term _ (fun n => eq_refl) s).
Qed.

Lemma rinstInst_up_term_term (xi : nat -> nat) (sigma : nat -> term)
  (Eq : forall x, funcomp (tRel) xi x = sigma x) :
  forall x, funcomp (tRel) (upRen_term_term xi) x = up_term_term sigma x.
Proof.
exact (fun n =>
       match n with
       | S n' => ap (ren_term shift) (Eq n')
       | O => eq_refl
       end).
Qed.

Fixpoint rinst_inst_term (xi_term : nat -> nat) (sigma_term : nat -> term)
(Eq_term : forall x, funcomp (tRel) xi_term x = sigma_term x) (s : term)
{struct s} : ren_term xi_term s = subst_term sigma_term s :=
  match s with
  | tRel s0 => Eq_term s0
  | tInstr s0 => congr_tInstr (eq_refl s0)
  | tLambda s0 s1 =>
      congr_tLambda (rinst_inst_term xi_term sigma_term Eq_term s0)
        (rinst_inst_term (upRen_term_term xi_term) (up_term_term sigma_term)
           (rinstInst_up_term_term _ _ Eq_term) s1)
  | tApp s0 s1 =>
      congr_tApp (rinst_inst_term xi_term sigma_term Eq_term s0)
        (rinst_inst_term xi_term sigma_term Eq_term s1)
  | tCallcc => congr_tCallcc
  | tThrow s0 =>
      congr_tThrow (rinst_inst_stack xi_term sigma_term Eq_term s0)
  end
with rinst_inst_stack (xi_term : nat -> nat) (sigma_term : nat -> term)
(Eq_term : forall x, funcomp (tRel) xi_term x = sigma_term x) (s : stack)
{struct s} : ren_stack xi_term s = subst_stack sigma_term s :=
  match s with
  | sNil => congr_sNil
  | sCons s0 s1 =>
      congr_sCons (rinst_inst_term xi_term sigma_term Eq_term s0)
        (rinst_inst_stack xi_term sigma_term Eq_term s1)
  end.

Lemma rinstInst'_term (xi_term : nat -> nat) (s : term) :
  ren_term xi_term s = subst_term (funcomp (tRel) xi_term) s.
Proof.
exact (rinst_inst_term xi_term _ (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_term_pointwise (xi_term : nat -> nat) :
  pointwise_relation _ eq (ren_term xi_term)
    (subst_term (funcomp (tRel) xi_term)).
Proof.
exact (fun s => rinst_inst_term xi_term _ (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_stack (xi_term : nat -> nat) (s : stack) :
  ren_stack xi_term s = subst_stack (funcomp (tRel) xi_term) s.
Proof.
exact (rinst_inst_stack xi_term _ (fun n => eq_refl) s).
Qed.

Lemma rinstInst'_stack_pointwise (xi_term : nat -> nat) :
  pointwise_relation _ eq (ren_stack xi_term)
    (subst_stack (funcomp (tRel) xi_term)).
Proof.
exact (fun s => rinst_inst_stack xi_term _ (fun n => eq_refl) s).
Qed.

Lemma instId'_term (s : term) : subst_term (tRel) s = s.
Proof.
exact (idSubst_term (tRel) (fun n => eq_refl) s).
Qed.

Lemma instId'_term_pointwise : pointwise_relation _ eq (subst_term (tRel)) id.
Proof.
exact (fun s => idSubst_term (tRel) (fun n => eq_refl) s).
Qed.

Lemma instId'_stack (s : stack) : subst_stack (tRel) s = s.
Proof.
exact (idSubst_stack (tRel) (fun n => eq_refl) s).
Qed.

Lemma instId'_stack_pointwise :
  pointwise_relation _ eq (subst_stack (tRel)) id.
Proof.
exact (fun s => idSubst_stack (tRel) (fun n => eq_refl) s).
Qed.

Lemma rinstId'_term (s : term) : ren_term id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_term s) (rinstInst'_term id s)).
Qed.

Lemma rinstId'_term_pointwise : pointwise_relation _ eq (@ren_term id) id.
Proof.
exact (fun s =>
       eq_ind_r (fun t => t = s) (instId'_term s) (rinstInst'_term id s)).
Qed.

Lemma rinstId'_stack (s : stack) : ren_stack id s = s.
Proof.
exact (eq_ind_r (fun t => t = s) (instId'_stack s) (rinstInst'_stack id s)).
Qed.

Lemma rinstId'_stack_pointwise : pointwise_relation _ eq (@ren_stack id) id.
Proof.
exact (fun s =>
       eq_ind_r (fun t => t = s) (instId'_stack s) (rinstInst'_stack id s)).
Qed.

Lemma varL'_term (sigma_term : nat -> term) (x : nat) :
  subst_term sigma_term (tRel x) = sigma_term x.
Proof.
exact (eq_refl).
Qed.

Lemma varL'_term_pointwise (sigma_term : nat -> term) :
  pointwise_relation _ eq (funcomp (subst_term sigma_term) (tRel)) sigma_term.
Proof.
exact (fun x => eq_refl).
Qed.

Lemma varLRen'_term (xi_term : nat -> nat) (x : nat) :
  ren_term xi_term (tRel x) = tRel (xi_term x).
Proof.
exact (eq_refl).
Qed.

Lemma varLRen'_term_pointwise (xi_term : nat -> nat) :
  pointwise_relation _ eq (funcomp (ren_term xi_term) (tRel))
    (funcomp (tRel) xi_term).
Proof.
exact (fun x => eq_refl).
Qed.

Class Up_stack X Y :=
    up_stack : X -> Y.

Class Up_term X Y :=
    up_term : X -> Y.

#[global] Instance Subst_stack : (Subst1 _ _ _) := @subst_stack.

#[global] Instance Subst_term : (Subst1 _ _ _) := @subst_term.

#[global] Instance Up_term_term : (Up_term _ _) := @up_term_term.

#[global] Instance Ren_stack : (Ren1 _ _ _) := @ren_stack.

#[global] Instance Ren_term : (Ren1 _ _ _) := @ren_term.

#[global]
Instance VarInstance_term : (Var _ _) := @tRel.

Notation "s [ sigma_term ]" := (subst_stack sigma_term s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__stack" := up_stack (only printing)  : subst_scope.

Notation "s [ sigma_term ]" := (subst_term sigma_term s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "↑__term" := up_term (only printing)  : subst_scope.

Notation "↑__term" := up_term_term (only printing)  : subst_scope.

Notation "s ⟨ xi_term ⟩" := (ren_stack xi_term s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "s ⟨ xi_term ⟩" := (ren_term xi_term s)
( at level 7, left associativity, only printing)  : subst_scope.

Notation "'var'" := tRel ( at level 1, only printing)  : subst_scope.

Notation "x '__term'" := (@ids _ _ VarInstance_term x)
( at level 5, format "x __term", only printing)  : subst_scope.

Notation "x '__term'" := (tRel x) ( at level 5, format "x __term")  :
subst_scope.

#[global]
Instance subst_stack_morphism :
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq))
    (@subst_stack)).
Proof.
exact (fun f_term g_term Eq_term s t Eq_st =>
       eq_ind s (fun t' => subst_stack f_term s = subst_stack g_term t')
         (ext_stack f_term g_term Eq_term s) t Eq_st).
Qed.

#[global]
Instance subst_stack_morphism2 :
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@subst_stack)).
Proof.
exact (fun f_term g_term Eq_term s => ext_stack f_term g_term Eq_term s).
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

#[global]
Instance ren_stack_morphism :
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq))
    (@ren_stack)).
Proof.
exact (fun f_term g_term Eq_term s t Eq_st =>
       eq_ind s (fun t' => ren_stack f_term s = ren_stack g_term t')
         (extRen_stack f_term g_term Eq_term s) t Eq_st).
Qed.

#[global]
Instance ren_stack_morphism2 :
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@ren_stack)).
Proof.
exact (fun f_term g_term Eq_term s => extRen_stack f_term g_term Eq_term s).
Qed.

#[global]
Instance ren_term_morphism :
 (Proper (respectful (pointwise_relation _ eq) (respectful eq eq))
    (@ren_term)).
Proof.
exact (fun f_term g_term Eq_term s t Eq_st =>
       eq_ind s (fun t' => ren_term f_term s = ren_term g_term t')
         (extRen_term f_term g_term Eq_term s) t Eq_st).
Qed.

#[global]
Instance ren_term_morphism2 :
 (Proper (respectful (pointwise_relation _ eq) (pointwise_relation _ eq))
    (@ren_term)).
Proof.
exact (fun f_term g_term Eq_term s => extRen_term f_term g_term Eq_term s).
Qed.

Ltac auto_unfold := repeat
                     unfold VarInstance_term, Var, ids, Ren_term, Ren1, ren1,
                      Ren_stack, Ren1, ren1, Up_term_term, Up_term, up_term,
                      Subst_term, Subst1, subst1, Subst_stack, Subst1, subst1.

Tactic Notation "auto_unfold" "in" "*" := repeat
                                           unfold VarInstance_term, Var, ids,
                                            Ren_term, Ren1, ren1, Ren_stack,
                                            Ren1, ren1, Up_term_term,
                                            Up_term, up_term, Subst_term,
                                            Subst1, subst1, Subst_stack,
                                            Subst1, subst1 in *.

Ltac asimpl' := repeat (first
                 [ progress setoid_rewrite substSubst_stack_pointwise
                 | progress setoid_rewrite substSubst_stack
                 | progress setoid_rewrite substSubst_term_pointwise
                 | progress setoid_rewrite substSubst_term
                 | progress setoid_rewrite substRen_stack_pointwise
                 | progress setoid_rewrite substRen_stack
                 | progress setoid_rewrite substRen_term_pointwise
                 | progress setoid_rewrite substRen_term
                 | progress setoid_rewrite renSubst_stack_pointwise
                 | progress setoid_rewrite renSubst_stack
                 | progress setoid_rewrite renSubst_term_pointwise
                 | progress setoid_rewrite renSubst_term
                 | progress setoid_rewrite renRen'_stack_pointwise
                 | progress setoid_rewrite renRen_stack
                 | progress setoid_rewrite renRen'_term_pointwise
                 | progress setoid_rewrite renRen_term
                 | progress setoid_rewrite varLRen'_term_pointwise
                 | progress setoid_rewrite varLRen'_term
                 | progress setoid_rewrite varL'_term_pointwise
                 | progress setoid_rewrite varL'_term
                 | progress setoid_rewrite rinstId'_stack_pointwise
                 | progress setoid_rewrite rinstId'_stack
                 | progress setoid_rewrite rinstId'_term_pointwise
                 | progress setoid_rewrite rinstId'_term
                 | progress setoid_rewrite instId'_stack_pointwise
                 | progress setoid_rewrite instId'_stack
                 | progress setoid_rewrite instId'_term_pointwise
                 | progress setoid_rewrite instId'_term
                 | progress unfold up_term_term, upRen_term_term, up_ren
                 | progress cbn[subst_stack subst_term ren_stack ren_term]
                 | progress fsimpl ]).

Ltac asimpl := check_no_evars;
                repeat
                 unfold VarInstance_term, Var, ids, Ren_term, Ren1, ren1,
                  Ren_stack, Ren1, ren1, Up_term_term, Up_term, up_term,
                  Subst_term, Subst1, subst1, Subst_stack, Subst1, subst1
                  in *;
                asimpl'; minimize.

Tactic Notation "asimpl" "in" hyp(J) := revert J; asimpl; intros J.

Tactic Notation "auto_case" := auto_case ltac:(asimpl; cbn; eauto).

Ltac substify := auto_unfold; try setoid_rewrite rinstInst'_stack_pointwise;
                  try setoid_rewrite rinstInst'_stack;
                  try setoid_rewrite rinstInst'_term_pointwise;
                  try setoid_rewrite rinstInst'_term.

Ltac renamify := auto_unfold;
                  try setoid_rewrite_left rinstInst'_stack_pointwise;
                  try setoid_rewrite_left rinstInst'_stack;
                  try setoid_rewrite_left rinstInst'_term_pointwise;
                  try setoid_rewrite_left rinstInst'_term.

End Core.

Module Extra.

#[global] Hint Opaque subst_term: rewrite.

#[global] Hint Opaque ren_term: rewrite.

End Extra.
