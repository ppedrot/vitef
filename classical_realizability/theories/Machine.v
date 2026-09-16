From ZFKrivine Require Import Lambda.

Class Algebra (I : Instr) (Λ : nat -> Type) (Π : nat -> Type) := {
  alg_instr : instr -> Λ 0;
  alg_lam : forall n, (Λ (S n)) -> Λ n;
  alg_app : forall n, Λ n -> Λ n -> Λ n;
  alg_callcc : Λ 0;
  alg_throw : forall n, Π n -> Λ n;
  alg_nil : Π 0;
  alg_cons : forall n, Λ n -> Π n -> Π n;
}.

Class Reduction {I Λ Π} (A : Algebra I Λ Π) := {
  red : Λ 0 * Π 0 -> Λ 0 * Π 0 -> Prop;
}.
