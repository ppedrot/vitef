From ZFKrivine Require Import unscoped Lambda.

Set Primitive Projections.

(*
Class Algebra (I : Instr) (Λ : Type) (Π : Type) := {
  alg_rel : nat -> Λ;
  alg_instr : instr -> Λ;
  alg_lam : Λ -> Λ;
  alg_app : Λ -> Λ -> Λ;
  alg_callcc : Λ;
  alg_throw : Π -> Λ;
  alg_nil : Π;
  alg_cons : Λ -> Π -> Π;
  alg_subs_term : (nat -> Λ) -> Λ -> Λ;
  alg_subs_stack : (nat -> Λ) -> Λ -> Λ;
}.

Arguments alg_rel {I Λ Π} {A} : rename.
Arguments alg_instr {I Λ Π} {A} : rename.
Arguments alg_lam {I Λ Π} {A} : rename.
Arguments alg_app {I Λ Π} {A} : rename.
Arguments alg_callcc {I Λ Π} {A} : rename.
Arguments alg_throw {I Λ Π} {A} : rename.
Arguments alg_nil {I Λ Π} {A} : rename.
Arguments alg_cons {I Λ Π} {A} : rename.
Arguments alg_nil {I Λ Π} {A} : rename.
Arguments alg_cons {I Λ Π} {A} : rename.

Fixpoint eval_term {I Λ Π} {A : Algebra I Λ Π} t :=
match t with
| tRel n => alg_rel n
| tInstr i => alg_instr i
| tLambda t => alg_lam (eval_term t)
| tApp t u => alg_app (eval_term t) (eval_term u)
| tCallcc => alg_callcc
| tThrow π => alg_throw (eval_stack π)
end
with eval_stack  {I Λ Π} {A : Algebra I Λ Π} π :=
match π with
| sNil => alg_nil
| sCons t π => alg_cons (eval_term t) (eval_stack π)
end.

Class Reduction {I Λ Π} (A : Algebra I Λ Π) := {
  red : Λ * Π -> Λ * Π -> Prop;
}.
*)

Record process {I : Instr} := pack { ptrm : term; pstk : stack }.

Arguments pack {I}.

Notation "⟨ t | π ⟩" := (pack t π) (format "⟨ t  |  π ⟩").

Notation "∅" := sNil.
Notation "t · π" := (sCons t π) (at level 45, right associativity).

Class InstrReduction (I : Instr) := { instr_red : instr -> stack -> process -> Prop }.

Arguments instr_red {I IR} : rename.

Inductive step {I : Instr} {IR : InstrReduction I} : process -> process -> Prop :=
| step_prim : forall i π p, instr_red i π p -> step ⟨tInstr i | π⟩ p
| step_push : forall t u π, step ⟨tApp t u | π⟩ ⟨t | u · π⟩
| step_grab : forall t u π, step ⟨tLambda t | u · π⟩ ⟨subst_term (scons u ids) t | π⟩
| step_save : forall t π, step ⟨ tCallcc | t · π ⟩ ⟨t | tThrow π · π⟩
| step_drop : forall t π ρ, step ⟨ tThrow π | t · ρ ⟩ ⟨t | π⟩
.
