instr : Type
term(tRel) : Type
stack : Type
tInstr : instr -> term
tLambda : term -> (bind term in term) -> term
tApp : term -> term -> term
tCallcc : term
tThrow : stack -> term

sNil : stack
sCons : term -> stack -> stack
