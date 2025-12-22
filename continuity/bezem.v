(* Formalization of Bezem's STRONGLY MAJORIZABLE FUNCTIONALS OF FINITE TYPE (1985) *)

Require Import Arith.

Set Primitive Projections.

#[universes(polymorphic)]
Inductive box@{i} (A : Type@{i}) : SProp := Box : A -> box A.

(* #[universes(polymorphic)] *)
(* Axiom choice@{i j k} : forall (A : Type@{i}) (B : A -> Type@{j}), (forall x : A, box (B x)) -> box@{k} (forall x : A, B x). *)

Record prod (A : Type) (B : Type) := pair { fst : A; snd : B }.
Arguments pair {_ _}.
Arguments fst {_ _}.
Arguments snd {_ _}.

Inductive ex (A : Set) (B : A -> SProp) : SProp := ex_intro : forall x, B x -> ex A B.

#[universes(polymorphic)]
Inductive subset@{i} (A : Type@{i}) (B : A -> SProp) : Type@{i} := {
  wit : A;
  prf : B wit;
}.

Inductive type : Set :=
| int : type
| prd : forall (σ τ : type), type
| arr : forall (σ τ : type), type.

Record TYPE := mkTYPE {
  elt :> Set;
  rel : elt -> elt -> SProp;
}.

Inductive Int_rel (m n : nat) : SProp := int_rel : Nat.leb n m = true -> Int_rel m n.

Definition Int := mkTYPE nat Int_rel.

Record Arr_rel (A B : TYPE) (fε f : A -> B) : SProp := {
  arr_fun : forall xε x, A.(rel) xε x -> B.(rel) (fε xε) (f x);
  arr_maj : forall xε x, A.(rel) xε x -> B.(rel) (fε xε) (fε x);
}.


Definition Arr_spc {A B : TYPE} (f : A -> B) :=
  ex (A -> B) (fun fε => Arr_rel A B fε f).

Record Arr_elt (A B : TYPE) := {
  arr_elt :> A -> B;
  arr_spc : Arr_spc arr_elt;
}.

Definition Arr (A B : TYPE) : TYPE := mkTYPE (Arr_elt A B) (Arr_rel A B).

Record Prd_rel (A B : TYPE) (pε p : prod A B) : SProp := {
  prd_fst : A.(rel) pε.(fst) p.(fst);
  prd_snd : B.(rel) pε.(snd) p.(snd);
}.

Definition Prd (A B : TYPE) := mkTYPE (prod A B) (Prd_rel A B).

Fixpoint eval (σ : type) := match σ with
| int => Int
| prd σ τ => Prd (eval σ) (eval τ)
| arr σ τ => Arr (eval σ) (eval τ)
end.

Lemma Arr_spc_ret : forall (A B : TYPE) (f : A -> B),
  Arr_rel A B f f -> Arr_spc f.
Proof.
intros; now exists f.
Qed.

Lemma Arr_rel_maj : forall (A B : TYPE) (fε f : A -> B),
  Arr_rel A B fε f -> Arr_rel A B fε fε.
Proof.
intros * [Hfun Hmaj].
constructor.
+ intros; now apply Hmaj.
+ intros; now apply Hmaj.
Qed.

Lemma rel_maj : forall σ xε x, (eval σ).(rel) xε x -> (eval σ).(rel) xε xε.
Proof.
induction σ; intros * Hr; cbn in *.
+ constructor; apply Nat.leb_refl.
+ destruct Hr; constructor; eauto.
+ eapply Arr_rel_maj, Hr.
Qed.

Lemma rel_trans : forall σ x y z, (eval σ).(rel) x y -> (eval σ).(rel) y z -> (eval σ).(rel) x z.
Proof.
induction σ; intros * Hl Hr; cbn in *.
+ destruct Hl, Hr; constructor.
  now apply leb_correct; transitivity y; apply leb_complete.
+ destruct Hl as [Hl1 Hl2], Hr as [Hr1 Hr2]; constructor; eauto.
+ destruct Hl as [Hfl Hml], Hr as [Hfr Hmr]; constructor.
  - intros aε a Ha.
    eapply IHσ2, Hfr; [|eassumption].
    eapply Hfl, rel_maj, Ha.
  - intros aε a Ha.
    now apply Hml.
Qed.

Lemma maj_eval : forall σ (x : eval σ), ex (eval σ) (fun xε => (eval σ).(rel) xε x).
Proof.
induction σ; cbn.
+ intros n; exists n; constructor.
  apply Nat.leb_refl.
+ intros [x y].
  destruct (IHσ1 x) as [xε Hx], (IHσ2 y) as [yε Hy].
  exists (pair xε yε); now constructor; cbn.
+ intros [f [fε Hf]]; cbn in *.
  unshelve econstructor.
  - exists fε; exists fε.
    eapply Arr_rel_maj, Hf.
  - apply Hf.
Qed.

Arguments Build_Arr_elt {_ _} _ {_}.

Definition tK {σ τ} : eval (arr σ (arr τ σ)).
Proof.
cbn.
assert (Hcst : forall x : eval σ, Arr_spc (fun _ : eval τ => x)).
{ intros x; destruct (maj_eval σ x) as [xε Hx].
  exists (fun _ => xε); cbn; constructor.
  - intros; assumption.
  - intros; eapply rel_maj; eassumption. }
unshelve refine (@Build_Arr_elt _ (Arr _ _) (fun x => @Build_Arr_elt _ _ (fun y => x) _) _).
+ apply Hcst.
+ apply Arr_spc_ret.
  constructor; cbn.
  - intros xε x Hx; constructor; cbn; eauto using rel_maj.
  - intros xε x Hx; constructor; cbn; eauto using rel_maj.
Defined.

Lemma Arr_spc_tLam0 :
  forall (Γ σ τ : type) (f : eval (prd Γ σ) -> eval τ) (γ : eval Γ),
  Arr_spc f -> Arr_spc (fun x : eval σ => f (pair γ x)).
Proof.
intros * Hf.
destruct Hf as [fε Hf].
destruct (maj_eval Γ γ) as [γε Hγ].
exists (fun x => fε (pair γε x)).
destruct Hf as [Hff Hmf]; cbn in *.
constructor; cbn.
- intros xε x Hx.
  apply Hff. split; cbn; eauto using rel_maj.
- intros xε x Hx.
  apply Hmf; split; cbn; eauto using rel_maj.
Qed.

Lemma Arr_spc_tLam1 :
  forall (Γ σ τ : type) (f : eval (prd Γ σ) -> eval τ)
  (Hf0 : forall (γ : eval Γ), Arr_spc (fun x : eval σ => f (pair γ x))),
  Arr_spc f ->
  @Arr_spc _ (Arr (eval σ) (eval τ)) (fun γ : eval Γ => @Build_Arr_elt _ _ _ (Hf0 γ)).
Proof.
intros * Hf.
destruct Hf as [fε Hf]; cbn in *.
unshelve eexists (fun γ => Build_Arr_elt (fun x => fε (pair γ x))).
{ eapply Arr_spc_tLam0, Arr_spc_ret, Arr_rel_maj, Hf. }
destruct Hf as [Hff Hmf]; cbn in *.
constructor; cbn.
- intros γε γ Hγ; constructor; cbn; intros xε x Hx.
  * apply Hff; split; cbn; auto.
  * apply Hmf; split; cbn; eauto using rel_maj.
- intros γε γ Hγ; constructor; cbn; intros xε x Hx.
  * apply Hmf; split; cbn; auto.
  * apply Hmf; split; cbn; eauto using rel_maj.
Qed.

Definition tLam {Γ σ τ} : eval (arr (prd Γ σ) τ) -> eval (arr Γ (arr σ τ)).
Proof.
intros [f Hf]; cbn in *.
unshelve eexists (fun γ => Build_Arr_elt (fun x => f (pair γ x))).
+ now apply Arr_spc_tLam0.
+ now apply Arr_spc_tLam1.
Defined.

Definition tApp {Γ σ τ} : eval (arr Γ (arr σ τ)) -> eval (arr Γ σ) -> eval (arr Γ τ).
Proof.
cbn; intros [f Hf] [u Hu].
unshelve eexists (fun γ => f γ (u γ)).
destruct Hf as [fε Hf], Hu as [uε Hu].
exists (fun γ => fε γ (uε γ)).
destruct Hf as [Hff Hmf], Hu as [Hfu Hmu].
constructor.
+ intros γε γ Hγ.
  apply Hff, Hfu; assumption.
+ intros γε γ Hγ.
  apply Hmf, Hmu; assumption.
Defined.

Definition tVar {Γ σ} : eval (arr (prd Γ σ) σ).
Proof.
cbn; unshelve eexists (fun γ => snd γ).
exists (fun γ => snd γ).
constructor.
+ intros xε x Hx; apply Hx.
+ intros xε x Hx; apply Hx.
Defined.

Definition tZero : eval int := 0.
Definition tSucc (n : eval int) : eval int := S n.

Definition tRec {Γ σ} (p0 : eval (arr Γ σ)) (pS : eval (arr (prd (prd Γ int) σ) σ)) : eval (arr (prd Γ int) σ).
Proof.
cbn in *.
exists (fun γ => nat_rect (fun _ => eval σ) (p0 (fst γ)) (fun n r => pS (pair (pair (fst γ) n) r)) (snd γ)).
apply Arr_spc_ret; cbn.
Abort.
