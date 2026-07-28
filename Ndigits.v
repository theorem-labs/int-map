(************************************************************************)
(* Compatibility module for IntMap.                                     *)
(*                                                                      *)
(* Stdlib.NArith.Ndigits was removed from the standard library (Coq     *)
(* 8.20 / Rocq 9), and a batch of Nxxx compatibility notations for the  *)
(* N operations was removed from BinNat even earlier.  IntMap is built  *)
(* entirely on top of them, so the parts it needs are reproduced here,  *)
(* verbatim from the last standard-library version of Ndigits.v (the    *)
(* bit-vector section, which IntMap does not use, is omitted).          *)
(*                                                                      *)
(* Original file: theories/NArith/Ndigits.v of the Coq standard         *)
(* library, distributed under the GNU LGPL 2.1, same licence as IntMap. *)
(************************************************************************)

(************************************************************************)
(*         *   The Coq Proof Assistant / The Coq Development Team       *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

Require Import Bool Morphisms Setoid BinPos BinNat PeanoNat Pnat Nnat Peano_dec.

Local Open Scope N_scope.

(** Compatibility notations that used to live in BinNat *)

Notation Ndiscr := N.discr (only parsing).
Notation Ndiv2 := N.div2 (only parsing).
Notation Ndouble := N.double (only parsing).
Notation Ndouble_inj := N.double_inj (only parsing).
Notation Neqb := N.eqb (only parsing).
Notation Neqb_eq := N.eqb_eq (only parsing).
Notation Nle := N.le (only parsing).
Notation Nle_trans := N.le_trans (only parsing).
Notation Nmin := N.min (only parsing).

(** This file is mostly obsolete, see directly [BinNat] now. *)
Local Set Warnings "-deprecated".

(** Compatibility names for some bitwise operations *)

Notation Pxor := Pos.lxor (only parsing).
Notation Nxor := N.lxor (only parsing).
Notation Pbit := Pos.testbit_nat (only parsing).
Notation Nbit := N.testbit_nat (only parsing).

Notation Nxor_eq := N.lxor_eq (only parsing).
Notation Nxor_comm := N.lxor_comm (only parsing).
Notation Nxor_assoc := N.lxor_assoc (only parsing).
Notation Nxor_neutral_left := N.lxor_0_l (only parsing).
Notation Nxor_neutral_right := N.lxor_0_r (only parsing).
Notation Nxor_nilpotent := N.lxor_nilpotent (only parsing).

(** Equivalence of bit-testing functions,
    either with index in [N] or in [nat]. *)

Lemma Ptestbit_Pbit :
 forall p n, Pos.testbit p (N.of_nat n) = Pos.testbit_nat p n.
Proof.
 intro p; induction p as [p IH|p IH| ]; intros [|n]; simpl; trivial;
  rewrite <- IH; f_equal; rewrite (pred_Sn n) at 2; now rewrite Nat2N.inj_pred.
Qed.

Lemma Ntestbit_Nbit : forall a n, N.testbit a (N.of_nat n) = N.testbit_nat a n.
Proof.
  intro a; destruct a.
  - trivial.
  - apply Ptestbit_Pbit.
Qed.

Lemma Pbit_Ptestbit :
 forall p n, Pos.testbit_nat p (N.to_nat n) = Pos.testbit p n.
Proof.
 intros; now rewrite <- Ptestbit_Pbit, N2Nat.id.
Qed.

Lemma Nbit_Ntestbit :
 forall a n, N.testbit_nat a (N.to_nat n) = N.testbit a n.
Proof.
  intro a; destruct a.
  - trivial.
  - apply Pbit_Ptestbit.
Qed.

(** Equivalence of shifts, index in [N] or [nat] *)

Lemma Nshiftr_nat_S : forall a n,
 N.shiftr_nat a (S n) = N.div2 (N.shiftr_nat a n).
Proof.
 reflexivity.
Qed.

Lemma Nshiftl_nat_S : forall a n,
 N.shiftl_nat a (S n) = N.double (N.shiftl_nat a n).
Proof.
 reflexivity.
Qed.

Lemma Nshiftr_nat_equiv :
 forall a n, N.shiftr_nat a (N.to_nat n) = N.shiftr a n.
Proof.
  intros a [|n]; simpl.
  - unfold N.shiftr_nat.
    trivial.
  - symmetry. apply Pos2Nat.inj_iter.
Qed.

Lemma Nshiftr_equiv_nat :
 forall a n, N.shiftr a (N.of_nat n) = N.shiftr_nat a n.
Proof.
 intros. now rewrite <- Nshiftr_nat_equiv, Nat2N.id.
Qed.

Lemma Nshiftl_nat_equiv :
 forall a n, N.shiftl_nat a (N.to_nat n) = N.shiftl a n.
Proof.
 intros [|a] [|n]; simpl; unfold N.shiftl_nat; trivial.
 - induction (Pos.to_nat n) as [|? H]; simpl; now try rewrite H.
 - rewrite <- Pos2Nat.inj_iter. symmetry. now apply Pos.iter_swap_gen.
Qed.

Lemma Nshiftl_equiv_nat :
 forall a n, N.shiftl a (N.of_nat n) = N.shiftl_nat a n.
Proof.
 intros. now rewrite <- Nshiftl_nat_equiv, Nat2N.id.
Qed.

(** Correctness proofs for shifts, nat version *)

Lemma Nshiftr_nat_spec : forall a n m,
  N.testbit_nat (N.shiftr_nat a n) m = N.testbit_nat a (m+n).
Proof.
 intros a n; induction n as [|n IHn]; intros m.
 - now rewrite Nat.add_0_r.
 - simpl. rewrite Nat.add_succ_r, <- Nat.add_succ_l, <- IHn.
   destruct (N.shiftr_nat a n) as [|[p|p|]]; simpl; trivial.
Qed.

Lemma Nshiftl_nat_spec_high : forall a n m, (n<=m)%nat ->
  N.testbit_nat (N.shiftl_nat a n) m = N.testbit_nat a (m-n).
Proof.
 intros a n; induction n as [|n IHn]; intros m H.
 - now rewrite Nat.sub_0_r.
 - destruct m.
   + inversion H.
   + apply le_S_n in H.
     simpl. rewrite <- IHn; trivial.
     destruct (N.shiftl_nat a n) as [|[p|p|]]; simpl; trivial.
Qed.

Lemma Nshiftl_nat_spec_low : forall a n m, (m<n)%nat ->
 N.testbit_nat (N.shiftl_nat a n) m = false.
Proof.
  intros a n; induction n as [|n IHn]; intros m H.
  - inversion H.
  - rewrite Nshiftl_nat_S.
    destruct m as [|m].
    + destruct (N.shiftl_nat a n); trivial.
    + apply Nat.succ_lt_mono in H.
      specialize (IHn m H).
      destruct (N.shiftl_nat a n); trivial.
Qed.

(** A left shift for positive numbers (used in BigN) *)

Lemma Pshiftl_nat_0 : forall p, Pos.shiftl_nat p 0 = p.
Proof. reflexivity. Qed.

Lemma Pshiftl_nat_S :
 forall p n, Pos.shiftl_nat p (S n) = xO (Pos.shiftl_nat p n).
Proof. reflexivity. Qed.

Lemma Pshiftl_nat_N :
 forall p n, Npos (Pos.shiftl_nat p n) = N.shiftl_nat (Npos p) n.
Proof.
 unfold Pos.shiftl_nat, N.shiftl_nat.
 intros p n; induction n as [|n IHn]; simpl; auto. now rewrite <- IHn.
Qed.

Lemma Pshiftl_nat_plus : forall n m p,
  Pos.shiftl_nat p (m + n) = Pos.shiftl_nat (Pos.shiftl_nat p n) m.
Proof.
  intros n m; induction m; simpl; intros.
  - reflexivity.
  - now f_equal.
Qed.

(** Semantics of bitwise operations with respect to [N.testbit_nat] *)

Lemma Pxor_semantics p p' n :
 N.testbit_nat (Pos.lxor p p') n = xorb (Pos.testbit_nat p n) (Pos.testbit_nat p' n).
Proof.
 rewrite <- Ntestbit_Nbit, <- !Ptestbit_Pbit. apply N.pos_lxor_spec.
Qed.

Lemma Nxor_semantics a a' n :
 N.testbit_nat (N.lxor a a') n = xorb (N.testbit_nat a n) (N.testbit_nat a' n).
Proof.
 rewrite <- !Ntestbit_Nbit. apply N.lxor_spec.
Qed.

Lemma Por_semantics p p' n :
 Pos.testbit_nat (Pos.lor p p') n = (Pos.testbit_nat p n) || (Pos.testbit_nat p' n).
Proof.
 rewrite <- !Ptestbit_Pbit. apply N.pos_lor_spec.
Qed.

Lemma Nor_semantics a a' n :
 N.testbit_nat (N.lor a a') n = (N.testbit_nat a n) || (N.testbit_nat a' n).
Proof.
 rewrite <- !Ntestbit_Nbit. apply N.lor_spec.
Qed.

Lemma Pand_semantics p p' n :
 N.testbit_nat (Pos.land p p') n = (Pos.testbit_nat p n) && (Pos.testbit_nat p' n).
Proof.
 rewrite <- Ntestbit_Nbit, <- !Ptestbit_Pbit. apply N.pos_land_spec.
Qed.

Lemma Nand_semantics a a' n :
 N.testbit_nat (N.land a a') n = (N.testbit_nat a n) && (N.testbit_nat a' n).
Proof.
 rewrite <- !Ntestbit_Nbit. apply N.land_spec.
Qed.

Lemma Pdiff_semantics p p' n :
 N.testbit_nat (Pos.ldiff p p') n = (Pos.testbit_nat p n) && negb (Pos.testbit_nat p' n).
Proof.
 rewrite <- Ntestbit_Nbit, <- !Ptestbit_Pbit. apply N.pos_ldiff_spec.
Qed.

Lemma Ndiff_semantics a a' n :
 N.testbit_nat (N.ldiff a a') n = (N.testbit_nat a n) && negb (N.testbit_nat a' n).
Proof.
 rewrite <- !Ntestbit_Nbit. apply N.ldiff_spec.
Qed.

(** Equality over functional streams of bits *)

Definition eqf (f g:nat -> bool) := forall n:nat, f n = g n.

#[global]
Program Instance eqf_equiv : Equivalence eqf.

Local Infix "==" := eqf (at level 70, no associativity).

(** If two numbers produce the same stream of bits, they are equal. *)

Local Notation Step H := (fun n => H (S n)).

Lemma Pbit_faithful_0 : forall p, ~(Pos.testbit_nat p == (fun _ => false)).
Proof.
 intros p; induction p as [p IHp|p IHp| ]; intros H; try discriminate (H O).
  apply (IHp (Step H)).
Qed.

Lemma Pbit_faithful : forall p p', Pos.testbit_nat p == Pos.testbit_nat p' -> p = p'.
Proof.
 intros p; induction p as [p IHp|p IHp| ]; intros [p'|p'|] H; trivial;
  try discriminate (H O).
 - f_equal. apply (IHp _ (Step H)).
 - destruct (Pbit_faithful_0 _ (Step H)).
 - f_equal. apply (IHp _ (Step H)).
 - symmetry in H. destruct (Pbit_faithful_0 _ (Step H)).
Qed.

Lemma Nbit_faithful : forall n n', N.testbit_nat n == N.testbit_nat n' -> n = n'.
Proof.
 intros [|p] [|p'] H; trivial.
 - symmetry in H. destruct (Pbit_faithful_0 _ H).
 - destruct (Pbit_faithful_0 _ H).
 - f_equal. apply Pbit_faithful, H.
Qed.

Lemma Nbit_faithful_iff : forall n n', N.testbit_nat n == N.testbit_nat n' <-> n = n'.
Proof.
  split.
  - apply Nbit_faithful.
  - intros; now subst.
Qed.

Local Close Scope N_scope.

(** Checking whether a number is odd, i.e.
   if its lower bit is set. *)

Notation Nbit0 := N.odd (only parsing).

Definition Nodd (n:N) := N.odd n = true.
Definition Neven (n:N) := N.odd n = false.

Lemma Nbit0_correct : forall n:N, N.testbit_nat n 0 = N.odd n.
Proof.
  intros n; destruct n as [|p]; trivial.
  destruct p; trivial.
Qed.

Lemma Ndouble_bit0 : forall n:N, N.odd (N.double n) = false.
Proof.
  intros n; destruct n; trivial.
Qed.

Lemma Ndouble_plus_one_bit0 :
 forall n:N, N.odd (N.succ_double n) = true.
Proof.
  intros n; destruct n; trivial.
Qed.

Lemma Ndiv2_double :
 forall n:N, Neven n -> N.double (N.div2 n) = n.
Proof.
  intros n; destruct n as [|p].
  - trivial.
  - destruct p.
    + intro H. discriminate H.
    + intros. reflexivity.
    + intro H. discriminate H.
Qed.

Lemma Ndiv2_double_plus_one :
 forall n:N, Nodd n -> N.succ_double (N.div2 n) = n.
Proof.
  intros n; destruct n as [|p].
  - intro H. discriminate H.
  - destruct p.
    + intros. reflexivity.
    + intro H. discriminate H.
    + intro. reflexivity.
Qed.

Lemma Ndiv2_correct :
 forall (a:N) (n:nat), N.testbit_nat (N.div2 a) n = N.testbit_nat a (S n).
Proof.
  intros a; destruct a as [|p]; trivial.
  destruct p; trivial.
Qed.

Lemma Nxor_bit0 :
 forall a a':N, N.odd (N.lxor a a') = xorb (N.odd a) (N.odd a').
Proof.
  intros a a'. rewrite <- Nbit0_correct, (Nxor_semantics a a' O).
  rewrite Nbit0_correct, Nbit0_correct. reflexivity.
Qed.

Lemma Nxor_div2 :
 forall a a':N, N.div2 (N.lxor a a') = N.lxor (N.div2 a) (N.div2 a').
Proof.
  intros a a'. apply Nbit_faithful. unfold eqf. intro n.
  rewrite (Nxor_semantics (N.div2 a) (N.div2 a') n), Ndiv2_correct, (Nxor_semantics a a' (S n)).
  rewrite 2! Ndiv2_correct.
  reflexivity.
Qed.

Lemma Nneg_bit0 :
 forall a a':N,
   N.odd (N.lxor a a') = true -> N.odd a = negb (N.odd a').
Proof.
  intros a a' H.
  rewrite <- true_xorb, <- H, Nxor_bit0, xorb_assoc, 
    xorb_nilpotent, xorb_false.
  reflexivity.
Qed.

Lemma Nneg_bit0_1 :
 forall a a':N, N.lxor a a' = Npos 1 -> N.odd a = negb (N.odd a').
Proof.
  intros a a' H. apply Nneg_bit0. rewrite H. reflexivity.
Qed.

Lemma Nneg_bit0_2 :
 forall (a a':N) (p:positive),
   N.lxor a a' = Npos (xI p) -> N.odd a = negb (N.odd a').
Proof.
  intros a a' p H. apply Nneg_bit0. rewrite H. reflexivity.
Qed.

Lemma Nsame_bit0 :
 forall (a a':N) (p:positive),
   N.lxor a a' = Npos (xO p) -> N.odd a = N.odd a'.
Proof.
  intros a a' p H. rewrite <- (xorb_false (N.odd a)).
  assert (H0: N.odd (Npos (xO p)) = false) by reflexivity.
  rewrite <- H0, <- H, Nxor_bit0, <- xorb_assoc, xorb_nilpotent, false_xorb.
    reflexivity.
Qed.

(** a lexicographic order on bits, starting from the lowest bit *)

Fixpoint Nless_aux (a a':N) (p:positive) : bool :=
  match p with
  | xO p' => Nless_aux (N.div2 a) (N.div2 a') p'
  | _ => andb (negb (N.odd a)) (N.odd a')
  end.

Definition Nless (a a':N) :=
  match N.lxor a a' with
  | N0 => false
  | Npos p => Nless_aux a a' p
  end.

Lemma Nbit0_less :
 forall a a',
   N.odd a = false -> N.odd a' = true -> Nless a a' = true.
Proof.
  intros a a' H H0. destruct (N.discr (N.lxor a a')) as [(p,H2)|H1].
  - unfold Nless.
    rewrite H2. destruct p.
    + simpl. rewrite H, H0. reflexivity.
    + assert (H1: N.odd (N.lxor a a') = false) by (rewrite H2; reflexivity).
      rewrite (Nxor_bit0 a a'), H, H0 in H1. discriminate H1.
    + simpl. rewrite H, H0. reflexivity.
  - assert (H2: N.odd (N.lxor a a') = false) by (rewrite H1; reflexivity).
    rewrite (Nxor_bit0 a a'), H, H0 in H2. discriminate H2.
Qed.

Lemma Nbit0_gt :
 forall a a',
   N.odd a = true -> N.odd a' = false -> Nless a a' = false.
Proof.
  intros a a' H H0. destruct (N.discr (N.lxor a a')) as [(p,H2)|H1].
  - unfold Nless.
    rewrite H2. destruct p.
    + simpl. rewrite H, H0. reflexivity.
    + assert (H1: N.odd (N.lxor a a') = false) by (rewrite H2; reflexivity).
      rewrite (Nxor_bit0 a a'), H, H0 in H1. discriminate H1.
    + simpl. rewrite H, H0. reflexivity.
  - assert (H2: N.odd (N.lxor a a') = false) by (rewrite H1; reflexivity).
    rewrite (Nxor_bit0 a a'), H, H0 in H2. discriminate H2.
Qed.

Lemma Nless_not_refl : forall a, Nless a a = false.
Proof.
  intro a. unfold Nless. rewrite (N.lxor_nilpotent a). reflexivity.
Qed.

Lemma Nless_def_1 :
 forall a a', Nless (N.double a) (N.double a') = Nless a a'.
Proof.
  intros a a'; destruct a as [|p]; destruct a' as [|p0].
  - reflexivity.
  - trivial.
  - unfold Nless. simpl. destruct p; trivial.
  - unfold Nless. simpl. destruct (Pos.lxor p p0).
    + reflexivity.
    + trivial.
Qed.

Lemma Nless_def_2 :
 forall a a',
   Nless (N.succ_double a) (N.succ_double a') = Nless a a'.
Proof.
  intros a a'; destruct a as [|p]; destruct a' as [|p0].
  - reflexivity.
  - trivial.
  - unfold Nless. simpl. destruct p; trivial.
  - unfold Nless. simpl. destruct (Pos.lxor p p0).
    + reflexivity.
    + trivial.
Qed.

Lemma Nless_def_3 :
 forall a a', Nless (N.double a) (N.succ_double a') = true.
Proof.
  intros. apply Nbit0_less.
  - apply Ndouble_bit0.
  - apply Ndouble_plus_one_bit0.
Qed.

Lemma Nless_def_4 :
 forall a a', Nless (N.succ_double a) (N.double a') = false.
Proof.
  intros. apply Nbit0_gt.
  - apply Ndouble_plus_one_bit0.
  - apply Ndouble_bit0.
Qed.

Lemma Nless_z : forall a, Nless a N0 = false.
Proof.
  intros a; induction a as [|p].
  - reflexivity.
  - unfold Nless. rewrite (N.lxor_0_r (Npos p)). induction p; trivial.
Qed.

Lemma N0_less_1 :
 forall a, Nless N0 a = true -> {p : positive | a = Npos p}.
Proof.
  intros a; destruct a as [|p].
  - discriminate.
  - intros. exists p. reflexivity.
Qed.

Lemma N0_less_2 : forall a, Nless N0 a = false -> a = N0.
Proof.
  intros a; induction a as [|p]; intro H.
  - trivial.
  - exfalso. induction p as [|p IHp|]; discriminate || simpl; auto using IHp.
Qed.

Lemma Nless_trans :
 forall a a' a'',
   Nless a a' = true -> Nless a' a'' = true -> Nless a a'' = true.
Proof.
  intros a; induction a as [|a IHa|a IHa] using N.binary_ind; intros a' a'' H H0.
  - case_eq (Nless N0 a'') ; intros Heqn.
    + trivial.
    + rewrite (N0_less_2 a'' Heqn), (Nless_z a') in H0. discriminate H0.
  - induction a' as [|a' _|a' _] using N.binary_ind.
    + rewrite (Nless_z (N.double a)) in H. discriminate H.
    + rewrite (Nless_def_1 a a') in H.
      induction a'' as [|a'' _|a'' _] using N.binary_ind.
      * rewrite (Nless_z (N.double a')) in H0. discriminate H0.
      * rewrite (Nless_def_1 a' a'') in H0. rewrite (Nless_def_1 a a'').
        exact (IHa _ _ H H0).
      * apply Nless_def_3.
    + induction a'' as [|a'' _|a'' _] using N.binary_ind.
      * rewrite (Nless_z (N.succ_double a')) in H0. discriminate H0.
      * rewrite (Nless_def_4 a' a'') in H0. discriminate H0.
      * apply Nless_def_3.
  - induction a' as [|a' _|a' _] using N.binary_ind.
    + rewrite (Nless_z (N.succ_double a)) in H. discriminate H.
    + rewrite (Nless_def_4 a a') in H. discriminate H.
    + induction a'' as [|a'' _|a'' _] using N.binary_ind.
      * rewrite (Nless_z (N.succ_double a')) in H0. discriminate H0.
      * rewrite (Nless_def_4 a' a'') in H0. discriminate H0.
      * rewrite (Nless_def_2 a' a'') in H0. rewrite (Nless_def_2 a a') in H.
        rewrite (Nless_def_2 a a''). exact (IHa _ _ H H0).
Qed.

Lemma Nless_total :
 forall a a', {Nless a a' = true} + {Nless a' a = true} + {a = a'}.
Proof.
  intro a; induction a as [|a IHa|a IHa] using N.binary_rec; intro a'.
  - case_eq (Nless N0 a') ; intros Heqb.
    + left. left. auto.
    + right. rewrite (N0_less_2 a' Heqb). reflexivity.
  - induction a' as [|a' _|a' _] using N.binary_rec.
    + case_eq (Nless N0 (N.double a)) ; intros Heqb.
      * left. right. auto.
      * right. exact (N0_less_2 _  Heqb).
    + rewrite 2!Nless_def_1. destruct (IHa a') as [ | ->].
      * left. assumption.
      * right. reflexivity.
    + left. left. apply Nless_def_3.
  - induction a' as [|a' _|a' _] using N.binary_rec.
    + left. right. destruct a; reflexivity.
    + left. right. apply Nless_def_3.
    + rewrite 2!Nless_def_2. destruct (IHa a') as [ | ->].
      * left. assumption.
      * right. reflexivity.
Qed.

(** Number of digits in a number *)

Notation Nsize := N.size_nat (only parsing).


(** Extra helper, not part of the original Ndigits: [Ndec] states its
    lemmas about even numbers with [N.even a = true] whereas IntMap phrases
    everything with [Nbit0 a = false]. *)

Lemma Neven_true : forall a, N.odd a = false -> N.even a = true.
Proof.
  intros a H. rewrite <- N.negb_odd, H. reflexivity.
Qed.

(** Compatibility lemmas from the deleted Coq.Arith.{Le,Lt,Plus} files,
    restated in terms of their Nat.* successors.  [O_or_S] and the [le_*]
    transitivity lemmas still exist but are no longer available under their
    short names. *)

Local Close Scope N_scope.

Notation O_or_S := Peano_dec.O_or_S (only parsing).

Lemma le_O_n : forall n : nat, 0 <= n.
Proof Nat.le_0_l.

Lemma le_Sn_O : forall n : nat, ~ S n <= 0.
Proof Nat.nle_succ_0.

Lemma le_Sn_le : forall n m : nat, S n <= m -> n <= m.
Proof Nat.lt_le_incl.

Lemma le_Sn_n : forall n : nat, ~ S n <= n.
Proof Nat.nle_succ_diag_l.

Lemma le_n_O_eq : forall n : nat, n <= 0 -> 0 = n.
Proof (fun n H => eq_sym (proj1 (Nat.le_0_r n) H)).

Lemma le_n_Sn : forall n : nat, n <= S n.
Proof Nat.le_succ_diag_r.

Lemma le_plus_l : forall n m : nat, n <= n + m.
Proof Nat.le_add_r.

Lemma le_plus_r : forall n m : nat, m <= n + m.
Proof (fun n m => Nat.le_trans m (m + n) (n + m) (Nat.le_add_r m n)
                    (Nat.eq_le_incl _ _ (Nat.add_comm m n))).

Lemma le_trans : forall n m p : nat, n <= m -> m <= p -> n <= p.
Proof Nat.le_trans.

Lemma le_lt_trans : forall n m p : nat, n <= m -> m < p -> n < p.
Proof Nat.le_lt_trans.

Lemma le_antisym : forall n m : nat, n <= m -> m <= n -> n = m.
Proof Nat.le_antisymm.

Lemma lt_irrefl : forall n : nat, ~ n < n.
Proof Nat.lt_irrefl.

Lemma lt_O_Sn : forall n : nat, 0 < S n.
Proof Nat.lt_0_succ.

Lemma lt_le_weak : forall n m : nat, n < m -> n <= m.
Proof Nat.lt_le_incl.

Lemma lt_n_S : forall n m : nat, n < m -> S n < S m.
Proof (fun n m => proj1 (Nat.succ_lt_mono n m)).

Lemma lt_n_Sn : forall n : nat, n < S n.
Proof Nat.lt_succ_diag_r.

Lemma plus_comm : forall n m : nat, n + m = m + n.
Proof Nat.add_comm.

Lemma plus_assoc_reverse : forall n m p : nat, n + m + p = n + (m + p).
Proof (fun n m p => eq_sym (Nat.add_assoc n m p)).

Lemma plus_Snm_nSm : forall n m : nat, S n + m = n + S m.
Proof Nat.add_succ_comm.

Lemma plus_permute_2_in_4 :
 forall n m p q : nat, n + m + (p + q) = n + p + (m + q).
Proof Nat.add_shuffle1.

Lemma plus_reg_l : forall n m p : nat, p + n = p + m -> n = m.
Proof (fun n m p => proj1 (Nat.add_cancel_l n m p)).

Lemma plus_le_compat :
 forall n m p q : nat, n <= m -> p <= q -> n + p <= m + q.
Proof Nat.add_le_mono.

Lemma plus_le_compat_l : forall n m p : nat, n <= m -> p + n <= p + m.
Proof (fun n m p => proj1 (Nat.add_le_mono_l n m p)).

Lemma plus_le_compat_r : forall n m p : nat, n <= m -> n + p <= m + p.
Proof (fun n m p => proj1 (Nat.add_le_mono_r n m p)).

Lemma plus_le_reg_l : forall n m p : nat, p + n <= p + m -> n <= m.
Proof (fun n m p => proj2 (Nat.add_le_mono_l n m p)).

Lemma plus_is_O : forall n m : nat, n + m = 0 -> n = 0 /\ m = 0.
Proof (fun n m => proj1 (Nat.eq_add_0 n m)).

Lemma plus_is_one :
 forall m n : nat, m + n = 1 -> {m = 0 /\ n = 1} + {m = 1 /\ n = 0}.
Proof.
intros [| m] n H.
- left; split; [ reflexivity | exact H ].
- right. simpl in H. injection H as H.
  apply Nat.eq_add_0 in H as [Hm Hn]. subst; split; reflexivity.
Qed.
