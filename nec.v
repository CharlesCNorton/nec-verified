(******************************************************************************)
(*                                                                            *)
(*             NEC: National Electrical Code Wire Sizing Rules                *)
(*                                                                            *)
(*     Formal verification of the wire sizing and overcurrent protection      *)
(*     rules of NFPA 70, the National Electrical Code, 2017 edition. It       *)
(*     encodes the ampacity table, ambient correction and bundling            *)
(*     adjustment factors, termination temperature limits, continuous-load    *)
(*     sizing, standard overcurrent device ratings and conductor              *)
(*     protection, equipment grounding conductor sizing, raceway, wireway     *)
(*     and box fill limits, and the ground-fault protection thresholds for    *)
(*     personnel and equipment, with a circuit sizing procedure proved        *)
(*     sound and minimal, and extraction to OCaml.                            *)
(*                                                                            *)
(*     The purpose of this Code is the practical safeguarding of persons      *)
(*     and property from hazards arising from the use of electricity.         *)
(*     - NFPA 70, Article 90.1                                                *)
(*                                                                            *)
(*     Author: Charles C. Norton                                              *)
(*     Date: January 5, 2026                                                  *)
(*     License: MIT                                                           *)
(*                                                                            *)
(******************************************************************************)

(******************************************************************************)
(*                                                                            *)
(*                              REFERENCES                                    *)
(*                                                                            *)
(*  [NEC2017]                                                                 *)
(*     National Fire Protection Association. NFPA 70, National Electrical     *)
(*     Code, 2017 Edition. Quincy, MA: NFPA; 2016. Text as incorporated by    *)
(*     reference into law, published by Public.Resource.Org, Internet         *)
(*     Archive item gov.law.nfpa.nec.2017.                                    *)
(*                                                                            *)
(*  [NEC2017-E]                                                               *)
(*     NFPA 70, 2017 Edition, Errata 70-17-1 to 70-17-4 (2016-2017). They     *)
(*     amend 300.4, Table 310.104(A), 840.3(G), 210.12, 424.99(B), 690.15,    *)
(*     Tables 725.154 and 760.154, and 392.80(A)(1)(a).                       *)
(*                                                                            *)
(*  [NEC2017-T]                                                               *)
(*     NFPA 70, 2017 Edition, Tentative Interim Amendments 17-1 to 17-4       *)
(*     (2016-2017). TIA 17-2 adds 625.54, ground-fault circuit-interrupter    *)
(*     protection for electric vehicle charging receptacles.                  *)
(*                                                                            *)
(******************************************************************************)
(*                                                                            *)
(*                          UNITS AND ENCODINGS                               *)
(*                                                                            *)
(*  Quantities are binary natural numbers in fixed units. Current is in       *)
(*  tenths of a milliampere, the unit in which a whole-ampere table value     *)
(*  multiplied by two factors given in hundredths is exact; the ratings of    *)
(*  overcurrent devices and the entries of the ampacity table are in          *)
(*  amperes. Voltage is in volts, time in milliseconds, and temperature in    *)
(*  whole degrees Celsius as an integer. Length is in micrometres, in which   *)
(*  both members of every dual SI and inch-pound dimension used here are      *)
(*  exact. Conductor areas are in ten-thousandths of a square inch and        *)
(*  raceway areas in thousandths, the precision of Chapter 9 Tables 5 and     *)
(*  4; box volumes are in hundredths of a cubic inch or tenths of a cubic     *)
(*  centimetre. A conductor size is one of the thirty sizes of Chapter 9      *)
(*  Table 8, with its area in circular mils. Correction and adjustment        *)
(*  factors are in hundredths.                                                *)
(*                                                                            *)
(******************************************************************************)
(*                                                                            *)
(*                            SCOPE OF THE MODEL                              *)
(*                                                                            *)
(*  1. EDITION. The rules are those of [NEC2017] with [NEC2017-E] and         *)
(*     [NEC2017-T], and every section number is a number of that edition.     *)
(*                                                                            *)
(*  2. CONDUCTORS. Ampacities are those of Table 310.15(B)(16): insulated     *)
(*     conductors rated up to 2000 volts, not more than three                 *)
(*     current-carrying conductors in raceway, cable or earth, at 30 C.       *)
(*     The free-air, high-temperature and medium-voltage tables are not       *)
(*     encoded. Aluminum stands for aluminum and copper-clad aluminum,        *)
(*     which share every column used here.                                    *)
(*                                                                            *)
(*  3. DUAL UNITS. By 90.9(D), compliance with the numbers of either          *)
(*     system is compliance. A requirement stated at a dual dimension         *)
(*     therefore binds only where it binds in both systems, and a             *)
(*     permission is available where it is available in either. Raceway       *)
(*     fill is computed in inch-pound units, as the percentages of Chapter    *)
(*     9 Table 1 applied to the total areas of Table 4, so a fill the model   *)
(*     rejects can still comply in SI units at the margin. Box fill is        *)
(*     computed in both systems.                                              *)
(*                                                                            *)
(*  4. TERMINATIONS. Where the equipment is not listed for a stated           *)
(*     termination temperature, 110.14(C)(1)(a) is applied to circuits        *)
(*     rated 100 amperes or less and to conductors of 14 AWG through 1 AWG,   *)
(*     and 110.14(C)(1)(b), which admits no conductor rated 60 C, to the      *)
(*     rest. The conductor's ampacity is the lesser of its corrected and      *)
(*     adjusted ampacity at its insulation rating and its table ampacity at   *)
(*     the termination rating. The 125 percent sizing of 210.19(A)(1)(a),     *)
(*     215.2(A)(1)(a) and 230.42(A)(1) is checked against the table           *)
(*     ampacity at the termination rating, before correction and              *)
(*     adjustment.                                                            *)
(*                                                                            *)
(*  5. THHW IN DAMP LOCATIONS. Table 310.104(A) rates THHW 90 C in dry        *)
(*     locations and 75 C in wet locations and names no damp rating; the      *)
(*     model assigns 75 C to damp locations.                                  *)
(*                                                                            *)
(*  6. CONDUCTOR COUNT. The count of current-carrying conductors follows      *)
(*     310.15(B)(5) and (B)(6) and the note to Table 310.15(B)(3)(a);         *)
(*     conductors that cannot be simultaneously energized are left out of     *)
(*     the list the count is taken from.                                      *)
(*                                                                            *)
(*  7. SMALL CONDUCTORS. The conditions of 240.4(D)(1) and (D)(2) on 18       *)
(*     and 16 AWG are encoded with those limits. The circuit sizing           *)
(*     procedure starts at the minimum sizes of Table 310.106(A), 14 AWG      *)
(*     copper and 12 AWG aluminum.                                            *)
(*                                                                            *)
(*  8. CIRCUITS. Branch circuits, feeders and services are sized by the       *)
(*     general rules of Articles 210, 215, 230, 240 and 310. Motor,           *)
(*     air-conditioning, tap and the other specific circuits of Table         *)
(*     240.4(G), cable trays, and 310.15(C) engineering supervision are       *)
(*     outside the model. Parallel sets are taken to run in separate          *)
(*     raceways under the same conditions of use.                             *)
(*                                                                            *)
(*  9. GROUND FAULT. A ground-fault circuit interrupter is modeled by the     *)
(*     Class A band of the Article 100 informational note; the trip times     *)
(*     of UL 943 are outside the model. The locations of an outlet under      *)
(*     210.8 and the exceptions that apply to it are given with the outlet.   *)
(*                                                                            *)
(*  10. EXTRACTION. Binary naturals, integers and natural numbers extract     *)
(*      to OCaml int.                                                         *)
(*                                                                            *)
(******************************************************************************)

From Stdlib Require Import List Bool Arith Lia ZArith NArith Sorted.
Import ListNotations.

(** Recursors are not generated for the data types, which are enumerations
    and records taken apart by case analysis. *)
Unset Elimination Schemes.

(******************************************************************************)
(*                                                                            *)
(*                    SECTION 0: LIST HELPERS                                 *)
(*                                                                            *)
(*  Sortedness by a boolean relation, the least element returned by [find]    *)
(*  on a sorted list, and properties checked over an enumeration.             *)
(*                                                                            *)
(******************************************************************************)

Module ListHelpers.

Section Search.
Context {A : Type}.

(** [sorted_by rb l]: every element of [l] is related by [rb] to every later
    element. *)
Fixpoint sorted_by (rb : A -> A -> bool) (l : list A) : bool :=
  match l with
  | [] => true
  | x :: rest => forallb (rb x) rest && sorted_by rb rest
  end.

Lemma sorted_by_spec : forall rb l,
  sorted_by rb l = true -> StronglySorted (fun a b => rb a b = true) l.
Proof.
  intros rb l. induction l as [|x rest IH]; simpl; intros H.
  - constructor.
  - apply andb_true_iff in H as [Hx Hr]. constructor.
    + apply IH, Hr.
    + apply Forall_forall. intros y Hy. rewrite forallb_forall in Hx.
      apply Hx, Hy.
Qed.

(** On a list strictly ordered by [R], [find] returns the [R]-least element
    satisfying the predicate. *)
Lemma find_least : forall (R : A -> A -> Prop) (ok : A -> bool) l,
  StronglySorted R l ->
  forall x, find ok l = Some x ->
  forall y, In y l -> ok y = true -> x = y \/ R x y.
Proof.
  intros R ok l Hs. induction Hs as [|a l' _ IH Hf]; simpl;
    intros x Hx y Hy Hok.
  - discriminate.
  - destruct (ok a) eqn:Ea.
    + injection Hx as Hx. subst x. destruct Hy as [Hy | Hy];
        [left; exact Hy |].
      right. rewrite Forall_forall in Hf. apply Hf, Hy.
    + destruct Hy as [Hy | Hy]; [subst y; congruence |].
      apply (IH x Hx y Hy Hok).
Qed.

(** A boolean property checked on a list that holds every inhabitant holds
    everywhere. *)
Lemma forallb_all : forall (all : list A) (p : A -> bool),
  (forall a, In a all) -> forallb p all = true -> forall a, p a = true.
Proof.
  intros all p Hall H a. rewrite forallb_forall in H. apply H, Hall.
Qed.

End Search.

End ListHelpers.

(******************************************************************************)
(*                                                                            *)
(*                    SECTION 1: UNITS                                        *)
(*                                                                            *)
(*  Current and length units, and the dual dimensions of 90.9: a              *)
(*  requirement binds where it binds in both systems, a permission holds      *)
(*  where it holds in either, so each threshold resolves to the lesser or     *)
(*  the greater of its two members.                                           *)
(*                                                                            *)
(******************************************************************************)

Module Current.
Local Open Scope N_scope.

(** Currents are in tenths of a milliampere. *)
Definition amperes (a : N) : N := a * 10000.
Definition milliamperes (m : N) : N := m * 10.

End Current.

Module Units.
Local Open Scope N_scope.

(** Lengths are in micrometres. *)
Definition millimetres (n : N) : N := n * 1000.
Definition inches (n : N) : N := n * 25400.
Definition eighth_inches (n : N) : N := n * 3175.
Definition feet (n : N) : N := n * 304800.

(** A dimension given in SI units with inch-pound units in parentheses,
    90.9(B). *)
Record dim : Set := Dim { si : N; ip : N }.

(** 90.9(D): compliance with the numbers of either system is compliance. A
    requirement applying within, below or from a dimension binds where it
    binds in both systems; a permission up to a dimension, or a minimum
    dimension, is met where it is met in either. *)
Definition binds_within (d : dim) (x : N) : bool :=
  (x <=? si d) && (x <=? ip d).
Definition binds_below (d : dim) (x : N) : bool :=
  (x <? si d) && (x <? ip d).
Definition binds_from (d : dim) (x : N) : bool :=
  (si d <=? x) && (ip d <=? x).
Definition permitted_up_to (d : dim) (x : N) : bool :=
  (x <=? si d) || (x <=? ip d).
Definition meets_minimum (d : dim) (x : N) : bool :=
  (si d <=? x) || (ip d <=? x).

Lemma binds_within_min : forall d x,
  binds_within d x = (x <=? N.min (si d) (ip d)).
Proof.
  intros [a b] x. unfold binds_within. simpl.
  destruct (N.min_spec a b) as [[H ->] | [H ->]];
    destruct (N.leb_spec x a), (N.leb_spec x b); simpl; try reflexivity;
    lia.
Qed.

Lemma binds_below_min : forall d x,
  binds_below d x = (x <? N.min (si d) (ip d)).
Proof.
  intros [a b] x. unfold binds_below. simpl.
  destruct (N.min_spec a b) as [[H ->] | [H ->]];
    destruct (N.ltb_spec x a), (N.ltb_spec x b); simpl; try reflexivity;
    lia.
Qed.

Lemma binds_from_max : forall d x,
  binds_from d x = (N.max (si d) (ip d) <=? x).
Proof.
  intros [a b] x. unfold binds_from. simpl.
  destruct (N.max_spec a b) as [[H ->] | [H ->]];
    destruct (N.leb_spec a x), (N.leb_spec b x); simpl; try reflexivity;
    lia.
Qed.

Lemma permitted_up_to_max : forall d x,
  permitted_up_to d x = (x <=? N.max (si d) (ip d)).
Proof.
  intros [a b] x. unfold permitted_up_to. simpl.
  destruct (N.max_spec a b) as [[H ->] | [H ->]];
    destruct (N.leb_spec x a), (N.leb_spec x b); simpl; try reflexivity;
    lia.
Qed.

Lemma meets_minimum_min : forall d x,
  meets_minimum d x = (N.min (si d) (ip d) <=? x).
Proof.
  intros [a b] x. unfold meets_minimum. simpl.
  destruct (N.min_spec a b) as [[H ->] | [H ->]];
    destruct (N.leb_spec a x), (N.leb_spec b x); simpl; try reflexivity;
    lia.
Qed.

(** A requirement binding below a minimum dimension binds exactly where the
    minimum is not met. *)
Lemma binds_below_meets_minimum : forall d x,
  binds_below d x = negb (meets_minimum d x).
Proof.
  intros [a b] x. unfold binds_below, meets_minimum. simpl.
  destruct (N.ltb_spec x a), (N.ltb_spec x b),
    (N.leb_spec a x), (N.leb_spec b x); simpl; try reflexivity; lia.
Qed.

(** 210.8(A)(7), (A)(9) and (B)(5): 1.8 m (6 ft). *)
Definition sink_reach : dim := Dim (millimetres 1800) (feet 6).

(** 310.15(B)(3)(a), (B)(3)(a)(2) and Chapter 9 Note 4: 600 mm (24 in.). *)
Definition nipple_length : dim := Dim (millimetres 600) (inches 24).

(** 310.15(B)(3)(a)(3): 3.05 m (10 ft). *)
Definition trench_sleeve : dim := Dim (millimetres 3050) (feet 10).

(** 310.15(B)(3)(c): 23 mm (7/8 in.). *)
Definition rooftop_clearance : dim := Dim (millimetres 23) (eighth_inches 7).

(** 310.15(A)(2) Exception: 3.0 m (10 ft). *)
Definition transition_length : dim := Dim (millimetres 3000) (feet 10).

(** 300.14: 150 mm (6 in.) of free conductor. *)
Definition free_conductor : dim := Dim (millimetres 150) (inches 6).

(** 314.16(B)(1): twice the length of 300.14. *)
Definition loop_length : dim :=
  Dim (2 * si free_conductor) (2 * ip free_conductor).

(** The threshold each dimension resolves to. *)
Theorem resolved_thresholds :
  N.min (si sink_reach) (ip sink_reach) = millimetres 1800 /\
  N.max (si nipple_length) (ip nipple_length) = inches 24 /\
  N.max (si trench_sleeve) (ip trench_sleeve) = millimetres 3050 /\
  N.max (si transition_length) (ip transition_length) = feet 10 /\
  N.min (si rooftop_clearance) (ip rooftop_clearance) = eighth_inches 7 /\
  N.max (si loop_length) (ip loop_length) = inches 12.
Proof. repeat split; reflexivity. Qed.

(** The ten feet of 310.15(A)(2) and of 310.15(B)(3)(a)(3) carry the SI
    members 3.0 m and 3.05 m, so the permissions they give differ by 2 mm. *)
Theorem ten_feet_twice :
  N.max (si trench_sleeve) (ip trench_sleeve)
  - N.max (si transition_length) (ip transition_length) = millimetres 2.
Proof. reflexivity. Qed.

End Units.

(******************************************************************************)
(*                                                                            *)
(*                    SECTION 2: CONDUCTOR SIZES                              *)
(*                                                                            *)
(*  The thirty sizes of Chapter 9 Table 8, 18 AWG to 2000 kcmil, ordered by   *)
(*  rank, with their areas in circular mils.                                  *)
(*                                                                            *)
(******************************************************************************)

Module Size.
Local Open Scope N_scope.

Inductive t : Set :=
  | AWG18 | AWG16 | AWG14 | AWG12 | AWG10 | AWG8 | AWG6 | AWG4 | AWG3
  | AWG2 | AWG1 | AWG1_0 | AWG2_0 | AWG3_0 | AWG4_0
  | KC250 | KC300 | KC350 | KC400 | KC500 | KC600 | KC700 | KC750 | KC800
  | KC900 | KC1000 | KC1250 | KC1500 | KC1750 | KC2000.

Definition all : list t :=
  [AWG18; AWG16; AWG14; AWG12; AWG10; AWG8; AWG6; AWG4; AWG3; AWG2; AWG1;
   AWG1_0; AWG2_0; AWG3_0; AWG4_0;
   KC250; KC300; KC350; KC400; KC500; KC600; KC700; KC750; KC800; KC900;
   KC1000; KC1250; KC1500; KC1750; KC2000].

(** Position in [all], from 0 for 18 AWG to 29 for 2000 kcmil. *)
Definition rank (s : t) : nat :=
  match s with
  | AWG18 => 0 | AWG16 => 1 | AWG14 => 2 | AWG12 => 3 | AWG10 => 4
  | AWG8 => 5 | AWG6 => 6 | AWG4 => 7 | AWG3 => 8 | AWG2 => 9
  | AWG1 => 10 | AWG1_0 => 11 | AWG2_0 => 12 | AWG3_0 => 13
  | AWG4_0 => 14 | KC250 => 15 | KC300 => 16 | KC350 => 17
  | KC400 => 18 | KC500 => 19 | KC600 => 20 | KC700 => 21
  | KC750 => 22 | KC800 => 23 | KC900 => 24 | KC1000 => 25
  | KC1250 => 26 | KC1500 => 27 | KC1750 => 28 | KC2000 => 29
  end.

Lemma nth_rank : forall s, nth_error all (rank s) = Some s.
Proof. destruct s; reflexivity. Qed.

Lemma all_complete : forall s, In s all.
Proof. intros s. apply (nth_error_In all (rank s)), nth_rank. Qed.

Lemma rank_inj : forall a b, rank a = rank b -> a = b.
Proof.
  intros a b H. pose proof (nth_rank a) as Ha.
  rewrite H, nth_rank in Ha. congruence.
Qed.

Definition eqb (a b : t) : bool := Nat.eqb (rank a) (rank b).

Lemma eqb_eq : forall a b, eqb a b = true <-> a = b.
Proof.
  intros a b. unfold eqb. rewrite Nat.eqb_eq.
  split; [apply rank_inj | intros ->; reflexivity].
Qed.

Definition ltb (a b : t) : bool := Nat.ltb (rank a) (rank b).

Lemma all_sorted : StronglySorted (fun a b => ltb a b = true) all.
Proof. apply ListHelpers.sorted_by_spec. vm_compute. reflexivity. Qed.

(** [find] on [all] returns the smallest size satisfying the predicate. *)
Lemma find_smallest : forall ok s, find ok all = Some s ->
  forall s', ok s' = true -> (rank s <= rank s')%nat.
Proof.
  intros ok s Hs s' Hok.
  destruct (ListHelpers.find_least _ ok all all_sorted s Hs s'
              (all_complete s') Hok) as [-> | H]; [lia |].
  unfold ltb in H. apply Nat.ltb_lt in H. lia.
Qed.

(** A property of pairs of sizes checked over all 900 pairs. *)
Definition pairwise (p : t -> t -> bool) : bool :=
  forallb (fun a => forallb (p a) all) all.

Lemma pairwise_spec : forall p, pairwise p = true -> forall a b, p a b = true.
Proof.
  intros p H a b. unfold pairwise in H. rewrite forallb_forall in H.
  specialize (H a (all_complete a)). rewrite forallb_forall in H.
  apply H, all_complete.
Qed.

(** Area in circular mils, Chapter 9 Table 8. *)
Definition cmil (s : t) : N :=
  match s with
  | AWG18 => 1620 | AWG16 => 2580 | AWG14 => 4110 | AWG12 => 6530
  | AWG10 => 10380 | AWG8 => 16510 | AWG6 => 26240 | AWG4 => 41740
  | AWG3 => 52620 | AWG2 => 66360 | AWG1 => 83690 | AWG1_0 => 105600
  | AWG2_0 => 133100 | AWG3_0 => 167800 | AWG4_0 => 211600
  | KC250 => 250000 | KC300 => 300000 | KC350 => 350000
  | KC400 => 400000 | KC500 => 500000 | KC600 => 600000
  | KC700 => 700000 | KC750 => 750000 | KC800 => 800000
  | KC900 => 900000 | KC1000 => 1000000 | KC1250 => 1250000
  | KC1500 => 1500000 | KC1750 => 1750000 | KC2000 => 2000000
  end.

Theorem cmil_increasing : forall a b,
  (rank a < rank b)%nat -> cmil a < cmil b.
Proof.
  intros a b Hab.
  assert (H : pairwise (fun a b => negb (Nat.ltb (rank a) (rank b))
                                   || (cmil a <? cmil b)) = true)
    by (vm_compute; reflexivity).
  pose proof (pairwise_spec _ H a b) as Hp. cbn beta in Hp.
  apply Nat.ltb_lt in Hab. rewrite Hab in Hp. simpl in Hp.
  apply N.ltb_lt, Hp.
Qed.

Corollary cmil_le_iff : forall a b, cmil a <= cmil b <-> (rank a <= rank b)%nat.
Proof.
  intros a b. split; intros H.
  - destruct (Nat.le_gt_cases (rank a) (rank b)) as [Hl | Hl]; [exact Hl |].
    pose proof (cmil_increasing b a Hl). lia.
  - destruct (Nat.eq_dec (rank a) (rank b)) as [He | Hn].
    + apply rank_inj in He. subst. lia.
    + pose proof (cmil_increasing a b ltac:(lia)). lia.
Qed.

(** The smallest size whose area is at least the given number of circular
    mils. *)
Definition at_least_cmil (c : N) : option t := find (fun s => c <=? cmil s) all.

Lemma at_least_cmil_spec : forall c s, at_least_cmil c = Some s ->
  c <= cmil s /\ forall s', c <= cmil s' -> (rank s <= rank s')%nat.
Proof.
  intros c s H. unfold at_least_cmil in H. split.
  - apply find_some in H as [_ H]. apply N.leb_le, H.
  - intros s' Hs'. apply (find_smallest _ s H s'). apply N.leb_le, Hs'.
Qed.

End Size.

(******************************************************************************)
(*                                                                            *)
(*                    SECTION 3: MATERIALS AND INSULATION                     *)
(*                                                                            *)
(*  Conductor materials, the three temperature columns of Table               *)
(*  310.15(B)(16), locations, and the insulation types of Table 310.104(A)    *)
(*  with their ratings by location and the column headings that name them.    *)
(*                                                                            *)
(******************************************************************************)

Module Material.

(** [Aluminum] stands for aluminum and copper-clad aluminum. *)
Inductive t : Set := Copper | Aluminum.

Definition all : list t := [Copper; Aluminum].

Lemma all_complete : forall m, In m all.
Proof. destruct m; simpl; auto. Qed.

End Material.

Module Temp.

Inductive t : Set := C60 | C75 | C90.

Definition all : list t := [C60; C75; C90].

Lemma all_complete : forall c, In c all.
Proof. destruct c; simpl; auto. Qed.

Definition rank (c : t) : nat :=
  match c with C60 => 0 | C75 => 1 | C90 => 2 end.

Definition celsius (c : t) : Z :=
  match c with C60 => 60 | C75 => 75 | C90 => 90 end%Z.

(** The lower of two ratings. *)
Definition min (a b : t) : t := if Nat.leb (rank a) (rank b) then a else b.

Lemma min_rank : forall a b, rank (min a b) = Nat.min (rank a) (rank b).
Proof. destruct a, b; reflexivity. Qed.

End Temp.

Module Location.

Inductive t : Set := Dry | Damp | Wet.

Definition all : list t := [Dry; Damp; Wet].

Lemma all_complete : forall l, In l all.
Proof. destruct l; simpl; auto. Qed.

End Location.

Module Insulation.
Import Temp Location.

(** The insulation types of Table 310.104(A) for building wire that are
    named in the headings of Table 310.15(B)(16). *)
Inductive t : Set :=
  | TW | UF | THW | THWN | RHW | USE | XHHW | THHW | THHN | RHH | XHH
  | THW_2 | THWN_2 | RHW_2 | USE_2 | XHHW_2.

Scheme t_ind := Induction for t Sort Prop.
Scheme Equality for t.

Definition all : list t :=
  [TW; UF; THW; THWN; RHW; USE; XHHW; THHW; THHN; RHH; XHH;
   THW_2; THWN_2; RHW_2; USE_2; XHHW_2].

Lemma all_complete : forall i, In i all.
Proof. destruct i; simpl; tauto. Qed.

(** Maximum operating temperature by location, Table 310.104(A); [None]
    where the type is not rated for the location. Damp locations take the
    wet rating for THHW (scope item 5). *)
Definition rating (i : t) (l : Location.t) : option Temp.t :=
  match i, l with
  | TW, _ | UF, _ => Some C60
  | THW, _ | THWN, _ | RHW, _ | USE, _ => Some C75
  | XHHW, Wet => Some C75
  | XHHW, _ => Some C90
  | THHW, Dry => Some C90
  | THHW, _ => Some C75
  | THHN, Wet | RHH, Wet | XHH, Wet => None
  | THHN, _ | RHH, _ | XHH, _ => Some C90
  | THW_2, _ | THWN_2, _ | RHW_2, _ | USE_2, _ | XHHW_2, _ => Some C90
  end.

(** The types named in the copper and aluminum headings of Table
    310.15(B)(16), restricted to the types above. *)
Definition copper_heading (c : Temp.t) : list t :=
  match c with
  | C60 => [TW; UF]
  | C75 => [RHW; THHW; THW; THWN; XHHW; USE]
  | C90 => [RHH; RHW_2; THHN; THHW; THW_2; THWN_2; USE_2; XHH; XHHW; XHHW_2]
  end.

Definition aluminum_heading (c : Temp.t) : list t :=
  match c with
  | C60 => [TW; UF]
  | C75 => [RHW; THHW; THW; THWN; XHHW; USE]
  | C90 => [THHN; THHW; THW_2; THWN_2; RHH; RHW_2; USE_2; XHH; XHHW; XHHW_2]
  end.

Definition mem (i : t) (l : list t) : bool := existsb (t_beq i) l.

(** Every rating of Table 310.104(A) falls in a column of Table
    310.15(B)(16) whose copper and aluminum headings both name the type. *)
Theorem ratings_match_headings : forall i l c,
  rating i l = Some c ->
  mem i (copper_heading c) = true /\ mem i (aluminum_heading c) = true.
Proof. intros i l c H. destruct i, l; simpl in H; inversion H; subst; auto. Qed.

(** A type's rating does not rise from dry to damp to wet locations. *)
Theorem rating_drier_not_lower : forall i c d,
  rating i Damp = Some d -> rating i Dry = Some c ->
  (Temp.rank d <= Temp.rank c)%nat /\
  forall w, rating i Wet = Some w -> (Temp.rank w <= Temp.rank d)%nat.
Proof.
  intros i c d Hd Hc. destruct i; simpl in Hd, Hc;
    inversion Hd; inversion Hc; subst; split; simpl; try lia;
    intros w Hw; simpl in Hw; inversion Hw; subst; simpl; lia.
Qed.

(** The types rated for wet locations. *)
Theorem wet_rated : forall i,
  rating i Wet <> None <-> ~ In i [THHN; RHH; XHH].
Proof.
  intros i. split.
  - intros H Hin. simpl in Hin.
    destruct Hin as [<- | [<- | [<- | []]]]; apply H; reflexivity.
  - intros H. destruct i; simpl; try discriminate;
      exfalso; apply H; simpl; auto.
Qed.

End Insulation.

(******************************************************************************)
(*                                                                            *)
(*                    SECTION 4: ALLOWABLE AMPACITIES                         *)
(*                                                                            *)
(*  Table 310.15(B)(16): ampacities in amperes of insulated conductors        *)
(*  rated up to 2000 volts, not more than three current-carrying conductors   *)
(*  in raceway, cable or earth, at an ambient of 30 C. The table is           *)
(*  increasing down each column and across each row, copper above aluminum.   *)
(*                                                                            *)
(******************************************************************************)

Module Ampacity.
Local Open Scope N_scope.
Import Size Material Temp.

Definition row (c60 c75 c90 a60 a75 a90 : N) :
  (option N * option N * option N) * (option N * option N * option N) :=
  ((Some c60, Some c75, Some c90), (Some a60, Some a75, Some a90)).

(** The cells of a row: copper at 60, 75 and 90 C, then aluminum. *)
Definition cells (s : Size.t) :
  (option N * option N * option N) * (option N * option N * option N) :=
  match s with
  | AWG18 => ((None, None, Some 14), (None, None, None))
  | AWG16 => ((None, None, Some 18), (None, None, None))
  | AWG14 => ((Some 15, Some 20, Some 25), (None, None, None))
  | AWG12 => row 20 25 30 15 20 25
  | AWG10 => row 30 35 40 25 30 35
  | AWG8 => row 40 50 55 35 40 45
  | AWG6 => row 55 65 75 40 50 55
  | AWG4 => row 70 85 95 55 65 75
  | AWG3 => row 85 100 115 65 75 85
  | AWG2 => row 95 115 130 75 90 100
  | AWG1 => row 110 130 145 85 100 115
  | AWG1_0 => row 125 150 170 100 120 135
  | AWG2_0 => row 145 175 195 115 135 150
  | AWG3_0 => row 165 200 225 130 155 175
  | AWG4_0 => row 195 230 260 150 180 205
  | KC250 => row 215 255 290 170 205 230
  | KC300 => row 240 285 320 195 230 260
  | KC350 => row 260 310 350 210 250 280
  | KC400 => row 280 335 380 225 270 305
  | KC500 => row 320 380 430 260 310 350
  | KC600 => row 350 420 475 285 340 385
  | KC700 => row 385 460 520 315 375 425
  | KC750 => row 400 475 535 320 385 435
  | KC800 => row 410 490 555 330 395 445
  | KC900 => row 435 520 585 355 425 480
  | KC1000 => row 455 545 615 375 445 500
  | KC1250 => row 495 590 665 405 485 545
  | KC1500 => row 525 625 705 435 520 585
  | KC1750 => row 545 650 735 455 545 615
  | KC2000 => row 555 665 750 470 560 630
  end.

(** Allowable ampacity in amperes; [None] where the cell is blank. *)
Definition table (m : Material.t) (c : Temp.t) (s : Size.t) : option N :=
  let '((c60, c75, c90), (a60, a75, a90)) := cells s in
  match m, c with
  | Copper, C60 => c60 | Copper, C75 => c75 | Copper, C90 => c90
  | Aluminum, C60 => a60 | Aluminum, C75 => a75 | Aluminum, C90 => a90
  end.

(** A property checked over every material, column and size. *)
Definition check (p : Material.t -> Temp.t -> Size.t -> bool) : bool :=
  forallb (fun m => forallb (fun c => forallb (p m c) Size.all) Temp.all)
    Material.all.

Lemma check_spec : forall p, check p = true -> forall m c s, p m c s = true.
Proof.
  intros p H m c s. unfold check in H.
  rewrite forallb_forall in H. specialize (H m (Material.all_complete m)).
  rewrite forallb_forall in H. specialize (H c (Temp.all_complete c)).
  rewrite forallb_forall in H. apply H, Size.all_complete.
Qed.

(** The first size with an entry in each column. *)
Definition first_size (m : Material.t) (c : Temp.t) : Size.t :=
  match m, c with
  | Copper, C90 => AWG18
  | Copper, _ => AWG14
  | Aluminum, _ => AWG12
  end.

Theorem defined_iff : forall m c s,
  table m c s <> None <-> (Size.rank (first_size m c) <= Size.rank s)%nat.
Proof.
  intros m c s.
  assert (H : check (fun m c s =>
     Bool.eqb (match table m c s with Some _ => true | None => false end)
              (Nat.leb (Size.rank (first_size m c)) (Size.rank s))) = true)
    by (vm_compute; reflexivity).
  pose proof (check_spec _ H m c s) as Hp. cbn beta in Hp.
  apply Bool.eqb_prop in Hp. rewrite <- Nat.leb_le, <- Hp.
  destruct (table m c s); split; congruence.
Qed.

Theorem increasing_in_size : forall m c a b x y,
  (Size.rank a < Size.rank b)%nat ->
  table m c a = Some x -> table m c b = Some y -> x < y.
Proof.
  intros m c a b x y Hab Ha Hb.
  assert (H : check (fun m c a => forallb (fun b =>
     negb (Nat.ltb (Size.rank a) (Size.rank b)) ||
     match table m c a, table m c b with
     | Some x, Some y => x <? y
     | _, _ => true
     end) Size.all) = true) by (vm_compute; reflexivity).
  pose proof (check_spec _ H m c a) as Hp. cbn beta in Hp.
  rewrite forallb_forall in Hp. specialize (Hp b (Size.all_complete b)).
  apply Nat.ltb_lt in Hab. rewrite Hab, Ha, Hb in Hp. simpl in Hp.
  apply N.ltb_lt, Hp.
Qed.

Theorem increasing_in_temperature : forall m s c d x y,
  (Temp.rank c < Temp.rank d)%nat ->
  table m c s = Some x -> table m d s = Some y -> x < y.
Proof.
  intros m s c d x y Hcd Hc Hd.
  assert (H : check (fun m c s => forallb (fun d =>
     negb (Nat.ltb (Temp.rank c) (Temp.rank d)) ||
     match table m c s, table m d s with
     | Some x, Some y => x <? y
     | _, _ => true
     end) Temp.all) = true) by (vm_compute; reflexivity).
  pose proof (check_spec _ H m c s) as Hp. cbn beta in Hp.
  rewrite forallb_forall in Hp. specialize (Hp d (Temp.all_complete d)).
  apply Nat.ltb_lt in Hcd. rewrite Hcd, Hc, Hd in Hp. simpl in Hp.
  apply N.ltb_lt, Hp.
Qed.

Theorem copper_above_aluminum : forall c s x y,
  table Copper c s = Some x -> table Aluminum c s = Some y -> y < x.
Proof.
  intros c s x y Hx Hy.
  assert (H : check (fun _ c s =>
     match table Copper c s, table Aluminum c s with
     | Some x, Some y => y <? x
     | _, _ => true
     end) = true) by (vm_compute; reflexivity).
  pose proof (check_spec _ H Copper c s) as Hp. cbn beta in Hp.
  rewrite Hx, Hy in Hp. apply N.ltb_lt, Hp.
Qed.

(** Where a column has an entry, every column to its right in the same
    material has one too. *)
Lemma defined_rightward : forall m c d s,
  (Temp.rank c <= Temp.rank d)%nat ->
  table m c s <> None -> table m d s <> None.
Proof.
  intros m c d s Hcd H. apply defined_iff in H. apply defined_iff.
  destruct m, c, d; simpl in *; lia.
Qed.

End Ampacity.

(******************************************************************************)
(*                                                                            *)
(*                    SECTION 5: AMBIENT TEMPERATURE CORRECTION               *)
(*                                                                            *)
(*  Table 310.15(B)(2)(a), based on 30 C. Every entry is Equation             *)
(*  310.15(B)(2) at the upper end of its band, rounded to hundredths; the     *)
(*  blank cells are the bands that reach the conductor's rating; the factor   *)
(*  does not rise with the ambient. The rooftop adder of 310.15(B)(3)(c).     *)
(*                                                                            *)
(******************************************************************************)

Module Correction.
Local Open Scope N_scope.
Import Temp.

(** Each row: the upper end of its ambient band in degrees Celsius, the
    first band being 10 C or less, and the factors in hundredths for
    conductors rated 60, 75 and 90 C. *)
Definition rows : list (Z * option N * option N * option N) :=
  [ (10%Z, Some 129, Some 120, Some 115);
    (15%Z, Some 122, Some 115, Some 112);
    (20%Z, Some 115, Some 111, Some 108);
    (25%Z, Some 108, Some 105, Some 104);
    (30%Z, Some 100, Some 100, Some 100);
    (35%Z, Some 91, Some 94, Some 96);
    (40%Z, Some 82, Some 88, Some 91);
    (45%Z, Some 71, Some 82, Some 87);
    (50%Z, Some 58, Some 75, Some 82);
    (55%Z, Some 41, Some 67, Some 76);
    (60%Z, None, Some 58, Some 71);
    (65%Z, None, Some 47, Some 65);
    (70%Z, None, Some 33, Some 58);
    (75%Z, None, None, Some 50);
    (80%Z, None, None, Some 41);
    (85%Z, None, None, Some 29) ].

Definition select (c : Temp.t) (f60 f75 f90 : option N) : option N :=
  match c with C60 => f60 | C75 => f75 | C90 => f90 end.

Fixpoint lookup (rs : list (Z * option N * option N * option N))
    (c : Temp.t) (ta : Z) : option N :=
  match rs with
  | [] => None
  | (hi, f60, f75, f90) :: rest =>
      if Z.leb ta hi then select c f60 f75 f90 else lookup rest c ta
  end.

(** The factor in hundredths for a conductor rated [c] at ambient [ta];
    [None] where the table gives none. *)
Definition factor (c : Temp.t) (ta : Z) : option N := lookup rows c ta.

(** Equation 310.15(B)(2) with the table ambient of 30 C gives the factor
    as the square root of (Tc - Ta) / (Tc - 30). The hundredths [f] are
    that root rounded when
    (2f - 1)^2 (Tc - 30) <= 40000 (Tc - Ta) < (2f + 1)^2 (Tc - 30). *)
Definition rounds (c : Temp.t) (ta : Z) (f : N) : bool :=
  let tc := Temp.celsius c in
  let g := Z.of_N f in
  Z.leb ((2 * g - 1) ^ 2 * (tc - 30)) (40000 * (tc - ta)) &&
  Z.ltb (40000 * (tc - ta)) ((2 * g + 1) ^ 2 * (tc - 30)).

Theorem entries_round_equation : forall hi f60 f75 f90 c f,
  In (hi, f60, f75, f90) rows ->
  select c f60 f75 f90 = Some f -> rounds c hi f = true.
Proof.
  intros hi f60 f75 f90 c f Hin Hs.
  assert (H : forallb (fun '(hi, f60, f75, f90) => forallb (fun c =>
      match select c f60 f75 f90 with
      | Some f => rounds c hi f
      | None => true
      end) Temp.all) rows = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H _ Hin). cbv beta iota in H.
  rewrite forallb_forall in H. specialize (H c (Temp.all_complete c)).
  rewrite Hs in H. exact H.
Qed.

(** A cell is blank exactly where its band reaches the conductor's
    rating. *)
Theorem blank_iff_band_reaches_rating : forall hi f60 f75 f90 c,
  In (hi, f60, f75, f90) rows ->
  (select c f60 f75 f90 = None <-> (Temp.celsius c <= hi)%Z).
Proof.
  intros hi f60 f75 f90 c Hin.
  assert (H : forallb (fun '(hi, f60, f75, f90) => forallb (fun c =>
      Bool.eqb (match select c f60 f75 f90 with
                | Some _ => false
                | None => true
                end)
               (Z.leb (Temp.celsius c) hi)) Temp.all) rows = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H _ Hin). cbv beta iota in H.
  rewrite forallb_forall in H. specialize (H c (Temp.all_complete c)).
  apply Bool.eqb_prop in H. rewrite <- Z.leb_le, <- H.
  destruct (select c f60 f75 f90); split; congruence.
Qed.

Lemma factor_low : forall c ta, (ta <= 10)%Z -> factor c ta = factor c 10.
Proof.
  intros c ta H. unfold factor. simpl.
  destruct (Z.leb_spec ta 10); [reflexivity | lia].
Qed.

Lemma factor_high : forall c ta, (85 < ta)%Z -> factor c ta = None.
Proof.
  intros c ta H. unfold factor. simpl.
  repeat match goal with
         | |- context [Z.leb ta ?b] => destruct (Z.leb_spec ta b); [lia |]
         end.
  reflexivity.
Qed.

(** The integer temperatures 10 to 85 C. *)
Definition span : list Z := map Z.of_nat (seq 10 76).

Lemma in_span : forall t, (10 <= t <= 85)%Z -> In t span.
Proof.
  intros t Ht. unfold span. apply in_map_iff. exists (Z.to_nat t).
  split; [apply Z2Nat.id; lia | apply in_seq; lia].
Qed.

Lemma factor_clamp : forall c ta, factor c ta = factor c (Z.max ta 10).
Proof.
  intros c ta. destruct (Z.le_gt_cases ta 10).
  - rewrite Z.max_r by lia. apply factor_low, H.
  - rewrite Z.max_l by lia. reflexivity.
Qed.

Theorem factor_nonincreasing : forall c t1 t2 f1 f2,
  (t1 <= t2)%Z -> factor c t1 = Some f1 -> factor c t2 = Some f2 -> f2 <= f1.
Proof.
  intros c t1 t2 f1 f2 H12 H1 H2.
  destruct (Z.le_gt_cases t2 85) as [Hhi | Hhi];
    [| rewrite factor_high in H2 by lia; discriminate].
  assert (Hs1 : (10 <= Z.max t1 10 <= 85)%Z) by lia.
  assert (Hs2 : (10 <= Z.max t2 10 <= 85)%Z) by lia.
  assert (Hle : Z.leb (Z.max t1 10) (Z.max t2 10) = true)
    by (apply Z.leb_le; lia).
  rewrite factor_clamp in H1, H2.
  assert (Hc : forallb (fun c => forallb (fun a => forallb (fun b =>
      negb (Z.leb a b) ||
      match factor c a, factor c b with
      | Some x, Some y => y <=? x
      | _, _ => true
      end) span) span) Temp.all = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hc. specialize (Hc c (Temp.all_complete c)).
  rewrite forallb_forall in Hc.
  specialize (Hc (Z.max t1 10) (in_span _ Hs1)).
  rewrite forallb_forall in Hc.
  specialize (Hc (Z.max t2 10) (in_span _ Hs2)).
  rewrite H1, H2, Hle in Hc. simpl in Hc. apply N.leb_le, Hc.
Qed.

Corollary factor_at_most_one : forall c ta f,
  (26 <= ta)%Z -> factor c ta = Some f -> f <= 100.
Proof.
  intros c ta f H Hf.
  assert (H26 : factor c 26 = Some 100) by (destruct c; reflexivity).
  apply (factor_nonincreasing c 26 ta 100 f H H26 Hf).
Qed.

Corollary factor_at_least_one : forall c ta f,
  (ta <= 30)%Z -> factor c ta = Some f -> 100 <= f.
Proof.
  intros c ta f H Hf.
  assert (H30 : factor c 30 = Some 100) by (destruct c; reflexivity).
  apply (factor_nonincreasing c ta 30 f 100 H Hf H30).
Qed.

(** 310.15(B)(3)(c): a raceway or cable in direct sunlight on or above a
    rooftop, less than 23 mm (7/8 in.) above the roof, takes 33 C added to
    the outdoor temperature; Type XHHW-2 is excepted. [gap] is the
    distance from the roof to the bottom of the raceway or cable, [None]
    away from rooftops. *)
Definition rooftop_adder (i : Insulation.t) (gap : option N) : Z :=
  match gap with
  | Some d =>
      if Units.binds_below Units.rooftop_clearance d
         && negb (Insulation.t_beq i Insulation.XHHW_2)
      then 33 else 0
  | None => 0
  end.

(** The same paragraph requires that minimum distance. *)
Definition rooftop_clearance_met (d : N) : bool :=
  Units.meets_minimum Units.rooftop_clearance d.

Theorem rooftop_adder_threshold : forall i d,
  i <> Insulation.XHHW_2 ->
  (rooftop_adder i (Some d) = 33%Z <-> d < Units.eighth_inches 7).
Proof.
  intros i d Hi. unfold rooftop_adder.
  rewrite Units.binds_below_min. simpl.
  replace (Insulation.t_beq i Insulation.XHHW_2) with false.
  2: { symmetry. destruct (Insulation.t_beq i Insulation.XHHW_2) eqn:E;
       [apply Insulation.internal_t_dec_bl in E; congruence | reflexivity]. }
  destruct (N.ltb_spec d (N.min 23000 22225)); simpl;
    split; intros; try lia; try discriminate; reflexivity.
Qed.

(** The adder applies only to an installation that does not meet the
    minimum distance the same paragraph requires. *)
Theorem rooftop_adder_only_below_clearance : forall i d,
  rooftop_adder i (Some d) = 33%Z -> rooftop_clearance_met d = false.
Proof.
  intros i d H. unfold rooftop_adder in H. unfold rooftop_clearance_met.
  rewrite Units.binds_below_meets_minimum in H.
  destruct (Units.meets_minimum Units.rooftop_clearance d);
    [simpl in H; discriminate | reflexivity].
Qed.

End Correction.

(******************************************************************************)
(*                                                                            *)
(*                    SECTION 6: ADJUSTMENT FOR MORE THAN THREE               *)
(*                               CURRENT-CARRYING CONDUCTORS                  *)
(*                                                                            *)
(*  Table 310.15(B)(3)(a) with the counting rules of 310.15(B)(5) and (B)(6)  *)
(*  and the note to the table, the exemptions of 310.15(B)(3)(a)(2) to (4),   *)
(*  Chapter 9 Note 4 for nipples, and 376.22(B) and 366.22(A) for wireways    *)
(*  and auxiliary gutters.                                                    *)
(*                                                                            *)
(******************************************************************************)

Module Adjustment.
Local Open Scope N_scope.

(** Table 310.15(B)(3)(a), in percent. *)
Definition percent (n : nat) : N :=
  if Nat.leb n 3 then 100
  else if Nat.leb n 6 then 80
  else if Nat.leb n 9 then 70
  else if Nat.leb n 20 then 50
  else if Nat.leb n 30 then 45
  else if Nat.leb n 40 then 40
  else 35.

Lemma percent_large : forall n, (41 <= n)%nat -> percent n = 35.
Proof.
  intros n H. unfold percent.
  destruct (Nat.leb_spec n 3); [lia |].
  destruct (Nat.leb_spec n 6); [lia |].
  destruct (Nat.leb_spec n 9); [lia |].
  destruct (Nat.leb_spec n 20); [lia |].
  destruct (Nat.leb_spec n 30); [lia |].
  destruct (Nat.leb_spec n 40); [lia |].
  reflexivity.
Qed.

Lemma percent_step : forall n, percent (S n) <= percent n.
Proof.
  intros n. destruct (Nat.le_gt_cases 41 n) as [H | H].
  - rewrite !percent_large by lia. lia.
  - do 41 (destruct n as [|n]; [apply N.leb_le; reflexivity |]). lia.
Qed.

Theorem percent_nonincreasing : forall a b,
  (a <= b)%nat -> percent b <= percent a.
Proof.
  intros a b H. induction H as [|b H IH]; [lia |].
  pose proof (percent_step b). lia.
Qed.

Theorem percent_bounds : forall n, 35 <= percent n <= 100.
Proof.
  intros n. split.
  - destruct (Nat.le_gt_cases 41 n).
    + rewrite percent_large by lia. lia.
    + rewrite <- (percent_large 41) by lia. apply percent_nonincreasing. lia.
  - apply (percent_nonincreasing 0 n). lia.
Qed.

Theorem percent_full_iff : forall n, percent n = 100 <-> (n <= 3)%nat.
Proof.
  intros n. split; intros H.
  - destruct (Nat.le_gt_cases n 3) as [Hn | Hn]; [exact Hn |].
    pose proof (percent_nonincreasing 4 n ltac:(lia)) as H4.
    change (percent 4) with 80 in H4. lia.
  - unfold percent. destruct (Nat.leb_spec n 3); [reflexivity | lia].
Qed.

(** 310.15(B)(5): a neutral carrying only the unbalanced current of its own
    circuit is not counted; the common conductor of two phases and the
    neutral of a 4-wire wye, and the neutral of a 4-wire wye supplying
    mainly nonlinear loads, are. *)
Inductive NeutralCase : Set := UnbalancedOnly | TwoPhasesOfWye | NonlinearWye.

(** The conductors in a raceway or cable, for counting. Spare conductors
    are counted (note to Table 310.15(B)(3)(a)); grounding and bonding
    conductors are not, 310.15(B)(6). *)
Inductive Conductor : Set :=
  | Phase
  | Neutral (k : NeutralCase)
  | GroundingOrBonding
  | Spare.

Definition counted (c : Conductor) : bool :=
  match c with
  | Phase | Spare => true
  | Neutral UnbalancedOnly => false
  | Neutral _ => true
  | GroundingOrBonding => false
  end.

Definition count (cs : list Conductor) : nat := length (filter counted cs).

Lemma count_app : forall a b, count (a ++ b) = (count a + count b)%nat.
Proof.
  intros a b. unfold count. rewrite filter_app, length_app. reflexivity.
Qed.

Theorem grounding_not_counted : forall cs,
  count (GroundingOrBonding :: cs) = count cs.
Proof. reflexivity. Qed.

(** Where the conductors run. *)
Inductive Enclosure : Set :=
  | Raceway (length : N)
      (** a raceway of the given length in micrometres *)
  | Cable
      (** one multiconductor cable *)
  | Bundle (length : N) (ac_mc_exempt : bool)
      (** cables or single conductors outside raceways without spacing for
          the given length; [ac_mc_exempt]: Type AC or MC cables meeting
          310.15(B)(3)(a)(4) a through c *)
  | Sleeve (length : N) (conductors : nat)
      (** underground conductors entering or leaving an outdoor trench in
          RMC, IMC, PVC or RTRC of the given length, with the given number
          of conductors, 310.15(B)(3)(a)(3) *)
  | Wireway
  | Gutter.

(** The adjustment in percent for [n] current-carrying conductors. *)
Definition factor (e : Enclosure) (n : nat) : N :=
  match e with
  | Raceway len =>
      if Units.permitted_up_to Units.nipple_length len then 100 else percent n
  | Cable => percent n
  | Bundle len acmc =>
      if Units.permitted_up_to Units.nipple_length len then 100
      else if acmc then (if Nat.leb n 20 then 100 else 60)
      else percent n
  | Sleeve len k =>
      if Units.permitted_up_to Units.trench_sleeve len && Nat.leb k 4
      then 100 else percent n
  | Wireway | Gutter => if Nat.leb n 30 then 100 else percent n
  end.

Theorem factor_bounds : forall e n, 35 <= factor e n <= 100.
Proof.
  intros e n. pose proof (percent_bounds n).
  destruct e; simpl;
    repeat match goal with
           | |- context [if ?b then _ else _] => destruct b
           end; lia.
Qed.

(** Raceways and nipples up to 24 in. carry no adjustment. *)
Theorem nipple_exempt : forall len n,
  len <= Units.inches 24 -> factor (Raceway len) n = 100.
Proof.
  intros len n H.
  assert (E : Units.permitted_up_to Units.nipple_length len = true).
  { rewrite Units.permitted_up_to_max. apply N.leb_le.
    change (N.max (Units.si Units.nipple_length) (Units.ip Units.nipple_length))
      with 609600.
    unfold Units.inches in H. lia. }
  simpl. rewrite E. reflexivity.
Qed.

(** In a wireway or auxiliary gutter the factor drops from 100 percent at
    30 conductors to 40 percent at 31; in a raceway 30 conductors take 45
    percent. *)
Theorem wireway_step :
  factor Wireway 30 = 100 /\ factor Wireway 31 = 40 /\
  factor (Raceway (Units.feet 50)) 30 = 45.
Proof. repeat split. Qed.

(** AC and MC cables meeting 310.15(B)(3)(a)(4) a through c go from no
    adjustment at 20 conductors to 60 percent at 21, where Table
    310.15(B)(3)(a) gives 45. *)
Theorem ac_mc_step :
  factor (Bundle (Units.feet 10) true) 20 = 100 /\
  factor (Bundle (Units.feet 10) true) 21 = 60 /\ percent 21 = 45.
Proof. repeat split. Qed.

End Adjustment.

(******************************************************************************)
(*                                                                            *)
(*                    SECTION 7: CONDITIONS OF USE AND TERMINATIONS           *)
(*                                                                            *)
(*  A conductor's ampacity under its conditions of use: the table value at    *)
(*  its insulation rating, corrected for ambient and adjusted for bundling,   *)
(*  limited by the termination provisions of 110.14(C).                       *)
(*                                                                            *)
(******************************************************************************)

Module Conditions.
Local Open Scope N_scope.
Import Temp.

Record t : Set := mk {
  material : Material.t;
  insulation : Insulation.t;
  location : Location.t;
  base_ambient : Z;
    (** room or outdoor temperature, degrees Celsius *)
  rooftop_gap : option N;
    (** micrometres from roof to raceway, for raceways in sunlight on
        rooftops *)
  enclosure : Adjustment.Enclosure;
  ccc : nat;
    (** current-carrying conductors, as counted by [Adjustment.count] *)
  termination_listed : option Temp.t
    (** the temperature for which the terminations are listed and
        identified, where stated *)
}.

Definition ambient (k : t) : Z :=
  (base_ambient k + Correction.rooftop_adder (insulation k) (rooftop_gap k))%Z.

Definition insulation_rating (k : t) : option Temp.t :=
  Insulation.rating (insulation k) (location k).

(** 110.14(C)(1): the column the termination provisions allow for a
    circuit rated [r] amperes with conductors of size [s] and insulation
    rating [c]; [None] where 110.14(C)(1)(b) admits no conductor of that
    rating. *)
Definition termination_column (listed : option Temp.t) (r : N) (s : Size.t)
    (c : Temp.t) : option Temp.t :=
  match listed with
  | Some l => Some (Temp.min c l)
  | None =>
      if (r <=? 100) || Nat.leb (Size.rank s) (Size.rank Size.AWG1)
      then Some C60
      else match c with C60 => None | _ => Some C75 end
  end.

(** The termination column never exceeds the conductor's own rating,
    110.14(C). *)
Theorem termination_column_le : forall listed r s c d,
  termination_column listed r s c = Some d -> (Temp.rank d <= Temp.rank c)%nat.
Proof.
  intros listed r s c d H. unfold termination_column in H.
  destruct listed as [l |].
  - injection H as <-. rewrite Temp.min_rank. lia.
  - destruct ((r <=? 100) || Nat.leb (Size.rank s) (Size.rank Size.AWG1)).
    + injection H as <-. simpl. lia.
    + destruct c; inversion H; subst; simpl; lia.
Qed.

(** Corrected and adjusted ampacity of one conductor, tenths of a mA. *)
Definition corrected_adjusted (k : t) (s : Size.t) : option N :=
  match insulation_rating k with
  | None => None
  | Some c =>
      match Ampacity.table (material k) c s,
            Correction.factor c (ambient k) with
      | Some a, Some f => Some (a * f * Adjustment.factor (enclosure k) (ccc k))
      | _, _ => None
      end
  end.

(** The termination column for these conditions. *)
Definition column (k : t) (r : N) (s : Size.t) : option Temp.t :=
  match insulation_rating k with
  | None => None
  | Some c => termination_column (termination_listed k) r s c
  end.

(** Table ampacity at the termination column, tenths of a mA. *)
Definition termination_ampacity (k : t) (r : N) (s : Size.t) : option N :=
  match column k r s with
  | None => None
  | Some d => option_map Current.amperes (Ampacity.table (material k) d s)
  end.

(** Raising the circuit rating changes the termination column only by
    passing 100 amperes with conductors larger than 1 AWG on equipment not
    listed for a termination temperature, which moves the column from 60 C
    to 75 C, or excludes 60 C conductors. *)
Lemma column_cases : forall k r r' s, r <= r' ->
  column k r s = column k r' s \/
  column k r' s = None \/
  (column k r s = Some C60 /\ column k r' s = Some C75 /\
   r <= 100 /\ 100 < r' /\ (Size.rank Size.AWG1 < Size.rank s)%nat).
Proof.
  intros k r r' s Hle. unfold column, termination_column.
  destruct (insulation_rating k) as [c |]; [| left; reflexivity].
  destruct (termination_listed k) as [l |]; [left; reflexivity |].
  destruct (N.leb_spec r 100) as [H1 | H1];
    destruct (N.leb_spec r' 100) as [H2 | H2];
    destruct (Nat.leb_spec (Size.rank s) (Size.rank Size.AWG1)) as [H3 | H3];
    simpl in *; try (left; reflexivity); try (exfalso; lia).
  destruct c.
  - right. left. reflexivity.
  - right. right. split; [reflexivity |]. split; [reflexivity |]. lia.
  - right. right. split; [reflexivity |]. split; [reflexivity |]. lia.
Qed.

(** The ampacity of one conductor under its conditions of use. *)
Definition ampacity (k : t) (r : N) (s : Size.t) : option N :=
  match corrected_adjusted k s, termination_ampacity k r s with
  | Some x, Some y => Some (N.min x y)
  | _, _ => None
  end.

Theorem ampacity_le_termination : forall k r s a t,
  ampacity k r s = Some a -> termination_ampacity k r s = Some t -> a <= t.
Proof.
  intros k r s a t Ha Ht. unfold ampacity in Ha. rewrite Ht in Ha.
  destruct (corrected_adjusted k s); [| discriminate].
  injection Ha as <-. lia.
Qed.

(** Above 25 C the corrected and adjusted ampacity does not exceed the
    table value at the insulation rating. *)
Theorem corrected_adjusted_le_table : forall k s c a x,
  (26 <= ambient k)%Z ->
  insulation_rating k = Some c -> Ampacity.table (material k) c s = Some a ->
  corrected_adjusted k s = Some x -> x <= Current.amperes a.
Proof.
  intros k s c a x Ht Hc Ha Hx. unfold corrected_adjusted in Hx.
  rewrite Hc, Ha in Hx.
  destruct (Correction.factor c (ambient k)) as [f |] eqn:Hf; [| discriminate].
  injection Hx as <-. pose proof (Correction.factor_at_most_one c _ f Ht Hf).
  pose proof (Adjustment.factor_bounds (enclosure k) (ccc k)).
  assert (Hfa : f * Adjustment.factor (enclosure k) (ccc k) <= 10000).
  { apply N.le_trans with (100 * 100); [apply N.mul_le_mono; lia | lia]. }
  unfold Current.amperes. rewrite <- N.mul_assoc.
  apply N.mul_le_mono_l. exact Hfa.
Qed.

End Conditions.

(******************************************************************************)
(*                                                                            *)
(*                    SECTION 8: OVERCURRENT PROTECTION                       *)
(*                                                                            *)
(*  The standard ratings of 240.6(A) and the protection of conductors by      *)
(*  240.4(B), (C) and (D): a device of a lower rating protects whatever a     *)
(*  higher one does, above 800 amperes the conductor must carry the rating,   *)
(*  and the small-conductor limits are the 60 C ampacities.                   *)
(*                                                                            *)
(******************************************************************************)

Module Overcurrent.
Local Open Scope N_scope.
Import Size Material.

(** Table 240.6(A). *)
Definition standard : list N :=
  [15; 20; 25; 30; 35; 40; 45; 50; 60; 70; 80; 90; 100; 110; 125; 150; 175;
   200; 225; 250; 300; 350; 400; 450; 500; 600; 700; 800; 1000; 1200; 1600;
   2000; 2500; 3000; 4000; 5000; 6000].

(** 240.6(A): additional standard ratings for fuses. *)
Definition fuse_additional : list N := [1; 3; 6; 10; 601].

Inductive Device : Set := Fuse | Breaker.

(** The standard ratings of each kind of device, in increasing order. *)
Definition ratings (d : Device) : list N :=
  match d with
  | Breaker => standard
  | Fuse =>
      [1; 3; 6; 10; 15; 20; 25; 30; 35; 40; 45; 50; 60; 70; 80; 90; 100; 110;
       125; 150; 175; 200; 225; 250; 300; 350; 400; 450; 500; 600; 601; 700;
       800; 1000; 1200; 1600; 2000; 2500; 3000; 4000; 5000; 6000]
  end.

Definition is_rating (d : Device) (r : N) : bool :=
  existsb (N.eqb r) (ratings d).

Lemma is_rating_spec : forall d r, is_rating d r = true <-> In r (ratings d).
Proof.
  intros d r. unfold is_rating. rewrite existsb_exists. split.
  - intros [x [Hx Heq]]. apply N.eqb_eq in Heq. subst. exact Hx.
  - intros H. exists r. split; [exact H | apply N.eqb_refl].
Qed.

(** The fuse ratings are those of Table 240.6(A) with the additional
    ratings, and the breaker ratings are among them. *)
Theorem fuse_ratings_merge : forall r,
  In r (ratings Fuse) <-> In r standard \/ In r fuse_additional.
Proof.
  intros r.
  assert (H1 : forallb (fun x => existsb (N.eqb x) standard
                               || existsb (N.eqb x) fuse_additional)
                 (ratings Fuse) = true) by (vm_compute; reflexivity).
  assert (H2 : forallb (fun x => existsb (N.eqb x) (ratings Fuse))
                 (standard ++ fuse_additional) = true)
    by (vm_compute; reflexivity).
  split.
  - intros H. rewrite forallb_forall in H1. specialize (H1 r H).
    apply orb_true_iff in H1 as [E | E]; [left | right];
      apply existsb_exists in E as [x [Hx Ex]]; apply N.eqb_eq in Ex;
      subst; exact Hx.
  - intros H. rewrite forallb_forall in H2.
    assert (Hin : In r (standard ++ fuse_additional))
      by (apply in_or_app; exact H).
    specialize (H2 r Hin). apply existsb_exists in H2 as [x [Hx Ex]].
    apply N.eqb_eq in Ex. subst. exact Hx.
Qed.

Lemma ratings_sorted : forall d,
  StronglySorted (fun a b => (a <? b) = true) (ratings d).
Proof.
  intros d. apply ListHelpers.sorted_by_spec.
  destruct d; vm_compute; reflexivity.
Qed.

(** The smallest rating of the device at least the current [i], in tenths
    of a milliampere. *)
Definition at_least (d : Device) (i : N) : option N :=
  find (fun r => i <=? Current.amperes r) (ratings d).

Lemma at_least_spec : forall d i r, at_least d i = Some r ->
  In r (ratings d) /\ i <= Current.amperes r /\
  forall r', In r' (ratings d) -> i <= Current.amperes r' -> r <= r'.
Proof.
  intros d i r H. unfold at_least in H.
  pose proof (find_some _ _ H) as [Hin Hi]. apply N.leb_le in Hi.
  split; [exact Hin | split; [exact Hi |]].
  intros r' Hr' Hi'.
  destruct (ListHelpers.find_least _ _ _ (ratings_sorted d) r H r' Hr'
              (proj2 (N.leb_le _ _) Hi')) as [-> | Hlt]; [lia |].
  apply N.ltb_lt in Hlt. lia.
Qed.

Theorem at_least_exists : forall d i,
  i <= Current.amperes 6000 -> exists r, at_least d i = Some r.
Proof.
  intros d i H. unfold at_least.
  destruct (find (fun r => i <=? Current.amperes r) (ratings d)) eqn:E;
    [eexists; reflexivity |].
  assert (Hin : In 6000 (ratings d)) by (destruct d; simpl; tauto).
  pose proof (find_none _ _ E 6000 Hin) as Hf. cbn beta in Hf.
  apply N.leb_gt in Hf. unfold Current.amperes in *. lia.
Qed.

(** 240.4(D): the largest rating permitted for small conductors. The
    conditions of (D)(1) and (D)(2) on 18 and 16 AWG are [small_conditions]. *)
Definition small_limit (m : Material.t) (s : Size.t) : option N :=
  match m, s with
  | Copper, AWG18 => Some 7
  | Copper, AWG16 => Some 10
  | Copper, AWG14 => Some 15
  | Copper, AWG12 => Some 20
  | Copper, AWG10 => Some 30
  | Aluminum, AWG12 => Some 15
  | Aluminum, AWG10 => Some 25
  | _, _ => None
  end.

(** The devices 240.4(D)(1) and (D)(2) admit for 18 and 16 AWG copper. *)
Inductive SmallDevice : Set :=
  | ListedBreaker
      (** branch-circuit-rated breaker listed and marked for the size *)
  | ListedFuse
      (** branch-circuit-rated fuse listed and marked for the size *)
  | ClassCCJT
      (** Class CC, J or T fuse *)
  | OtherDevice.

(** The conditions of 240.4(D)(1) and (D)(2): continuous load at most 5.6
    amperes on 18 AWG and 8 amperes on 16 AWG, under one of those devices. *)
Definition small_conditions (s : Size.t) (continuous : N) (dev : SmallDevice)
    : bool :=
  let dev_ok := match dev with OtherDevice => false | _ => true end in
  match s with
  | AWG18 => (continuous <=? Current.milliamperes 5600) && dev_ok
  | AWG16 => (continuous <=? Current.amperes 8) && dev_ok
  | _ => true
  end.

(** The 240.4(D) limits for 14 through 10 AWG are the 60 C ampacities of
    Table 310.15(B)(16), and lie below the 75 C ampacities. *)
Theorem small_limits_are_60C : forall m s l,
  small_limit m s = Some l -> s <> AWG18 -> s <> AWG16 ->
  Ampacity.table m Temp.C60 s = Some l /\
  exists a, Ampacity.table m Temp.C75 s = Some a /\ l < a.
Proof.
  intros m s l H H18 H16.
  destruct m, s; simpl in H; try discriminate; try congruence;
    injection H as <-; simpl; split; try reflexivity; eexists; split;
    try reflexivity; lia.
Qed.

(** Whether a current, in tenths of a milliampere, is a standard rating of
    a fuse or circuit breaker, 240.4(B)(2). *)
Definition corresponds (a : N) : bool :=
  existsb (fun r => a =? Current.amperes r) (ratings Fuse).

(** 240.4(B), (C) and (D): a device of kind [d] and rating [r] protects
    conductors of material [m], size [s] and ampacity [a]. [cord_receptacles]
    marks a branch circuit supplying more than one receptacle for
    cord-and-plug-connected portable loads. *)
Definition protects (d : Device) (m : Material.t) (s : Size.t)
    (cord_receptacles : bool) (a r : N) : bool :=
  is_rating d r &&
  match small_limit m s with Some l => r <=? l | None => true end &&
  ((Current.amperes r <=? a)
   || (negb cord_receptacles && (r <=? 800) && negb (corresponds a)
       && match at_least d a with Some r' => r =? r' | None => false end)).

(** A lower standard rating protects whatever a higher one protects. *)
Theorem protects_downward : forall d m s cr a r r',
  protects d m s cr a r = true -> In r' (ratings d) -> r' <= r ->
  protects d m s cr a r' = true.
Proof.
  intros d m s cr a r r' H Hin Hle. unfold protects in *.
  apply andb_true_iff in H as [H Hg]. apply andb_true_iff in H as [_ Hl].
  rewrite (proj2 (is_rating_spec d r') Hin). simpl.
  apply andb_true_iff. split.
  - destruct (small_limit m s); [| reflexivity].
    apply N.leb_le in Hl. apply N.leb_le. lia.
  - apply orb_true_iff in Hg as [Hg | Hg].
    + apply N.leb_le in Hg. apply orb_true_iff. left. apply N.leb_le.
      unfold Current.amperes in *. lia.
    + destruct (N.leb_spec (Current.amperes r') a) as [Hra | Hra];
        [simpl; reflexivity |].
      apply orb_true_iff. right.
      destruct (at_least d a) as [r'' |] eqn:E;
        [| rewrite andb_false_r in Hg; discriminate].
      apply andb_true_iff in Hg as [Hg Heq]. apply N.eqb_eq in Heq. subst r''.
      pose proof (at_least_spec d a r E) as [_ [_ Hmin]].
      assert (r <= r') by (apply Hmin; [exact Hin | lia]).
      replace r' with r by lia. rewrite Hg, N.eqb_refl. reflexivity.
Qed.

(** 240.4(C): above 800 amperes the conductors carry the full rating. *)
Theorem protects_above_800 : forall d m s cr a r,
  800 < r -> protects d m s cr a r = true -> Current.amperes r <= a.
Proof.
  intros d m s cr a r Hr H. unfold protects in H.
  apply andb_true_iff in H as [_ H]. apply orb_true_iff in H as [H | H].
  - apply N.leb_le, H.
  - apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [H _].
    apply andb_true_iff in H as [_ H]. apply N.leb_le in H. lia.
Qed.

(** 240.4(B): a rating above the ampacity is the next standard rating, at
    most 800 amperes, on a circuit without receptacles for portable loads,
    for an ampacity that is not itself a standard rating. *)
Theorem next_size_up : forall d m s cr a r,
  protects d m s cr a r = true -> a < Current.amperes r ->
  cr = false /\ r <= 800 /\ corresponds a = false /\ at_least d a = Some r.
Proof.
  intros d m s cr a r H Ha. unfold protects in H.
  apply andb_true_iff in H as [_ H]. apply orb_true_iff in H as [H | H].
  - apply N.leb_le in H. lia.
  - destruct (at_least d a) as [r' |] eqn:E;
      [| rewrite andb_false_r in H; discriminate].
    apply andb_true_iff in H as [H Heq]. apply N.eqb_eq in Heq. subst r'.
    apply andb_true_iff in H as [H Hc]. apply andb_true_iff in H as [Hcr H8].
    apply negb_true_iff in Hcr, Hc. apply N.leb_le in H8. auto.
Qed.

End Overcurrent.

(******************************************************************************)
(*                                                                            *)
(*                    SECTION 9: EQUIPMENT GROUNDING CONDUCTORS               *)
(*                                                                            *)
(*  Table 250.122 in circular mils, with 250.122(A) and (B). The aluminum     *)
(*  entries for 5000 and 6000 amperes read 1200 kcmil, an area no size of     *)
(*  Chapter 9 Table 8 has; the smallest size meeting them is 1250 kcmil.      *)
(*                                                                            *)
(******************************************************************************)

Module Grounding.
Local Open Scope N_scope.
Import Size Material.

(** Each row: the largest rating or setting of the automatic overcurrent
    device ahead of the equipment, then the minimum copper and the minimum
    aluminum equipment grounding conductor in circular mils. *)
Definition rows : list (N * N * N) :=
  [ (15, cmil AWG14, cmil AWG12);
    (20, cmil AWG12, cmil AWG10);
    (60, cmil AWG10, cmil AWG8);
    (100, cmil AWG8, cmil AWG6);
    (200, cmil AWG6, cmil AWG4);
    (300, cmil AWG4, cmil AWG2);
    (400, cmil AWG3, cmil AWG1);
    (500, cmil AWG2, cmil AWG1_0);
    (600, cmil AWG1, cmil AWG2_0);
    (800, cmil AWG1_0, cmil AWG3_0);
    (1000, cmil AWG2_0, cmil AWG4_0);
    (1200, cmil AWG3_0, cmil KC250);
    (1600, cmil AWG4_0, cmil KC350);
    (2000, cmil KC250, cmil KC400);
    (2500, cmil KC350, cmil KC600);
    (3000, cmil KC400, cmil KC600);
    (4000, cmil KC500, cmil KC750);
    (5000, cmil KC700, 1200000);
    (6000, cmil KC800, 1200000) ].

Definition pick (m : Material.t) (row : N * N * N) : N :=
  match m with Copper => snd (fst row) | Aluminum => snd row end.

Definition row_for (r : N) : option (N * N * N) :=
  find (fun row => r <=? fst (fst row)) rows.

(** The minimum area for a device of rating [r] amperes. *)
Definition minimum_cmil (m : Material.t) (r : N) : option N :=
  option_map (pick m) (row_for r).

Theorem minimum_defined_iff : forall m r,
  minimum_cmil m r <> None <-> r <= 6000.
Proof.
  intros m r. unfold minimum_cmil. split.
  - intros H. destruct (row_for r) as [row |] eqn:E; [| contradiction].
    unfold row_for in E. apply find_some in E as [Hin Hr].
    apply N.leb_le in Hr.
    assert (Hall : forallb (fun row => fst (fst row) <=? 6000) rows = true)
      by (vm_compute; reflexivity).
    rewrite forallb_forall in Hall. specialize (Hall row Hin).
    apply N.leb_le in Hall. lia.
  - intros H. destruct (row_for r) eqn:E; [discriminate |].
    unfold row_for in E.
    assert (Hin : In (6000, cmil KC800, 1200000) rows) by (simpl; tauto).
    pose proof (find_none _ _ E _ Hin) as Hf. cbn beta in Hf.
    apply N.leb_gt in Hf. simpl in Hf. lia.
Qed.

Theorem aluminum_larger : forall r c a,
  minimum_cmil Copper r = Some c -> minimum_cmil Aluminum r = Some a -> c < a.
Proof.
  intros r c a Hc Ha. unfold minimum_cmil in *.
  destruct (row_for r) as [row |] eqn:E; [| discriminate].
  injection Hc as <-. injection Ha as <-.
  unfold row_for in E. apply find_some in E as [Hin _].
  assert (H : forallb (fun row => pick Copper row <? pick Aluminum row) rows
              = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. apply N.ltb_lt, H, Hin.
Qed.

(** [find] by an increasing threshold on rows whose thresholds increase and
    whose values do not decrease yields a value that does not decrease. *)
Lemma find_threshold_monotone : forall (v : N * N * N -> N) l,
  StronglySorted (fun a b => ((fst (fst a) <? fst (fst b)) && (v a <=? v b))
                             = true) l ->
  forall r1 r2 x1 x2, r1 <= r2 ->
  find (fun row => r1 <=? fst (fst row)) l = Some x1 ->
  find (fun row => r2 <=? fst (fst row)) l = Some x2 -> v x1 <= v x2.
Proof.
  intros v l Hs. induction Hs as [|a l' _ IH Hf]; simpl;
    intros r1 r2 x1 x2 Hr H1 H2; [discriminate |].
  destruct (r1 <=? fst (fst a)) eqn:E1, (r2 <=? fst (fst a)) eqn:E2.
  - injection H1 as <-. injection H2 as <-. lia.
  - injection H1 as <-. apply find_some in H2 as [Hin _].
    rewrite Forall_forall in Hf. specialize (Hf x2 Hin).
    apply andb_true_iff in Hf as [_ Hf]. apply N.leb_le, Hf.
  - apply N.leb_gt in E1. apply N.leb_le in E2. lia.
  - apply (IH r1 r2 x1 x2 Hr H1 H2).
Qed.

Theorem minimum_nondecreasing : forall m r1 r2 c1 c2, r1 <= r2 ->
  minimum_cmil m r1 = Some c1 -> minimum_cmil m r2 = Some c2 -> c1 <= c2.
Proof.
  intros m r1 r2 c1 c2 Hr H1 H2. unfold minimum_cmil, row_for in *.
  destruct (find (fun row => r1 <=? fst (fst row)) rows) as [x1 |] eqn:E1;
    [| discriminate].
  destruct (find (fun row => r2 <=? fst (fst row)) rows) as [x2 |] eqn:E2;
    [| discriminate].
  injection H1 as <-. injection H2 as <-.
  assert (Hb : ListHelpers.sorted_by (fun a b => (fst (fst a) <? fst (fst b))
                                     && (pick m a <=? pick m b)) rows = true)
    by (destruct m; vm_compute; reflexivity).
  apply ListHelpers.sorted_by_spec in Hb.
  apply (find_threshold_monotone (pick m) rows Hb r1 r2 x1 x2 Hr E1 E2).
Qed.

(** The 1200 kcmil aluminum entries. *)
Theorem aluminum_1200_kcmil :
  minimum_cmil Aluminum 5000 = Some 1200000 /\
  minimum_cmil Aluminum 6000 = Some 1200000 /\
  (forall s, cmil s <> 1200000) /\
  at_least_cmil 1200000 = Some KC1250.
Proof.
  split; [reflexivity |]. split; [reflexivity |]. split; [| reflexivity].
  intros s. destruct s; vm_compute; discriminate.
Qed.

(** 250.122(A): not smaller than Table 250.122, and not required to be
    larger than the circuit conductors. *)
Definition required_cmil (m : Material.t) (r : N) (circuit : Size.t)
    : option N :=
  option_map (fun c => N.min c (cmil circuit)) (minimum_cmil m r).

Definition egc_ok (m : Material.t) (r : N) (circuit g : Size.t) : bool :=
  match required_cmil m r circuit with
  | Some c => c <=? cmil g
  | None => false
  end.

Definition egc_size (m : Material.t) (r : N) (circuit : Size.t)
    : option Size.t :=
  match required_cmil m r circuit with
  | Some c => at_least_cmil c
  | None => None
  end.

Theorem egc_size_least : forall m r circuit g,
  egc_size m r circuit = Some g ->
  egc_ok m r circuit g = true /\
  forall g', egc_ok m r circuit g' = true -> (rank g <= rank g')%nat.
Proof.
  intros m r circuit g H. unfold egc_size, egc_ok in *.
  destruct (required_cmil m r circuit) as [c |]; [| discriminate].
  apply at_least_cmil_spec in H as [Hc Hmin]. split.
  - apply N.leb_le, Hc.
  - intros g' Hg'. apply Hmin, N.leb_le, Hg'.
Qed.

Theorem egc_not_above_circuit : forall m r circuit g,
  egc_size m r circuit = Some g -> (rank g <= rank circuit)%nat.
Proof.
  intros m r circuit g H. pose proof H as H0.
  apply egc_size_least in H as [_ Hmin].
  apply Hmin. unfold egc_ok, required_cmil.
  destruct (minimum_cmil m r) as [c |] eqn:E.
  - simpl. apply N.leb_le. lia.
  - unfold egc_size, required_cmil in H0. rewrite E in H0. discriminate.
Qed.

Theorem egc_size_exists : forall m r circuit,
  r <= 6000 -> exists g, egc_size m r circuit = Some g.
Proof.
  intros m r circuit H. apply (minimum_defined_iff m r) in H.
  unfold egc_size, required_cmil.
  destruct (minimum_cmil m r) as [c |]; [| contradiction]. simpl.
  unfold at_least_cmil.
  destruct (find (fun s => N.min c (cmil circuit) <=? cmil s) Size.all) eqn:E;
    [eexists; reflexivity |].
  pose proof (find_none _ _ E circuit (Size.all_complete circuit)) as Hf.
  cbn beta in Hf. apply N.leb_gt in Hf. lia.
Qed.

(** 250.122(B): ungrounded conductors increased from the minimum size
    [minimum] that has sufficient ampacity to [actual] take an equipment
    grounding conductor [g] increased in proportion to their area, here
    with both sides multiplied by the area of [minimum]. *)
Definition increased_ok (m : Material.t) (r : N) (minimum actual g : Size.t)
    : bool :=
  match minimum_cmil m r with
  | Some c =>
      N.min (c * cmil actual) (cmil actual * cmil minimum)
      <=? cmil g * cmil minimum
  | None => false
  end.

Lemma cmil_pos : forall s, 0 < cmil s.
Proof. destruct s; reflexivity. Qed.

(** Without an increase, 250.122(B) asks what 250.122(A) asks. *)
Theorem increased_unchanged : forall m r s g,
  increased_ok m r s s g = egc_ok m r s g.
Proof.
  intros m r s g. unfold increased_ok, egc_ok, required_cmil.
  destruct (minimum_cmil m r) as [c |]; [simpl | reflexivity].
  rewrite N.mul_min_distr_r. pose proof (cmil_pos s).
  destruct (N.leb_spec (N.min c (cmil s) * cmil s) (cmil g * cmil s))
      as [H1 | H1],
    (N.leb_spec (N.min c (cmil s)) (cmil g)) as [H2 | H2]; try reflexivity.
  - apply N.mul_le_mono_pos_r in H1; [lia | exact H].
  - assert (N.min c (cmil s) * cmil s <= cmil g * cmil s)
      by (apply N.mul_le_mono_r; exact H2). lia.
Qed.

End Grounding.

(******************************************************************************)
(*                                                                            *)
(*                    SECTION 10: CIRCUIT SIZING                              *)
(*                                                                            *)
(*  Branch circuits, feeders and services: the device rating of 210.20(A)     *)
(*  and 215.3, not below the noncontinuous load plus 125 percent of the       *)
(*  continuous load, and of 230.79 for services; the conductors of            *)
(*  210.19(A)(1), 215.2(A)(1) and 230.42(A) at that load before correction    *)
(*  and adjustment and at the whole load after them; protection by 240.4      *)
(*  and 230.90(A); the minimum sizes of Table 310.106(A); parallel sets of    *)
(*  310.10(H); the equipment grounding conductor of 250.122. The procedure    *)
(*  [design] returns the smallest conductor any rating admits, the least      *)
(*  rating for it, and the least grounding conductor. Its result complies,    *)
(*  no compliant design has a smaller conductor, and it fails only where no   *)
(*  design complies. For branch circuits and feeders its rating is the least  *)
(*  the load admits; for services a higher rating can admit a smaller         *)
(*  conductor, through the 100-ampere boundary of 110.14(C)(1).               *)
(*                                                                            *)
(******************************************************************************)

Module Circuit.
Local Open Scope N_scope.
Import Temp Overcurrent.

(** The installations of 230.79(A) to (D). *)
Inductive ServiceType : Set :=
  OneCircuit | TwoCircuit | OneFamily | OtherService.

Inductive Kind : Set := Branch | Feeder | Service (st : ServiceType).

(** 230.79: the least rating of a service disconnecting means. *)
Definition service_minimum (st : ServiceType) : N :=
  match st with
  | OneCircuit => 15 | TwoCircuit => 30 | OneFamily => 100 | OtherService => 60
  end.

Record Spec : Set := mkSpec {
  kind : Kind;
  conditions : Conditions.t;
  device : Overcurrent.Device;
  noncontinuous : N;
    (** tenths of a milliampere *)
  continuous : N;
    (** tenths of a milliampere *)
  rated_100 : bool;
    (** the assembly with its overcurrent devices is listed for operation at
        100 percent of its rating *)
  cord_receptacles : bool;
    (** a branch circuit supplying more than one receptacle for
        cord-and-plug-connected portable loads *)
  sets : N
    (** conductors in parallel per phase, each set in its own raceway *)
}.

Definition material (x : Spec) : Material.t :=
  Conditions.material (conditions x).

(** The noncontinuous load plus 125 percent of the continuous load, or 100
    percent where the assembly is listed for it, in hundredths of the
    current unit. *)
Definition load_125 (x : Spec) : N :=
  100 * noncontinuous x + (if rated_100 x then 100 else 125) * continuous x.

(** The maximum load to be served. *)
Definition load (x : Spec) : N := noncontinuous x + continuous x.

Lemma load_le_125 : forall x, 100 * load x <= load_125 x.
Proof. intros x. unfold load, load_125. destruct (rated_100 x); lia. Qed.

(** A standard rating of the device not below [load_125] for branch
    circuits and feeders, 210.20(A) and 215.3, and for services not below
    the load and the minimum of 230.79. *)
Definition rating_ok (x : Spec) (r : N) : bool :=
  is_rating (device x) r &&
  match kind x with
  | Service st => (load x <=? Current.amperes r) && (service_minimum st <=? r)
  | _ => load_125 x <=? 100 * Current.amperes r
  end.

(** Table 310.106(A), conductors rated 0 to 2000 volts. *)
Definition minimum_size (m : Material.t) : Size.t :=
  match m with
  | Material.Copper => Size.AWG14
  | Material.Aluminum => Size.AWG12
  end.

(** The conductor requirements for size [s] under a device of rating [r]. *)
Definition conductor_ok (x : Spec) (r : N) (s : Size.t) : bool :=
  let k := conditions x in
  (1 <=? sets x)
  && Nat.leb (Size.rank (minimum_size (material x))) (Size.rank s)
  && (if 2 <=? sets x
      then Nat.leb (Size.rank Size.AWG1_0) (Size.rank s) else true)
  && match Conditions.termination_ampacity k r s, Conditions.ampacity k r s with
     | Some t, Some a =>
         (load_125 x <=? 100 * (sets x * t))
         && (load x <=? sets x * a)
         && protects (device x) (material x) s (cord_receptacles x)
              (sets x * a) r
         && (if cord_receptacles x
             then Current.amperes r <=? sets x * a else true)
     | _, _ => false
     end.

Record Design : Set := mkDesign {
  d_rating : N;
  d_size : Size.t;
  d_egc : Size.t
}.

(** The least rating admitting conductors of size [s]. *)
Definition rating_for (x : Spec) (s : Size.t) : option N :=
  find (fun r => rating_ok x r && conductor_ok x r s) (ratings (device x)).

Definition admissible (x : Spec) (s : Size.t) : bool :=
  match rating_for x s with Some _ => true | None => false end.

(** The smallest conductor some rating admits, the least rating admitting
    it, and the least equipment grounding conductor. *)
Definition design (x : Spec) : option Design :=
  match find (admissible x) Size.all with
  | None => None
  | Some s =>
      match rating_for x s with
      | None => None
      | Some r =>
          match Grounding.egc_size (material x) r s with
          | None => None
          | Some g => Some (mkDesign r s g)
          end
      end
  end.

Definition complies (x : Spec) (d : Design) : Prop :=
  rating_ok x (d_rating d) = true /\
  conductor_ok x (d_rating d) (d_size d) = true /\
  Grounding.egc_ok (material x) (d_rating d) (d_size d) (d_egc d) = true.

Lemma rating_ok_in : forall x r,
  rating_ok x r = true -> In r (ratings (device x)).
Proof.
  intros x r H. apply andb_true_iff in H as [H _]. apply is_rating_spec, H.
Qed.

Lemma rating_least : forall x r,
  find (rating_ok x) (ratings (device x)) = Some r ->
  forall r', rating_ok x r' = true -> r <= r'.
Proof.
  intros x r H r' Hr'.
  destruct (ListHelpers.find_least _ _ _ (ratings_sorted (device x)) r H r'
              (rating_ok_in x r' Hr') Hr') as [-> | Hlt]; [lia |].
  apply N.ltb_lt in Hlt. lia.
Qed.

(** The 60 C ampacity of every size above 1 AWG is at least 100 amperes. *)
Lemma table60_large : forall m s, (Size.rank Size.AWG1 < Size.rank s)%nat ->
  exists t, Ampacity.table m C60 s = Some t /\ 100 <= t.
Proof.
  intros m s Hs.
  assert (H : Ampacity.check (fun m _ s =>
      negb (Nat.ltb (Size.rank Size.AWG1) (Size.rank s)) ||
      match Ampacity.table m C60 s with Some t => 100 <=? t | None => false end)
      = true) by (vm_compute; reflexivity).
  pose proof (Ampacity.check_spec _ H m C60 s) as Hp. cbn beta in Hp.
  apply Nat.ltb_lt in Hs. rewrite Hs in Hp. simpl in Hp.
  destruct (Ampacity.table m C60 s) as [t |]; [| discriminate].
  exists t. split; [reflexivity | apply N.leb_le, Hp].
Qed.

Lemma small_limit_none : forall m s, (Size.rank Size.AWG1 < Size.rank s)%nat ->
  small_limit m s = None.
Proof. intros m s H. destruct m, s; simpl in H; try lia; reflexivity. Qed.

(** A conductor that meets its requirements under a device meets them under
    any lower standard rating not below the noncontinuous load plus 125
    percent of the continuous load. *)
Lemma conductor_ok_downward : forall x r r' s,
  In r (ratings (device x)) -> load_125 x <= 100 * Current.amperes r ->
  In r' (ratings (device x)) -> r <= r' ->
  conductor_ok x r' s = true -> conductor_ok x r s = true.
Proof.
  intros x r r' s Hrin Hrl Hr' Hle H.
  unfold conductor_ok in *.
  apply andb_true_iff in H as [H Hm]. rewrite H, andb_true_l.
  apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [Hn _].
  apply N.leb_le in Hn.
  destruct (Conditions.column_cases (conditions x) r r' s Hle)
    as [Heq | [Hnone | [H60 [H75 [Hr100 [Hr'100 Hs]]]]]].
  - (* the column does not change *)
    unfold Conditions.ampacity, Conditions.termination_ampacity in *.
    rewrite Heq.
    destruct (Conditions.column (conditions x) r' s) as [d |];
      [| simpl in Hm; discriminate Hm].
    destruct (Ampacity.table (Conditions.material (conditions x)) d s) as [t |];
      [| simpl in Hm; discriminate Hm].
    cbn [option_map] in *.
    destruct (Conditions.corrected_adjusted (conditions x) s) as [ca |];
      [| simpl in Hm; discriminate Hm].
    cbn [option_map] in *.
    apply andb_true_iff in Hm as [Hm Hc]. apply andb_true_iff in Hm as [Hm Hp].
    rewrite Hm. simpl. apply andb_true_iff. split.
    + apply (protects_downward _ _ _ _ _ r' r Hp Hrin Hle).
    + destruct (cord_receptacles x); [| reflexivity].
      apply N.leb_le in Hc. apply N.leb_le. unfold Current.amperes in *. lia.
  - (* no column under r' *)
    unfold Conditions.termination_ampacity in Hm. rewrite Hnone in Hm.
    discriminate.
  - (* 60 C under r, 75 C under r' *)
    unfold Conditions.ampacity, Conditions.termination_ampacity in *.
    rewrite H60. rewrite H75 in Hm.
    destruct (table60_large (Conditions.material (conditions x)) s Hs)
      as [t60 [Ht60 Ht60b]].
    rewrite Ht60. cbn [option_map].
    destruct (Ampacity.table (Conditions.material (conditions x)) C75 s)
      as [t75 |]; [| simpl in Hm; discriminate Hm].
    cbn [option_map] in Hm.
    destruct (Conditions.corrected_adjusted (conditions x) s) as [ca |];
      [| simpl in Hm; discriminate Hm].
    cbn [option_map] in *.
    apply andb_true_iff in Hm as [Hm Hc]. apply andb_true_iff in Hm as [Hm Hp].
    apply andb_true_iff in Hm as [_ Hb]. apply N.leb_le in Hb.
    pose proof (load_le_125 x) as H125.
    (* the device current is at most the 60 C ampacity *)
    assert (Hrt : Current.amperes r <= Current.amperes t60)
      by (unfold Current.amperes; lia).
    (* and at most the corrected and adjusted ampacity of the sets *)
    assert (Hrca : Current.amperes r <= sets x * ca).
    { destruct (N.leb_spec (Current.amperes r')
                           (sets x * N.min ca (Current.amperes t75)))
        as [Hfit | Hover].
      - assert (Current.amperes r <= Current.amperes r')
          by (unfold Current.amperes; lia).
        assert (sets x * N.min ca (Current.amperes t75) <= sets x * ca)
          by (apply N.mul_le_mono_l; lia).
        lia.
      - destruct (next_size_up _ _ _ _ _ _ Hp Hover) as [_ [_ [_ Hat]]].
        destruct (at_least_spec _ _ _ Hat) as [_ [_ Hmin]].
        destruct (N.leb_spec (sets x * N.min ca (Current.amperes t75))
                             (Current.amperes r)) as [Hge | Hlt].
        + pose proof (Hmin r Hrin Hge). lia.
        + assert (sets x * N.min ca (Current.amperes t75) <= sets x * ca)
            by (apply N.mul_le_mono_l; lia).
          lia. }
    assert (Hmin :
      Current.amperes r <= sets x * N.min ca (Current.amperes t60)).
    { rewrite <- N.mul_min_distr_l. apply N.min_glb; [exact Hrca |].
      apply N.le_trans with (Current.amperes t60); [exact Hrt |].
      rewrite <- (N.mul_1_l (Current.amperes t60)) at 1.
      apply N.mul_le_mono_r. exact Hn. }
    apply andb_true_iff; split;
      [apply andb_true_iff; split; [apply andb_true_iff; split |] |].
    + apply N.leb_le.
      apply N.le_trans with (100 * Current.amperes r); [exact Hrl |].
      apply N.mul_le_mono_l.
      apply N.le_trans with (Current.amperes t60); [exact Hrt |].
      rewrite <- (N.mul_1_l (Current.amperes t60)) at 1.
      apply N.mul_le_mono_r. exact Hn.
    + apply N.leb_le. rewrite <- N.mul_min_distr_l. apply N.min_glb.
      * apply N.le_trans with (sets x * N.min ca (Current.amperes t75));
          [exact Hb |].
        apply N.mul_le_mono_l. lia.
      * assert (load x <= Current.amperes r) by lia.
        apply N.le_trans with (Current.amperes t60); [lia |].
        rewrite <- (N.mul_1_l (Current.amperes t60)) at 1.
        apply N.mul_le_mono_r. exact Hn.
    + unfold protects. rewrite (proj2 (is_rating_spec _ _) Hrin).
      rewrite small_limit_none by exact Hs. simpl.
      apply N.leb_le in Hmin. rewrite Hmin. reflexivity.
    + destruct (cord_receptacles x); [apply N.leb_le, Hmin | reflexivity].
Qed.

Lemma ratings_bounded : forall d r, In r (ratings d) -> r <= 6000.
Proof.
  intros d r H.
  assert (Hb : forallb (fun r => r <=? 6000) (ratings d) = true)
    by (destruct d; vm_compute; reflexivity).
  rewrite forallb_forall in Hb. apply N.leb_le, Hb, H.
Qed.

Lemma rating_for_spec : forall x s r, rating_for x s = Some r ->
  rating_ok x r = true /\ conductor_ok x r s = true /\
  forall r', rating_ok x r' = true -> conductor_ok x r' s = true -> r <= r'.
Proof.
  intros x s r H. unfold rating_for in H.
  pose proof (find_some _ _ H) as [_ Hok].
  apply andb_true_iff in Hok as [Hr Hc].
  split; [exact Hr | split; [exact Hc |]].
  intros r' Hr' Hc'.
  assert (Hb : rating_ok x r' && conductor_ok x r' s = true)
    by (rewrite Hr', Hc'; reflexivity).
  destruct (ListHelpers.find_least _ _ _ (ratings_sorted (device x)) r H r'
              (rating_ok_in x r' Hr') Hb) as [-> | Hlt]; [lia |].
  apply N.ltb_lt in Hlt. lia.
Qed.

Lemma admissible_of : forall x r s,
  rating_ok x r = true -> conductor_ok x r s = true -> admissible x s = true.
Proof.
  intros x r s Hr Hc. unfold admissible, rating_for.
  destruct (find (fun r => rating_ok x r && conductor_ok x r s)
              (ratings (device x))) eqn:E; [reflexivity |].
  pose proof (find_none _ _ E r (rating_ok_in x r Hr)) as Hf. cbn beta in Hf.
  rewrite Hr, Hc in Hf. discriminate.
Qed.

Lemma design_parts : forall x d, design x = Some d ->
  find (admissible x) Size.all = Some (d_size d) /\
  rating_for x (d_size d) = Some (d_rating d) /\
  Grounding.egc_size (material x) (d_rating d) (d_size d) = Some (d_egc d).
Proof.
  intros x d H. unfold design in H.
  destruct (find (admissible x) Size.all) as [s |] eqn:Es; [| discriminate].
  destruct (rating_for x s) as [r |] eqn:Er; [| discriminate].
  destruct (Grounding.egc_size (material x) r s) as [g |] eqn:Eg;
    [| discriminate].
  injection H as <-. simpl. auto.
Qed.

Theorem design_sound : forall x d, design x = Some d -> complies x d.
Proof.
  intros x d H. apply design_parts in H as [_ [Hr Hg]].
  apply rating_for_spec in Hr as [Hr [Hc _]].
  apply Grounding.egc_size_least in Hg as [Hg _].
  unfold complies. auto.
Qed.

(** No compliant design, whatever its rating, has a smaller conductor. *)
Theorem design_least_size : forall x d, design x = Some d ->
  forall d', complies x d' ->
  (Size.rank (d_size d) <= Size.rank (d_size d'))%nat.
Proof.
  intros x d H d' [Hr' [Hc' _]]. apply design_parts in H as [Hs _].
  apply (Size.find_smallest _ _ Hs).
  apply (admissible_of x (d_rating d')); assumption.
Qed.

(** Among the ratings admitting its conductor, the design takes the least. *)
Theorem design_least_rating_for_size : forall x d, design x = Some d ->
  forall r, rating_ok x r = true -> conductor_ok x r (d_size d) = true ->
  d_rating d <= r.
Proof.
  intros x d H r Hr Hc. apply design_parts in H as [_ [Hd _]].
  apply rating_for_spec in Hd as [_ [_ Hmin]]. apply Hmin; assumption.
Qed.

Theorem design_least_egc : forall x d, design x = Some d ->
  forall g, Grounding.egc_ok (material x) (d_rating d) (d_size d) g = true ->
  (Size.rank (d_egc d) <= Size.rank g)%nat.
Proof.
  intros x d H g Hg. apply design_parts in H as [_ [_ He]].
  apply Grounding.egc_size_least in He as [_ Hmin]. apply Hmin, Hg.
Qed.

(** Where [design] returns nothing, no design complies. *)
Theorem design_complete : forall x, design x = None -> forall d, ~ complies x d.
Proof.
  intros x H d [Hr' [Hc' _]]. unfold design in H.
  destruct (find (admissible x) Size.all) as [s |] eqn:Es.
  - destruct (rating_for x s) as [r |] eqn:Er.
    + apply rating_for_spec in Er as [Hr _].
      pose proof (ratings_bounded _ _ (rating_ok_in x r Hr)) as Hb.
      destruct (Grounding.egc_size_exists (material x) r s Hb) as [g Hg].
      rewrite Hg in H. discriminate.
    + apply find_some in Es as [_ Es]. unfold admissible in Es.
      rewrite Er in Es. discriminate.
  - pose proof (find_none _ _ Es (d_size d) (Size.all_complete _)) as Hf.
    rewrite (admissible_of x (d_rating d) (d_size d) Hr' Hc') in Hf.
    discriminate.
Qed.

(** For branch circuits and feeders the design's rating is the least the
    load admits. *)
Theorem design_least_rating : forall x d,
  (forall st, kind x <> Service st) -> design x = Some d ->
  forall r, rating_ok x r = true -> d_rating d <= r.
Proof.
  intros x d Hk H r Hr.
  destruct (find (rating_ok x) (ratings (device x))) as [r0 |] eqn:E0.
  2: { pose proof (find_none _ _ E0 r (rating_ok_in x r Hr)). congruence. }
  pose proof (rating_least x r0 E0 r Hr) as H0r.
  pose proof (find_some _ _ E0) as [Hin0 Hr0].
  pose proof (design_sound x d H) as [Hrd [Hcd _]].
  pose proof (rating_least x r0 E0 _ Hrd) as H0d.
  assert (Hl0 : load_125 x <= 100 * Current.amperes r0).
  { unfold rating_ok in Hr0. apply andb_true_iff in Hr0 as [_ Hr0].
    destruct (kind x) as [| | st] eqn:K.
    - apply N.leb_le, Hr0.
    - apply N.leb_le, Hr0.
    - exfalso. exact (Hk st eq_refl). }
  pose proof (conductor_ok_downward x r0 (d_rating d) (d_size d) Hin0 Hl0
                (rating_ok_in x _ Hrd) H0d Hcd) as Hc0.
  pose proof (design_least_rating_for_size x d H r0 Hr0 Hc0). lia.
Qed.

End Circuit.

(******************************************************************************)
(*                                                                            *)
(*                    SECTION 11: DWELLING SERVICES AND FEEDERS               *)
(*                                                                            *)
(*  310.15(B)(7): a 120/240-volt single-phase service or feeder rated 100     *)
(*  through 400 amperes that carries the whole load of a dwelling unit may    *)
(*  have conductors of 83 percent of its rating. At 75 C the rule gives the   *)
(*  sizes listed below, each at least one size smaller than full sizing.      *)
(*                                                                            *)
(******************************************************************************)

Module Dwelling.
Local Open Scope N_scope.
Import Size Material Temp.

Definition eligible (r : N) : bool := (100 <=? r) && (r <=? 400).

(** The smallest size whose ampacity in column [c] is at least [pct]
    percent of [r] amperes. *)
Definition size_at (pct : N) (m : Material.t) (c : Temp.t) (r : N)
    : option Size.t :=
  find (fun s => match Ampacity.table m c s with
                 | Some a => pct * r <=? 100 * a
                 | None => false
                 end) Size.all.

Definition size_83 := size_at 83.
Definition size_100 := size_at 100.

(** The standard ratings of 240.6(A) from 100 to 400 amperes, to which
    310.15(B)(7) applies by its first informational note. *)
Definition ratings : list N := filter eligible Overcurrent.standard.

Theorem ratings_value :
  ratings = [100; 110; 125; 150; 175; 200; 225; 250; 300; 350; 400].
Proof. reflexivity. Qed.

Theorem sizes_75C :
  map (fun r => (r, size_83 Copper C75 r, size_83 Aluminum C75 r)) ratings =
  [ (100, Some AWG4, Some AWG2); (110, Some AWG3, Some AWG1);
    (125, Some AWG2, Some AWG1_0); (150, Some AWG1, Some AWG2_0);
    (175, Some AWG1_0, Some AWG3_0); (200, Some AWG2_0, Some AWG4_0);
    (225, Some AWG3_0, Some KC250); (250, Some AWG4_0, Some KC300);
    (300, Some KC250, Some KC350); (350, Some KC350, Some KC500);
    (400, Some KC400, Some KC600) ].
Proof. vm_compute. reflexivity. Qed.

(** At every eligible rating the 83 percent rule saves at least one size in
    either material. *)
Theorem saves_a_size : forall r m, In r ratings ->
  exists s83 s100, size_83 m C75 r = Some s83 /\ size_100 m C75 r = Some s100 /\
  (Size.rank s83 < Size.rank s100)%nat.
Proof.
  intros r m Hr.
  assert (H : forallb (fun r => forallb (fun m =>
      match size_83 m C75 r, size_100 m C75 r with
      | Some a, Some b => Nat.ltb (Size.rank a) (Size.rank b)
      | _, _ => false
      end) Material.all) ratings = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H r Hr).
  rewrite forallb_forall in H. specialize (H m (Material.all_complete m)).
  destruct (size_83 m C75 r) as [a |], (size_100 m C75 r) as [b |];
    try discriminate.
  exists a, b. repeat split. apply Nat.ltb_lt, H.
Qed.

(** With terminations at 60 C, as 110.14(C)(1)(a) assigns to a circuit of
    100 amperes on equipment not listed otherwise, the 100 ampere copper
    service takes 3 AWG. *)
Theorem hundred_amperes_60C : size_83 Copper C60 100 = Some AWG3.
Proof. reflexivity. Qed.

End Dwelling.

(******************************************************************************)
(*                                                                            *)
(*                    SECTION 12: RACEWAY FILL                                *)
(*                                                                            *)
(*  Chapter 9 Table 1 with Notes 4 and 7, the inch-pound columns of Table 4   *)
(*  for eight raceways, Table 5 for four insulation groups and Table 8 for    *)
(*  bare conductors, and 376.22(A) and 366.22 for wireways and gutters.       *)
(*  Each percentage column of Table 4 is its percentage of the total area,    *)
(*  both rounded to thousandths. Computed from the total area, Note 7 gives   *)
(*  every count of Informative Annex C Table C.1 for THHN in EMT; from the    *)
(*  rounded 40 percent column one count differs. Adding a conductor can turn  *)
(*  a fill that fails into one that passes.                                   *)
(*                                                                            *)
(******************************************************************************)

Module Raceway.
Local Open Scope N_scope.

Inductive Kind : Set := EMT | ENT | FMC | IMC | LFMC | RMC | PVC80 | PVC40.

Definition kinds : list Kind := [EMT; ENT; FMC; IMC; LFMC; RMC; PVC80; PVC40].

Lemma kinds_complete : forall k, In k kinds.
Proof. destruct k; simpl; tauto. Qed.

Inductive Trade : Set :=
  | T3_8 | T1_2 | T3_4 | T1 | T1_1_4 | T1_1_2 | T2 | T2_1_2 | T3 | T3_1_2
  | T4 | T5 | T6.

Definition trades : list Trade :=
  [T3_8; T1_2; T3_4; T1; T1_1_4; T1_1_2; T2; T2_1_2; T3; T3_1_2; T4; T5; T6].

Lemma trades_complete : forall t, In t trades.
Proof. destruct t; simpl; tauto. Qed.

Definition trade_rank (t : Trade) : nat :=
  match t with
  | T3_8 => 0 | T1_2 => 1 | T3_4 => 2 | T1 => 3 | T1_1_4 => 4 | T1_1_2 => 5
  | T2 => 6 | T2_1_2 => 7 | T3 => 8 | T3_1_2 => 9 | T4 => 10 | T5 => 11
  | T6 => 12
  end.

(** A row of Table 4 in thousandths of a square inch: over 2 wires (40
    percent), 60 percent, 1 wire (53 percent), 2 wires (31 percent), and
    the total area. *)
Record Row : Set := row { over2 : N; sixty : N; one : N; two : N; total : N }.

(** Table 4: Article 358 EMT, 362 ENT, 348 FMC, 342 IMC, 350 LFMC, 344 RMC,
    352 PVC Schedule 80, and 352 and 353 PVC Schedule 40 and HDPE. *)
Definition table4 (k : Kind) (t : Trade) : option Row :=
  match k, t with
  | EMT, T1_2 => Some (row 122 182 161 94 304)
  | EMT, T3_4 => Some (row 213 320 283 165 533)
  | EMT, T1 => Some (row 346 519 458 268 864)
  | EMT, T1_1_4 => Some (row 598 897 793 464 1496)
  | EMT, T1_1_2 => Some (row 814 1221 1079 631 2036)
  | EMT, T2 => Some (row 1342 2013 1778 1040 3356)
  | EMT, T2_1_2 => Some (row 2343 3515 3105 1816 5858)
  | EMT, T3 => Some (row 3538 5307 4688 2742 8846)
  | EMT, T3_1_2 => Some (row 4618 6927 6119 3579 11545)
  | EMT, T4 => Some (row 5901 8852 7819 4573 14753)
  | ENT, T1_2 => Some (row 114 171 151 88 285)
  | ENT, T3_4 => Some (row 203 305 269 157 508)
  | ENT, T1 => Some (row 333 499 441 258 832)
  | ENT, T1_1_4 => Some (row 581 872 770 450 1453)
  | ENT, T1_1_2 => Some (row 794 1191 1052 616 1986)
  | ENT, T2 => Some (row 1316 1975 1744 1020 3291)
  | FMC, T3_8 => Some (row 46 69 61 36 116)
  | FMC, T1_2 => Some (row 127 190 168 98 317)
  | FMC, T3_4 => Some (row 213 320 283 165 533)
  | FMC, T1 => Some (row 327 490 433 253 817)
  | FMC, T1_1_4 => Some (row 511 766 677 396 1277)
  | FMC, T1_1_2 => Some (row 743 1115 985 576 1858)
  | FMC, T2 => Some (row 1307 1961 1732 1013 3269)
  | FMC, T2_1_2 => Some (row 1963 2945 2602 1522 4909)
  | FMC, T3 => Some (row 2827 4241 3746 2191 7069)
  | FMC, T3_1_2 => Some (row 3848 5773 5099 2983 9621)
  | FMC, T4 => Some (row 5027 7540 6660 3896 12566)
  | IMC, T1_2 => Some (row 137 205 181 106 342)
  | IMC, T3_4 => Some (row 235 352 311 182 586)
  | IMC, T1 => Some (row 384 575 508 297 959)
  | IMC, T1_1_4 => Some (row 659 988 873 510 1647)
  | IMC, T1_1_2 => Some (row 890 1335 1179 690 2225)
  | IMC, T2 => Some (row 1452 2178 1924 1125 3630)
  | IMC, T2_1_2 => Some (row 2054 3081 2722 1592 5135)
  | IMC, T3 => Some (row 3169 4753 4199 2456 7922)
  | IMC, T3_1_2 => Some (row 4234 6351 5610 3281 10584)
  | IMC, T4 => Some (row 5452 8179 7224 4226 13631)
  | LFMC, T3_8 => Some (row 77 115 102 59 192)
  | LFMC, T1_2 => Some (row 125 188 166 97 314)
  | LFMC, T3_4 => Some (row 216 325 287 168 541)
  | LFMC, T1 => Some (row 349 524 462 270 873)
  | LFMC, T1_1_4 => Some (row 611 917 810 474 1528)
  | LFMC, T1_1_2 => Some (row 792 1188 1050 614 1981)
  | LFMC, T2 => Some (row 1298 1948 1720 1006 3246)
  | LFMC, T2_1_2 => Some (row 1953 2929 2587 1513 4881)
  | LFMC, T3 => Some (row 2990 4485 3962 2317 7475)
  | LFMC, T3_1_2 => Some (row 3893 5839 5158 3017 9731)
  | LFMC, T4 => Some (row 5077 7615 6727 3935 12692)
  | RMC, T1_2 => Some (row 125 188 166 97 314)
  | RMC, T3_4 => Some (row 220 329 291 170 549)
  | RMC, T1 => Some (row 355 532 470 275 887)
  | RMC, T1_1_4 => Some (row 610 916 809 473 1526)
  | RMC, T1_1_2 => Some (row 829 1243 1098 642 2071)
  | RMC, T2 => Some (row 1363 2045 1806 1056 3408)
  | RMC, T2_1_2 => Some (row 1946 2919 2579 1508 4866)
  | RMC, T3 => Some (row 3000 4499 3974 2325 7499)
  | RMC, T3_1_2 => Some (row 4004 6006 5305 3103 10010)
  | RMC, T4 => Some (row 5153 7729 6828 3994 12882)
  | RMC, T5 => Some (row 8085 12127 10713 6266 20212)
  | RMC, T6 => Some (row 11663 17495 15454 9039 29158)
  | PVC80, T1_2 => Some (row 87 130 115 67 217)
  | PVC80, T3_4 => Some (row 164 246 217 127 409)
  | PVC80, T1 => Some (row 275 413 365 213 688)
  | PVC80, T1_1_4 => Some (row 495 742 656 383 1237)
  | PVC80, T1_1_2 => Some (row 684 1027 907 530 1711)
  | PVC80, T2 => Some (row 1150 1725 1523 891 2874)
  | PVC80, T2_1_2 => Some (row 1647 2471 2183 1277 4119)
  | PVC80, T3 => Some (row 2577 3865 3414 1997 6442)
  | PVC80, T3_1_2 => Some (row 3475 5213 4605 2693 8688)
  | PVC80, T4 => Some (row 4503 6755 5967 3490 11258)
  | PVC80, T5 => Some (row 7142 10713 9463 5535 17855)
  | PVC80, T6 => Some (row 10239 15359 13567 7935 25598)
  | PVC40, T1_2 => Some (row 114 171 151 88 285)
  | PVC40, T3_4 => Some (row 203 305 269 157 508)
  | PVC40, T1 => Some (row 333 499 441 258 832)
  | PVC40, T1_1_4 => Some (row 581 872 770 450 1453)
  | PVC40, T1_1_2 => Some (row 794 1191 1052 616 1986)
  | PVC40, T2 => Some (row 1316 1975 1744 1020 3291)
  | PVC40, T2_1_2 => Some (row 1878 2817 2488 1455 4695)
  | PVC40, T3 => Some (row 2907 4361 3852 2253 7268)
  | PVC40, T3_1_2 => Some (row 3895 5842 5161 3018 9737)
  | PVC40, T4 => Some (row 5022 7532 6654 3892 12554)
  | PVC40, T5 => Some (row 7904 11856 10473 6126 19761)
  | PVC40, T6 => Some (row 11427 17140 15141 8856 28567)
  | _, _ => None
  end.

(** A column [c] for percentage [p] of the total [t], both rounded to
    thousandths: |200 c - 2 p t| <= 100 + p. *)
Definition rounds_to (p c t : N) : bool :=
  (200 * c <=? 2 * p * t + 100 + p) && (2 * p * t <=? 200 * c + 100 + p).

Definition row_consistent (r : Row) : bool :=
  rounds_to 40 (over2 r) (total r) && rounds_to 60 (sixty r) (total r) &&
  rounds_to 53 (one r) (total r) && rounds_to 31 (two r) (total r).

Definition check (p : Kind -> Trade -> bool) : bool :=
  forallb (fun k => forallb (p k) trades) kinds.

Lemma check_spec : forall p, check p = true -> forall k t, p k t = true.
Proof.
  intros p H k t. unfold check in H. rewrite forallb_forall in H.
  specialize (H k (kinds_complete k)). rewrite forallb_forall in H.
  apply H, trades_complete.
Qed.

Theorem table4_columns : forall k t r,
  table4 k t = Some r -> row_consistent r = true.
Proof.
  intros k t r Hr.
  assert (H : check (fun k t => match table4 k t with
                                | Some r => row_consistent r
                                | None => true
                                end) = true) by (vm_compute; reflexivity).
  pose proof (check_spec _ H k t) as Hp. cbn beta in Hp.
  rewrite Hr in Hp. exact Hp.
Qed.

Theorem table4_increasing : forall k t1 t2 r1 r2,
  (trade_rank t1 < trade_rank t2)%nat ->
  table4 k t1 = Some r1 -> table4 k t2 = Some r2 -> total r1 < total r2.
Proof.
  intros k t1 t2 r1 r2 Ht H1 H2.
  assert (H : check (fun k t1 => forallb (fun t2 =>
      negb (Nat.ltb (trade_rank t1) (trade_rank t2)) ||
      match table4 k t1, table4 k t2 with
      | Some r1, Some r2 => total r1 <? total r2
      | _, _ => true
      end) trades) = true) by (vm_compute; reflexivity).
  pose proof (check_spec _ H k t1) as Hp. cbn beta in Hp.
  rewrite forallb_forall in Hp. specialize (Hp t2 (trades_complete t2)).
  apply Nat.ltb_lt in Ht. rewrite Ht, H1, H2 in Hp. simpl in Hp.
  apply N.ltb_lt, Hp.
Qed.

(** Conductor groups of Table 5, and bare conductors of Table 8. RHH, RHW and
    RHW-2 take the dimensions with an outer covering. *)
Inductive Group : Set :=
  | THHN_THWN | XHHW_XHH | TW_THW | RHH_RHW | BareStranded | BareSolid.

Definition group_of (i : Insulation.t) : option Group :=
  match i with
  | Insulation.THHN | Insulation.THWN | Insulation.THWN_2 => Some THHN_THWN
  | Insulation.XHHW | Insulation.XHHW_2 | Insulation.XHH => Some XHHW_XHH
  | Insulation.TW | Insulation.THW | Insulation.THHW | Insulation.THW_2 =>
      Some TW_THW
  | Insulation.RHH | Insulation.RHW | Insulation.RHW_2 => Some RHH_RHW
  | Insulation.UF | Insulation.USE | Insulation.USE_2 => None
  end.

(** Approximate area in ten-thousandths of a square inch. *)
Definition area (g : Group) (s : Size.t) : option N :=
  match g, s with
  | THHN_THWN, Size.AWG14 => Some 97 | THHN_THWN, Size.AWG12 => Some 133
  | THHN_THWN, Size.AWG10 => Some 211 | THHN_THWN, Size.AWG8 => Some 366
  | THHN_THWN, Size.AWG6 => Some 507 | THHN_THWN, Size.AWG4 => Some 824
  | THHN_THWN, Size.AWG3 => Some 973 | THHN_THWN, Size.AWG2 => Some 1158
  | THHN_THWN, Size.AWG1 => Some 1562 | THHN_THWN, Size.AWG1_0 => Some 1855
  | THHN_THWN, Size.AWG2_0 => Some 2223 | THHN_THWN, Size.AWG3_0 => Some 2679
  | THHN_THWN, Size.AWG4_0 => Some 3237 | THHN_THWN, Size.KC250 => Some 3970
  | THHN_THWN, Size.KC300 => Some 4608 | THHN_THWN, Size.KC350 => Some 5242
  | THHN_THWN, Size.KC400 => Some 5863 | THHN_THWN, Size.KC500 => Some 7073
  | THHN_THWN, Size.KC600 => Some 8676 | THHN_THWN, Size.KC700 => Some 9887
  | THHN_THWN, Size.KC750 => Some 10496 | THHN_THWN, Size.KC800 => Some 11085
  | THHN_THWN, Size.KC900 => Some 12311 | THHN_THWN, Size.KC1000 => Some 13478
  | XHHW_XHH, Size.AWG14 => Some 139 | XHHW_XHH, Size.AWG12 => Some 181
  | XHHW_XHH, Size.AWG10 => Some 243 | XHHW_XHH, Size.AWG8 => Some 437
  | XHHW_XHH, Size.AWG6 => Some 590 | XHHW_XHH, Size.AWG4 => Some 814
  | XHHW_XHH, Size.AWG3 => Some 962 | XHHW_XHH, Size.AWG2 => Some 1146
  | XHHW_XHH, Size.AWG1 => Some 1534 | XHHW_XHH, Size.AWG1_0 => Some 1825
  | XHHW_XHH, Size.AWG2_0 => Some 2190 | XHHW_XHH, Size.AWG3_0 => Some 2642
  | XHHW_XHH, Size.AWG4_0 => Some 3197 | XHHW_XHH, Size.KC250 => Some 3904
  | XHHW_XHH, Size.KC300 => Some 4536 | XHHW_XHH, Size.KC350 => Some 5166
  | XHHW_XHH, Size.KC400 => Some 5782 | XHHW_XHH, Size.KC500 => Some 6984
  | XHHW_XHH, Size.KC600 => Some 8709 | XHHW_XHH, Size.KC700 => Some 9923
  | XHHW_XHH, Size.KC750 => Some 10532 | XHHW_XHH, Size.KC800 => Some 11122
  | XHHW_XHH, Size.KC900 => Some 12351 | XHHW_XHH, Size.KC1000 => Some 13519
  | XHHW_XHH, Size.KC1250 => Some 17180 | XHHW_XHH, Size.KC1500 => Some 20156
  | XHHW_XHH, Size.KC1750 => Some 23127 | XHHW_XHH, Size.KC2000 => Some 26073
  | TW_THW, Size.AWG14 => Some 139 | TW_THW, Size.AWG12 => Some 181
  | TW_THW, Size.AWG10 => Some 243 | TW_THW, Size.AWG8 => Some 437
  | TW_THW, Size.AWG6 => Some 726 | TW_THW, Size.AWG4 => Some 973
  | TW_THW, Size.AWG3 => Some 1134 | TW_THW, Size.AWG2 => Some 1333
  | TW_THW, Size.AWG1 => Some 1901 | TW_THW, Size.AWG1_0 => Some 2223
  | TW_THW, Size.AWG2_0 => Some 2624 | TW_THW, Size.AWG3_0 => Some 3117
  | TW_THW, Size.AWG4_0 => Some 3718 | TW_THW, Size.KC250 => Some 4596
  | TW_THW, Size.KC300 => Some 5281 | TW_THW, Size.KC350 => Some 5958
  | TW_THW, Size.KC400 => Some 6619 | TW_THW, Size.KC500 => Some 7901
  | TW_THW, Size.KC600 => Some 9729 | TW_THW, Size.KC700 => Some 11010
  | TW_THW, Size.KC750 => Some 11652 | TW_THW, Size.KC800 => Some 12272
  | TW_THW, Size.KC900 => Some 13561 | TW_THW, Size.KC1000 => Some 14784
  | TW_THW, Size.KC1250 => Some 18602 | TW_THW, Size.KC1500 => Some 21695
  | TW_THW, Size.KC1750 => Some 24773 | TW_THW, Size.KC2000 => Some 27818
  | RHH_RHW, Size.AWG14 => Some 293 | RHH_RHW, Size.AWG12 => Some 353
  | RHH_RHW, Size.AWG10 => Some 437 | RHH_RHW, Size.AWG8 => Some 835
  | RHH_RHW, Size.AWG6 => Some 1041 | RHH_RHW, Size.AWG4 => Some 1333
  | RHH_RHW, Size.AWG3 => Some 1521 | RHH_RHW, Size.AWG2 => Some 1750
  | RHH_RHW, Size.AWG1 => Some 2660 | RHH_RHW, Size.AWG1_0 => Some 3039
  | RHH_RHW, Size.AWG2_0 => Some 3505 | RHH_RHW, Size.AWG3_0 => Some 4072
  | RHH_RHW, Size.AWG4_0 => Some 4754 | RHH_RHW, Size.KC250 => Some 6291
  | RHH_RHW, Size.KC300 => Some 7088 | RHH_RHW, Size.KC350 => Some 7870
  | RHH_RHW, Size.KC400 => Some 8626 | RHH_RHW, Size.KC500 => Some 10082
  | RHH_RHW, Size.KC600 => Some 12135 | RHH_RHW, Size.KC700 => Some 13561
  | RHH_RHW, Size.KC750 => Some 14272 | RHH_RHW, Size.KC800 => Some 14957
  | RHH_RHW, Size.KC900 => Some 16377 | RHH_RHW, Size.KC1000 => Some 17719
  | RHH_RHW, Size.KC1250 => Some 23479 | RHH_RHW, Size.KC1500 => Some 26938
  | RHH_RHW, Size.KC1750 => Some 30357 | RHH_RHW, Size.KC2000 => Some 33719
  | BareStranded, Size.AWG18 => Some 20 | BareStranded, Size.AWG16 => Some 30
  | BareStranded, Size.AWG14 => Some 40 | BareStranded, Size.AWG12 => Some 60
  | BareStranded, Size.AWG10 => Some 110 | BareStranded, Size.AWG8 => Some 170
  | BareStranded, Size.AWG6 => Some 270 | BareStranded, Size.AWG4 => Some 420
  | BareStranded, Size.AWG3 => Some 530 | BareStranded, Size.AWG2 => Some 670
  | BareStranded, Size.AWG1 => Some 870
  | BareStranded, Size.AWG1_0 => Some 1090
  | BareStranded, Size.AWG2_0 => Some 1370
  | BareStranded, Size.AWG3_0 => Some 1730
  | BareStranded, Size.AWG4_0 => Some 2190
  | BareStranded, Size.KC250 => Some 2600
  | BareStranded, Size.KC300 => Some 3120
  | BareStranded, Size.KC350 => Some 3640
  | BareStranded, Size.KC400 => Some 4160
  | BareStranded, Size.KC500 => Some 5190
  | BareStranded, Size.KC600 => Some 6260
  | BareStranded, Size.KC700 => Some 7300
  | BareStranded, Size.KC750 => Some 7820
  | BareStranded, Size.KC800 => Some 8340
  | BareStranded, Size.KC900 => Some 9400
  | BareStranded, Size.KC1000 => Some 10420
  | BareStranded, Size.KC1250 => Some 13050
  | BareStranded, Size.KC1500 => Some 15660
  | BareStranded, Size.KC1750 => Some 18290
  | BareStranded, Size.KC2000 => Some 20920
  | BareSolid, Size.AWG18 => Some 10 | BareSolid, Size.AWG16 => Some 20
  | BareSolid, Size.AWG14 => Some 30 | BareSolid, Size.AWG12 => Some 50
  | BareSolid, Size.AWG10 => Some 80 | BareSolid, Size.AWG8 => Some 130
  | _, _ => None
  end.

Definition groups : list Group :=
  [THHN_THWN; XHHW_XHH; TW_THW; RHH_RHW; BareStranded; BareSolid].

(** Areas increase with size in every group. *)
Theorem area_increasing : forall g a b x y,
  (Size.rank a < Size.rank b)%nat ->
  area g a = Some x -> area g b = Some y -> x < y.
Proof.
  intros g a b x y Hab Ha Hb.
  assert (H : forallb (fun g => Size.pairwise (fun a b =>
      negb (Nat.ltb (Size.rank a) (Size.rank b)) ||
      match area g a, area g b with
      | Some x, Some y => x <? y
      | _, _ => true
      end)) groups = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H.
  assert (Hg : In g groups) by (destruct g; simpl; tauto).
  pose proof (Size.pairwise_spec _ (H g Hg) a b) as Hp. cbn beta in Hp.
  apply Nat.ltb_lt in Hab. rewrite Hab, Ha, Hb in Hp. simpl in Hp.
  apply N.ltb_lt, Hp.
Qed.

(** Table 1: 53 percent for one conductor, 31 for two, 40 for more. *)
Definition percent (n : nat) : N :=
  match n with 1%nat => 53 | 2%nat => 31 | _ => 40 end.

Definition sum (cs : list N) : N := fold_right N.add 0 cs.

(** Note 7 applies to conductors all of one size, recognized here by equal
    areas. *)
Definition same_size (cs : list N) : bool :=
  match cs with
  | [] => true
  | c :: rest => forallb (N.eqb c) rest
  end.

(** Conductors of areas [cs] in a raceway of total area [t] (thousandths of
    a square inch), filled to [p] percent: one size fits while its number is
    at most the calculated number plus 0.2 (Note 7), so a calculated
    fraction of 0.8 or more admits the next conductor; mixed sizes fit while
    their total area is within [p] percent. *)
Definition fits_area (p t : N) (cs : list N) : bool :=
  match cs with
  | [] => true
  | c :: _ =>
      if same_size cs
      then 100 * N.of_nat (length cs) * c <=? 10 * p * t + 20 * c
      else 100 * sum cs <=? 10 * p * t
  end.

(** Note 4: a nipple of at most 600 mm (24 in.) between boxes, cabinets and
    similar enclosures may be filled to 60 percent. [nipple] is its length
    in micrometres. *)
Definition fits (k : Kind) (t : Trade) (nipple : option N) (cs : list N)
    : bool :=
  match table4 k t with
  | None => false
  | Some r =>
      let p := match nipple with
               | Some len =>
                   if Units.permitted_up_to Units.nipple_length len
                   then 60 else percent (length cs)
               | None => percent (length cs)
               end in
      fits_area p (total r) cs
  end.

(** Note 7: the largest number of conductors of area [c] the raceway takes,
    outside nipples. *)
Definition max_same (k : Kind) (t : Trade) (c : N) : option N :=
  match table4 k t with
  | None => None
  | Some r =>
      let n40 := (10 * 40 * total r + 20 * c) / (100 * c) in
      if 3 <=? n40 then Some n40
      else if 100 * 2 * c <=? 10 * 31 * total r + 20 * c then Some 2
      else if 100 * c <=? 10 * 53 * total r + 20 * c then Some 1
      else Some 0
  end.

Lemma same_size_repeat : forall c n, same_size (repeat c n) = true.
Proof.
  intros c [|n]; [reflexivity |]. simpl. apply forallb_forall.
  intros x Hx. apply repeat_spec in Hx. subst. apply N.eqb_refl.
Qed.

Lemma fits_repeat : forall k t c n r, table4 k t = Some r -> (0 < n)%nat ->
  fits k t None (repeat c n) =
  (100 * N.of_nat n * c <=? 10 * percent n * total r + 20 * c).
Proof.
  intros k t c n r Hr Hn. unfold fits. rewrite Hr.
  destruct n as [|n]; [lia |]. unfold fits_area.
  rewrite <- (repeat_length c (S n)) at 1 2 3. simpl repeat at 1.
  rewrite same_size_repeat. rewrite repeat_length. reflexivity.
Qed.

(** [max_same] is the number of conductors that fit, and one more does not. *)
Theorem max_same_spec : forall k t c n, 0 < c -> max_same k t c = Some n ->
  fits k t None (repeat c (N.to_nat n)) = true /\
  forall m, (N.to_nat n < m)%nat -> fits k t None (repeat c m) = false.
Proof.
  intros k t c n Hc H. unfold max_same in H.
  destruct (table4 k t) as [r |] eqn:Hr; [| discriminate].
  assert (F1 : fits k t None (repeat c 1) =
               (100 * c <=? 10 * 53 * total r + 20 * c)).
  { rewrite (fits_repeat k t c 1 r Hr ltac:(lia)). reflexivity. }
  assert (F2 : fits k t None (repeat c 2) =
               (100 * 2 * c <=? 10 * 31 * total r + 20 * c)).
  { rewrite (fits_repeat k t c 2 r Hr ltac:(lia)). reflexivity. }
  set (A := 10 * 40 * total r + 20 * c) in *.
  set (n40 := A / (100 * c)) in *.
  assert (Hd : 100 * c <> 0) by lia.
  pose proof (N.Div0.mul_div_le A (100 * c)) as Hlo. fold n40 in Hlo.
  pose proof (N.mul_succ_div_gt A (100 * c) Hd) as Hhi. fold n40 in Hhi.
  (* for three or more conductors the condition is m <= n40 *)
  assert (F3 : forall m, (3 <= m)%nat ->
             fits k t None (repeat c m) = (N.of_nat m <=? n40)).
  { intros m Hm. rewrite (fits_repeat k t c m r Hr ltac:(lia)).
    assert (Hp : percent m = 40)
      by (destruct m as [|[|[|m]]]; [lia | lia | lia | reflexivity]).
    rewrite Hp. fold A.
    destruct (N.leb_spec (100 * N.of_nat m * c) A) as [Ha | Ha],
      (N.leb_spec (N.of_nat m) n40) as [Hb | Hb]; try reflexivity.
    - assert (100 * c * N.succ n40 <= 100 * c * N.of_nat m)
        by (apply N.mul_le_mono_l; lia).
      lia.
    - assert (100 * c * N.of_nat m <= 100 * c * n40)
        by (apply N.mul_le_mono_l; lia).
      lia. }
  assert (Hm3 : n40 < 3 -> forall m, (3 <= m)%nat ->
                fits k t None (repeat c m) = false).
  { intros H40 m Hm. rewrite F3 by exact Hm. apply N.leb_gt. lia. }
  destruct (N.leb_spec 3 n40) as [H40 | H40].
  - injection H as <-. split.
    + rewrite F3 by lia. apply N.leb_le. lia.
    + intros m Hm. rewrite F3 by lia. apply N.leb_gt. lia.
  - destruct (N.leb_spec (100 * 2 * c) (10 * 31 * total r + 20 * c))
      as [H2 | H2].
    + injection H as <-. split.
      * change (N.to_nat 2) with 2%nat. rewrite F2. reflexivity.
      * intros m Hm. apply (Hm3 H40). change (N.to_nat 2) with 2%nat in Hm. lia.
    + destruct (N.leb_spec (100 * c) (10 * 53 * total r + 20 * c)) as [H1 | H1].
      * injection H as <-. split.
        -- change (N.to_nat 1) with 1%nat. rewrite F1. reflexivity.
        -- intros m Hm. change (N.to_nat 1) with 1%nat in Hm.
           destruct (Nat.le_gt_cases 3 m); [apply (Hm3 H40); lia |].
           replace m with 2%nat by lia. rewrite F2. reflexivity.
      * injection H as <-. change (N.to_nat 0) with 0%nat. split.
        -- unfold fits. rewrite Hr. reflexivity.
        -- intros m Hm.
           destruct (Nat.le_gt_cases 3 m); [apply (Hm3 H40); lia |].
           destruct (Nat.eq_dec m 1) as [-> | Hm1].
           ++ rewrite F1. reflexivity.
           ++ replace m with 2%nat by lia. rewrite F2. reflexivity.
Qed.

(** Informative Annex C Table C.1: conductors of Types THHN, THWN and THWN-2
    in EMT of trade sizes 1/2 to 4. *)
Definition annex_c1_thhn (s : Size.t) : list N :=
  match s with
  | Size.AWG14 => [12; 22; 35; 61; 84; 138; 241; 364; 476; 608]
  | Size.AWG12 => [9; 16; 26; 45; 61; 101; 176; 266; 347; 443]
  | Size.AWG10 => [5; 10; 16; 28; 38; 63; 111; 167; 219; 279]
  | Size.AWG8 => [3; 6; 9; 16; 22; 36; 64; 96; 126; 161]
  | Size.AWG6 => [2; 4; 7; 12; 16; 26; 46; 69; 91; 116]
  | Size.AWG4 => [1; 2; 4; 7; 10; 16; 28; 43; 56; 71]
  | Size.AWG3 => [1; 1; 3; 6; 8; 13; 24; 36; 47; 60]
  | Size.AWG2 => [1; 1; 3; 5; 7; 11; 20; 30; 40; 51]
  | Size.AWG1 => [1; 1; 1; 4; 5; 8; 15; 22; 29; 37]
  | Size.AWG1_0 => [1; 1; 1; 3; 4; 7; 12; 19; 25; 32]
  | Size.AWG2_0 => [0; 1; 1; 2; 3; 6; 10; 16; 20; 26]
  | Size.AWG3_0 => [0; 1; 1; 1; 3; 5; 8; 13; 17; 22]
  | Size.AWG4_0 => [0; 1; 1; 1; 2; 4; 7; 11; 14; 18]
  | Size.KC250 => [0; 0; 1; 1; 1; 3; 6; 9; 11; 15]
  | Size.KC300 => [0; 0; 1; 1; 1; 3; 5; 7; 10; 13]
  | Size.KC350 => [0; 0; 1; 1; 1; 2; 4; 6; 9; 11]
  | Size.KC400 => [0; 0; 0; 1; 1; 1; 4; 6; 8; 10]
  | Size.KC500 => [0; 0; 0; 1; 1; 1; 3; 5; 6; 8]
  | Size.KC600 => [0; 0; 0; 1; 1; 1; 2; 4; 5; 7]
  | Size.KC700 => [0; 0; 0; 1; 1; 1; 2; 3; 4; 6]
  | Size.KC750 => [0; 0; 0; 0; 1; 1; 1; 3; 4; 5]
  | Size.KC800 => [0; 0; 0; 0; 1; 1; 1; 3; 4; 5]
  | Size.KC900 => [0; 0; 0; 0; 1; 1; 1; 3; 3; 4]
  | Size.KC1000 => [0; 0; 0; 0; 1; 1; 1; 2; 3; 4]
  | _ => []
  end.

Definition emt_trades : list Trade :=
  [T1_2; T3_4; T1; T1_1_4; T1_1_2; T2; T2_1_2; T3; T3_1_2; T4].

(** Every count of Annex C Table C.1 for THHN in EMT is the Note 7 count of
    Table 1 applied to the total area of Table 4 and the area of Table 5. *)
Theorem annex_c_emt_thhn : forall s a, area THHN_THWN s = Some a ->
  map (fun t => max_same EMT t a) emt_trades = map Some (annex_c1_thhn s).
Proof.
  intros s a H. destruct s; simpl in H; try discriminate;
    injection H as <-; vm_compute; reflexivity.
Qed.

(** With the rounded 40 percent column of Table 4 in place of 40 percent of
    the total, the count of 6 AWG THHN in trade size 1-1/4 EMT would be 11;
    Annex C gives 12. *)
Theorem rounded_column_count :
  (100 * 10 * 598 + 20 * 507) / (100 * 507) = 11 /\
  max_same EMT T1_1_4 507 = Some 12.
Proof. split; reflexivity. Qed.

(** Two 6 AWG conductors, THHN and XHHW, fail trade size 1/2 EMT at 31
    percent; with a 14 AWG THHN added they pass at 40 percent. *)
Theorem fill_not_monotone :
  fits EMT T1_2 None [507; 590] = false /\
  fits EMT T1_2 None [507; 590; 97] = true.
Proof. split; reflexivity. Qed.

(** 376.22(A) and 366.22: the conductors take at most 20 percent of the
    interior cross-sectional area, given in ten-thousandths of a square
    inch. *)
Definition wireway_fits (interior : N) (cs : list N) : bool :=
  5 * sum cs <=? interior.

End Raceway.

(******************************************************************************)
(*                                                                            *)
(*                    SECTION 13: BOX FILL                                    *)
(*                                                                            *)
(*  314.16 with Tables 314.16(A) and (B), in inch-pound and SI units. In      *)
(*  inch-pound units every count of Table 314.16(A) is the number of whole    *)
(*  allowances its volume holds, except five 8 AWG conductors for the         *)
(*  4 x 1-1/4 round or octagonal box, whose 12.5 cubic inches hold four, the  *)
(*  count given for the 3 x 2 x 2-1/2 device box of the same volume. In SI    *)
(*  units 28 counts exceed what the volume holds; by 90.9(D) the inch-pound   *)
(*  calculation suffices for every count but the one.                         *)
(*                                                                            *)
(******************************************************************************)

Module Box.
Local Open Scope N_scope.
Import Size.

Inductive System : Set := InchPound | SI.

Definition pick (u : System) (a b : N) : N :=
  match u with InchPound => a | SI => b end.

(** Table 314.16(B): free space for each conductor, in hundredths of a cubic
    inch or tenths of a cubic centimetre. *)
Definition allowance (u : System) (s : Size.t) : option N :=
  match s with
  | AWG18 => Some (pick u 150 246) | AWG16 => Some (pick u 175 287)
  | AWG14 => Some (pick u 200 328) | AWG12 => Some (pick u 225 369)
  | AWG10 => Some (pick u 250 410) | AWG8 => Some (pick u 300 492)
  | AWG6 => Some (pick u 500 819)
  | _ => None
  end.

(** How a conductor counts, 314.16(B)(1). *)
Inductive Entry : Set :=
  | Terminated
      (** originates outside the box and terminates or is spliced in it *)
  | PassThrough
      (** passes through without splice or termination *)
  | Loop (length : N)
      (** an unbroken loop or coil of the given length in micrometres *)
  | Internal
      (** no part leaves the box *)
  | CanopyExempt.
      (** an equipment grounding conductor, or one of not over four fixture
          wires smaller than 14 AWG, entering from a domed luminaire or
          similar canopy and terminating in the box *)

(** A loop at least twice the 150 mm (6 in.) of 300.14 counts twice. *)
Definition weight (e : Entry) : N :=
  match e with
  | Terminated | PassThrough => 1
  | Loop len => if Units.binds_from Units.loop_length len then 2 else 1
  | Internal | CanopyExempt => 0
  end.

Record Contents : Set := contents {
  conductors : list (Size.t * Entry);
  clamps : bool;
    (** one or more internal cable clamps, (B)(2) *)
  fitting_types : N;
    (** kinds of luminaire studs or hickeys present, (B)(3) *)
  yokes : list (Size.t * N);
    (** each yoke or strap: the largest conductor connected to its devices
        and the gangs it needs, (B)(4) *)
  egc : option Size.t;
    (** the largest equipment grounding conductor or bonding jumper, (B)(5) *)
  isolated_egc : option Size.t
    (** the largest of an additional set under 250.146(D), (B)(5) *)
}.

Definition larger (a b : Size.t) : Size.t :=
  if Nat.ltb (Size.rank a) (Size.rank b) then b else a.

(** The largest conductor present in the box. *)
Definition largest (c : Contents) : option Size.t :=
  let sizes := map fst (conductors c)
               ++ match egc c with Some g => [g] | None => [] end
               ++ match isolated_egc c with Some g => [g] | None => [] end in
  match sizes with
  | [] => None
  | s :: rest => Some (fold_right larger s rest)
  end.

Fixpoint sum_opt (xs : list (option N)) : option N :=
  match xs with
  | [] => Some 0
  | None :: _ => None
  | Some x :: rest => option_map (N.add x) (sum_opt rest)
  end.

(** The fill calculation of 314.16(B)(1) to (B)(5); [None] where a
    conductor has no allowance in Table 314.16(B). *)
Definition required (u : System) (c : Contents) : option N :=
  let big := match largest c with
             | Some s => allowance u s
             | None => Some 0
             end in
  sum_opt (
    map (fun '(s, e) => option_map (N.mul (weight e)) (allowance u s))
        (conductors c)
    ++ [ if clamps c then big else Some 0;
         if fitting_types c =? 0 then Some 0
         else option_map (N.mul (fitting_types c)) big ]
    ++ map (fun '(s, g) => option_map (N.mul (2 * g)) (allowance u s)) (yokes c)
    ++ [ match egc c with Some s => allowance u s | None => Some 0 end;
         match isolated_egc c with
         | Some s => allowance u s
         | None => Some 0
         end ]).

Definition fits (u : System) (volume : N) (c : Contents) : bool :=
  match required u c with Some v => v <=? volume | None => false end.

(** The standard metal boxes of Table 314.16(A). *)
Inductive Std : Set :=
  | Round4x1_1_4 | Round4x1_1_2 | Round4x2_1_8
  | Square4x1_1_4 | Square4x1_1_2 | Square4x2_1_8
  | Square4_11_16x1_1_4 | Square4_11_16x1_1_2 | Square4_11_16x2_1_8
  | Device3x2x1_1_2 | Device3x2x2 | Device3x2x2_1_4 | Device3x2x2_1_2
  | Device3x2x2_3_4 | Device3x2x3_1_2
  | Device4x2_1_8x1_1_2 | Device4x2_1_8x1_7_8 | Device4x2_1_8x2_1_8
  | Masonry3_3_4x2x2_1_2 | Masonry3_3_4x2x3_1_2
  | FSSingle | FDSingle | FSMultiple | FDMultiple.

Definition stds : list Std :=
  [Round4x1_1_4; Round4x1_1_2; Round4x2_1_8;
   Square4x1_1_4; Square4x1_1_2; Square4x2_1_8;
   Square4_11_16x1_1_4; Square4_11_16x1_1_2; Square4_11_16x2_1_8;
   Device3x2x1_1_2; Device3x2x2; Device3x2x2_1_4; Device3x2x2_1_2;
   Device3x2x2_3_4; Device3x2x3_1_2;
   Device4x2_1_8x1_1_2; Device4x2_1_8x1_7_8; Device4x2_1_8x2_1_8;
   Masonry3_3_4x2x2_1_2; Masonry3_3_4x2x3_1_2;
   FSSingle; FDSingle; FSMultiple; FDMultiple].

Lemma stds_complete : forall b, In b stds.
Proof. destruct b; simpl; tauto. Qed.

(** Minimum volume, hundredths of a cubic inch or tenths of a cubic
    centimetre. *)
Definition volume (u : System) (b : Std) : N :=
  match b with
  | Round4x1_1_4 => pick u 1250 2050 | Round4x1_1_2 => pick u 1550 2540
  | Round4x2_1_8 => pick u 2150 3530
  | Square4x1_1_4 => pick u 1800 2950 | Square4x1_1_2 => pick u 2100 3440
  | Square4x2_1_8 => pick u 3030 4970
  | Square4_11_16x1_1_4 => pick u 2550 4180
  | Square4_11_16x1_1_2 => pick u 2950 4840
  | Square4_11_16x2_1_8 => pick u 4200 6890
  | Device3x2x1_1_2 => pick u 750 1230 | Device3x2x2 => pick u 1000 1640
  | Device3x2x2_1_4 => pick u 1050 1720 | Device3x2x2_1_2 => pick u 1250 2050
  | Device3x2x2_3_4 => pick u 1400 2300 | Device3x2x3_1_2 => pick u 1800 2950
  | Device4x2_1_8x1_1_2 => pick u 1030 1690
  | Device4x2_1_8x1_7_8 => pick u 1300 2130
  | Device4x2_1_8x2_1_8 => pick u 1450 2380
  | Masonry3_3_4x2x2_1_2 => pick u 1400 2300
  | Masonry3_3_4x2x3_1_2 => pick u 2100 3440
  | FSSingle => pick u 1350 2210 | FDSingle => pick u 1800 2950
  | FSMultiple => pick u 1800 2950 | FDMultiple => pick u 2400 3950
  end.

Definition columns : list Size.t :=
  [AWG18; AWG16; AWG14; AWG12; AWG10; AWG8; AWG6].

(** The maximum number of conductors for 18, 16, 14, 12, 10, 8 and 6 AWG. *)
Definition listed (b : Std) : list N :=
  match b with
  | Round4x1_1_4 => [8; 7; 6; 5; 5; 5; 2]
  | Round4x1_1_2 => [10; 8; 7; 6; 6; 5; 3]
  | Round4x2_1_8 => [14; 12; 10; 9; 8; 7; 4]
  | Square4x1_1_4 => [12; 10; 9; 8; 7; 6; 3]
  | Square4x1_1_2 => [14; 12; 10; 9; 8; 7; 4]
  | Square4x2_1_8 => [20; 17; 15; 13; 12; 10; 6]
  | Square4_11_16x1_1_4 => [17; 14; 12; 11; 10; 8; 5]
  | Square4_11_16x1_1_2 => [19; 16; 14; 13; 11; 9; 5]
  | Square4_11_16x2_1_8 => [28; 24; 21; 18; 16; 14; 8]
  | Device3x2x1_1_2 => [5; 4; 3; 3; 3; 2; 1]
  | Device3x2x2 => [6; 5; 5; 4; 4; 3; 2]
  | Device3x2x2_1_4 => [7; 6; 5; 4; 4; 3; 2]
  | Device3x2x2_1_2 => [8; 7; 6; 5; 5; 4; 2]
  | Device3x2x2_3_4 => [9; 8; 7; 6; 5; 4; 2]
  | Device3x2x3_1_2 => [12; 10; 9; 8; 7; 6; 3]
  | Device4x2_1_8x1_1_2 => [6; 5; 5; 4; 4; 3; 2]
  | Device4x2_1_8x1_7_8 => [8; 7; 6; 5; 5; 4; 2]
  | Device4x2_1_8x2_1_8 => [9; 8; 7; 6; 5; 4; 2]
  | Masonry3_3_4x2x2_1_2 => [9; 8; 7; 6; 5; 4; 2]
  | Masonry3_3_4x2x3_1_2 => [14; 12; 10; 9; 8; 7; 4]
  | FSSingle => [9; 7; 6; 6; 5; 4; 2]
  | FDSingle => [12; 10; 9; 8; 7; 6; 3]
  | FSMultiple => [12; 10; 9; 8; 7; 6; 3]
  | FDMultiple => [16; 13; 12; 10; 9; 8; 4]
  end.

Definition cells (b : Std) : list (Size.t * N) := combine columns (listed b).

(** The number of whole allowances the volume holds. *)
Definition holds (u : System) (b : Std) (s : Size.t) : N :=
  match allowance u s with Some a => volume u b / a | None => 0 end.

Theorem listed_inch_pound : forall b s n, In (s, n) (cells b) ->
  n = holds InchPound b s \/ (b = Round4x1_1_4 /\ s = AWG8).
Proof.
  intros b s n Hin.
  assert (H : forallb (fun b => forallb (fun '(s, n) =>
      (n =? holds InchPound b s) ||
      (match b with Round4x1_1_4 => true | _ => false end && Size.eqb s AWG8))
      (cells b)) stds = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H b (stds_complete b)).
  rewrite forallb_forall in H. specialize (H (s, n) Hin). cbv beta iota in H.
  apply orb_true_iff in H as [H | H]; [left; apply N.eqb_eq, H | right].
  apply andb_true_iff in H as [Hb Hs]. apply Size.eqb_eq in Hs.
  destruct b; try discriminate. auto.
Qed.

Theorem round_box_8awg :
  In (AWG8, 5) (cells Round4x1_1_4) /\
  volume InchPound Round4x1_1_4 < 5 * 300 /\
  4 * 300 <= volume InchPound Round4x1_1_4 /\
  volume InchPound Device3x2x2_1_2 = volume InchPound Round4x1_1_4 /\
  In (AWG8, 4) (cells Device3x2x2_1_2).
Proof. vm_compute. repeat split; try (left; reflexivity); try discriminate;
  repeat (try (left; reflexivity); right). Qed.

(** The cells whose count exceeds what the volume holds in system [u]. *)
Definition short (u : System) (b : Std) : list (Size.t * N) :=
  filter (fun '(s, n) => negb (n <=? holds u b s)) (cells b).

Theorem shortfalls :
  length (flat_map (short InchPound) stds) = 1%nat /\
  length (flat_map (short SI) stds) = 28%nat.
Proof. split; vm_compute; reflexivity. Qed.

(** 90.9(D): a count complies where it fits in either system. Every count of
    the table does but five 8 AWG conductors in the 4 x 1-1/4 round box. *)
Theorem listed_counts_comply : forall b s n, In (s, n) (cells b) ->
  (n <=? holds InchPound b s) || (n <=? holds SI b s) = true \/
  (b = Round4x1_1_4 /\ s = AWG8 /\ n = 5).
Proof.
  intros b s n Hin.
  assert (H : forallb (fun b => forallb (fun '(s, n) =>
      (n <=? holds InchPound b s) || (n <=? holds SI b s) ||
      (match b with Round4x1_1_4 => true | _ => false end
       && Size.eqb s AWG8 && (n =? 5)))
      (cells b)) stds = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H b (stds_complete b)).
  rewrite forallb_forall in H. specialize (H (s, n) Hin). cbv beta iota in H.
  apply orb_true_iff in H as [H | H]; [left; exact H | right].
  apply andb_true_iff in H as [H Hn]. apply andb_true_iff in H as [Hb Hs].
  apply Size.eqb_eq in Hs. apply N.eqb_eq in Hn.
  destruct b; try discriminate. auto.
Qed.

End Box.

(******************************************************************************)
(*                                                                            *)
(*                    SECTION 14: GROUND-FAULT PROTECTION                     *)
(*                                                                            *)
(*  Thresholds for personnel and equipment: the Class A band of the           *)
(*  Article 100 definition, the limits of 555.3, 553.4 and 517.20(A)(2),      *)
(*  the line isolation monitor of 517.160(B), the receptacles of 210.8 and    *)
(*  625.54, and ground-fault protection of equipment under 230.95, 215.10,    *)
(*  240.13 and 517.17. Every Class A device meets the marina, floating        *)
(*  building and wet procedure limits. The monitor's requirements are         *)
(*  consistent because its own current is held to 1 mA, and would conflict    *)
(*  above 1.3 mA. 215.10 stops at 600 volts phase to phase where 230.95 and   *)
(*  240.13 reach 1000.                                                        *)
(*                                                                            *)
(******************************************************************************)

Module GroundFault.
Local Open Scope N_scope.

(** A ground-fault function, by whether it trips at each current to ground
    in tenths of a milliampere. *)
Definition Trip : Type := N -> bool.

(** Article 100, Ground-Fault Circuit Interrupter, Informational Note: a
    Class A device trips when the current to ground is 6 mA or higher and
    does not trip below 4 mA. *)
Definition class_a (trip : Trip) : Prop :=
  (forall i, Current.milliamperes 6 <= i -> trip i = true) /\
  (forall i, i < Current.milliamperes 4 -> trip i = false).

Definition threshold (t : N) : Trip := fun i => t <=? i.

Theorem threshold_class_a : forall t,
  class_a (threshold t) <->
  Current.milliamperes 4 <= t <= Current.milliamperes 6.
Proof.
  intros t. unfold class_a, threshold. split.
  - intros [H6 H4]. split.
    + destruct (N.lt_ge_cases t (Current.milliamperes 4)) as [Hlt | Hge];
        [| exact Hge].
      specialize (H4 t Hlt). rewrite N.leb_refl in H4. discriminate.
    + specialize (H6 (Current.milliamperes 6) (N.le_refl _)).
      apply N.leb_le in H6. exact H6.
  - intros [H4 H6]. split.
    + intros i Hi. apply N.leb_le. lia.
    + intros i Hi. apply N.leb_gt. lia.
Qed.

(** Ground-fault protection not exceeding a current trips at every current
    from it upward. *)
Definition not_exceeding (limit : N) (trip : Trip) : Prop :=
  forall i, limit <= i -> trip i = true.

(** 555.3: the overcurrent devices supplying a marina, boatyard or docking
    facility. *)
Definition marina_limit : N := Current.milliamperes 30.

(** 553.4: the main overcurrent device feeding a floating building. *)
Definition floating_building_limit : N := Current.milliamperes 100.

(** 517.20(A)(2): the supply of a wet procedure location is interrupted where
    the ground-fault current exceeds 6 mA. *)
Definition wet_procedure (trip : Trip) : Prop :=
  forall i, Current.milliamperes 6 < i -> trip i = true.

Theorem class_a_meets_limits : forall trip, class_a trip ->
  not_exceeding marina_limit trip /\
  not_exceeding floating_building_limit trip /\
  wet_procedure trip.
Proof.
  intros trip [H6 _].
  unfold not_exceeding, wet_procedure, marina_limit, floating_building_limit,
    Current.milliamperes in *.
  repeat split; intros i Hi; apply H6; lia.
Qed.

(** A device at the marina limit is not Class A. *)
Theorem marina_limit_not_class_a :
  not_exceeding marina_limit (threshold marina_limit) /\
  ~ class_a (threshold marina_limit).
Proof.
  split.
  - intros i Hi. apply N.leb_le, Hi.
  - intros H. apply threshold_class_a in H.
    unfold marina_limit, Current.milliamperes in H. lia.
Qed.

(** 517.160(B): an isolated power system's hazard currents in tenths of a
    milliampere. With the line isolation monitor connected, the total hazard
    current is at most the fault hazard current plus the monitor hazard
    current. *)
Record Isolated : Set := isolated {
  fault_hazard : N; monitor_hazard : N; total_hazard : N
}.

Definition consistent (s : Isolated) : Prop :=
  total_hazard s <= fault_hazard s + monitor_hazard s.

(** 517.160(B)(1): the monitor alarms when the total hazard current reaches
    5 mA, and not for a fault hazard below 3.7 mA or a total hazard current
    below 5 mA. *)
Definition must_alarm (s : Isolated) : Prop :=
  Current.milliamperes 5 <= total_hazard s.

Definition must_not_alarm (s : Isolated) : Prop :=
  fault_hazard s < 37 \/ total_hazard s < Current.milliamperes 5.

(** 517.160(B)(2) holds the monitor's own current to 1 mA, under which the
    two requirements never meet. *)
Theorem monitor_requirements_consistent : forall s,
  consistent s -> monitor_hazard s <= Current.milliamperes 1 ->
  ~ (must_alarm s /\ must_not_alarm s).
Proof.
  intros s Hc Hm [Ha [Hf | Ht]];
    unfold consistent, must_alarm, Current.milliamperes in *; lia.
Qed.

(** Above 1.3 mA they meet. *)
Theorem monitor_requirements_conflict : forall m, 13 < m ->
  exists s, monitor_hazard s = m /\
            total_hazard s = fault_hazard s + m /\
            must_alarm s /\ must_not_alarm s.
Proof.
  intros m Hm. exists (isolated 36 m (36 + m)).
  unfold must_alarm, must_not_alarm, Current.milliamperes.
  cbn [monitor_hazard total_hazard fault_hazard].
  repeat split; lia.
Qed.

(** Personnel protection by 210.8 and 625.54. *)
Inductive Occupancy : Set := Dwelling | NonDwelling.

(** The locations of 210.8(A) and (B); [SinkZone] and [TubZone] are within
    1.8 m (6 ft) of a sink bowl or of a bathtub or shower stall. *)
Inductive Place : Set :=
  | Bathroom | Garage | Outdoors | CrawlSpace | UnfinishedBasement
  | KitchenCountertop | Kitchen | Boathouse | Laundry | Rooftop
  | IndoorWet | LockerRoom | SinkZone | TubZone.

Scheme Place_ind := Induction for Place Sort Prop.
Scheme Equality for Place.

(** 210.8(A)(1) to (10) and (B)(1) to (10); a kitchen countertop lies in a
    kitchen. *)
Definition listed_places (o : Occupancy) : list Place :=
  match o with
  | Dwelling =>
      [Bathroom; Garage; Outdoors; CrawlSpace; UnfinishedBasement;
       KitchenCountertop; SinkZone; Boathouse; TubZone; Laundry]
  | NonDwelling =>
      [Bathroom; Kitchen; KitchenCountertop; Rooftop; Outdoors; SinkZone;
       IndoorWet; LockerRoom; Garage; CrawlSpace; UnfinishedBasement]
  end.

Inductive Exemption : Set :=
  | DedicatedHeating
      (** not readily accessible, on a branch circuit dedicated to
          snow-melting, deicing or pipeline and vessel heating: 210.8(A)(3)
          Exception, 210.8(B) Exception No. 1 to (3) and (4) *)
  | AlarmOnly
      (** supplying only a permanently installed fire or burglar alarm
          system: 210.8(A)(5) Exception *)
  | AssuredGrounding
      (** industrial establishment with an assured equipment grounding
          conductor program: 210.8(B) Exception No. 2 to (4) *)
  | LaboratoryEquipment
      (** industrial laboratory equipment whose loss of power is the greater
          hazard: 210.8(B) Exception No. 1 to (5) *)
  | PatientBed.
      (** patient bed location of a general or critical care space:
          210.8(B) Exception No. 2 to (5) *)

Definition exempts (e : Exemption) (o : Occupancy) (p : Place) : bool :=
  match e, o, p with
  | DedicatedHeating, Dwelling, Outdoors => true
  | DedicatedHeating, NonDwelling, (Rooftop | Outdoors) => true
  | AlarmOnly, Dwelling, UnfinishedBasement => true
  | AssuredGrounding, NonDwelling, Outdoors => true
  | LaboratoryEquipment, NonDwelling, SinkZone => true
  | PatientBed, NonDwelling, SinkZone => true
  | _, _, _ => false
  end.

Inductive OutletKind : Set :=
  Receptacle | BoatHoist | Dishwasher | CrawlSpaceLighting.

Record Outlet : Set := outlet {
  kind : OutletKind;
  occupancy : Occupancy;
  places : list Place;
  sink_distance : option N;
    (** micrometres along the cord path from the top inside edge of a sink
        bowl *)
  tub_distance : option N;
    (** micrometres from the outside edge of a bathtub or shower stall *)
  volts : N;
  volts_to_ground : N;
  three_phase : bool;
  amperes : N;
  ev_charging : bool;
    (** a receptacle installed for electric vehicle charging, 625.54 *)
  exemptions : list Exemption
}.

(** Within 1.8 m (6 ft), which binds within 1.8 m by 90.9(D). *)
Definition within_reach (d : option N) : bool :=
  match d with
  | Some x => Units.binds_within Units.sink_reach x
  | None => false
  end.

Definition zones (o : Outlet) : list Place :=
  places o ++ (if within_reach (sink_distance o) then [SinkZone] else [])
           ++ (if within_reach (tub_distance o) then [TubZone] else []).

Definition covered (o : Outlet) : bool :=
  existsb (fun p => existsb (Place_beq p) (listed_places (occupancy o))
                    && negb (existsb (fun e => exempts e (occupancy o) p)
                                     (exemptions o)))
          (zones o).

(** 210.8(A): 125-volt, single-phase, 15- and 20-ampere receptacles. *)
Definition dwelling_rating (o : Outlet) : bool :=
  (volts o =? 125) && negb (three_phase o) &&
  ((amperes o =? 15) || (amperes o =? 20)).

(** 210.8(B): 150 volts to ground or less, and 50 amperes or less single
    phase or 100 amperes or less three phase. *)
Definition nondwelling_rating (o : Outlet) : bool :=
  (volts_to_ground o <=? 150) &&
  (if three_phase o then amperes o <=? 100 else amperes o <=? 50).

(** 625.54 (TIA 17-2): single-phase receptacles for electric vehicle
    charging, 150 volts to ground or less and 50 amperes or less. *)
Definition ev_rating (o : Outlet) : bool :=
  ev_charging o && negb (three_phase o) &&
  (volts_to_ground o <=? 150) && (amperes o <=? 50).

Definition gfci_required (o : Outlet) : bool :=
  match kind o with
  | Receptacle =>
      (match occupancy o with
       | Dwelling => dwelling_rating o
       | NonDwelling => nondwelling_rating o
       end && covered o) || ev_rating o
  | BoatHoist =>
      match occupancy o with
      | Dwelling => volts o <=? 240
      | NonDwelling => false
      end
  | Dishwasher =>
      match occupancy o with Dwelling => true | NonDwelling => false end
  | CrawlSpaceLighting => volts o <=? 120
  end.

Definition garage_30A (o : Occupancy) : Outlet :=
  outlet Receptacle o [Garage] None None 250 120 false 30 false [].

(** 210.8(A) reaches only 125-volt receptacles of 15 and 20 amperes: a
    250-volt 30-ampere receptacle in a garage takes no ground-fault circuit
    interrupter at a dwelling and takes one elsewhere. *)
Theorem garage_receptacle :
  gfci_required (garage_30A Dwelling) = false /\
  gfci_required (garage_30A NonDwelling) = true.
Proof. split; reflexivity. Qed.

Definition near_sink (d : N) : Outlet :=
  outlet Receptacle Dwelling [] (Some d) None 125 120 false 20 false [].

(** The sink zone ends at 1.8 m, short of 6 ft. *)
Theorem sink_reach :
  gfci_required (near_sink (Units.millimetres 1800)) = true /\
  gfci_required (near_sink (Units.millimetres 1810)) = false /\
  Units.millimetres 1810 < Units.feet 6.
Proof. repeat split; reflexivity. Qed.

Definition outdoor (amps : N) (three : bool) : Outlet :=
  outlet Receptacle NonDwelling [Outdoors] None None 208 120 three amps false
    [].

Theorem nondwelling_limits :
  gfci_required (outdoor 50 false) = true /\
  gfci_required (outdoor 60 false) = false /\
  gfci_required (outdoor 100 true) = true /\
  gfci_required (outdoor 125 true) = false.
Proof. repeat split; reflexivity. Qed.

Definition garage_40A (ev : bool) : Outlet :=
  outlet Receptacle Dwelling [Garage] None None 250 120 false 40 ev [].

(** 625.54 reaches the 250-volt 40-ampere charging receptacle of a dwelling
    garage, which 210.8(A) does not. *)
Theorem ev_receptacle :
  gfci_required (garage_40A true) = true /\
  gfci_required (garage_40A false) = false.
Proof. split; reflexivity. Qed.

(** Ground-fault protection of equipment. A system: whether it is a solidly
    grounded wye, its voltage to ground and phase to phase. *)
Record System : Set := system {
  solidly_grounded_wye : bool; to_ground : N; phase_to_phase : N
}.

Inductive Disconnect : Set :=
  ServiceDisconnect | FeederDisconnect | BuildingMain.

(** The highest phase-to-phase voltage each rule reaches: 230.95 and 240.13
    1000 volts, 215.10 600 volts. *)
Definition voltage_limit (d : Disconnect) : N :=
  match d with FeederDisconnect => 600 | _ => 1000 end.

(** 230.95, 215.10, 240.13: a disconnect rated 1000 amperes or more on a
    solidly grounded wye system of more than 150 volts to ground.
    [exempt]: a continuous industrial process (230.95 Exception, 215.10
    Exception No. 1), or for a feeder, protection on its supply side
    (215.10 Exception No. 2). *)
Definition gfpe_required (d : Disconnect) (s : System) (rating : N)
    (exempt : bool) : bool :=
  solidly_grounded_wye s && (150 <? to_ground s) &&
  (phase_to_phase s <=? voltage_limit d) && (1000 <=? rating) && negb exempt.

(** 230.95: the rating of a disconnect is that of the largest fuse it
    takes or the highest continuous current trip setting of its breaker. *)
Inductive Means : Set :=
  | FusedSwitch (largest_fuse : N)
  | Breaker (highest_setting : N).

Definition rating_of (m : Means) : N :=
  match m with FusedSwitch f => f | Breaker s => s end.

(** 230.95(A) for a definite-time device: pickup at most 1200 amperes, and
    at most one second for ground-fault currents of 3000 amperes or more. *)
Record Gfp : Set := gfp { pickup : N; delay_ms : N }.

Definition setting_ok (g : Gfp) : bool :=
  (pickup g <=? 1200) && (delay_ms g <=? 1000).

Definition wye_480 : System := system true 277 480.
Definition wye_208 : System := system true 120 208.
Definition wye_690 : System := system true 400 690.
Definition delta_480 : System := system false 480 480.

Theorem gfpe_examples :
  gfpe_required ServiceDisconnect wye_480 1000 false = true /\
  gfpe_required ServiceDisconnect wye_480 800 false = false /\
  gfpe_required ServiceDisconnect wye_208 4000 false = false /\
  gfpe_required ServiceDisconnect delta_480 4000 false = false /\
  gfpe_required ServiceDisconnect wye_480 (rating_of (FusedSwitch 1200)) true
  = false.
Proof. repeat split; reflexivity. Qed.

(** A 1200-ampere disconnect on a 690Y/400-volt system takes ground-fault
    protection of equipment as a service or building disconnect and not as
    a feeder disconnect. *)
Theorem feeder_voltage_gap :
  gfpe_required ServiceDisconnect wye_690 1200 false = true /\
  gfpe_required BuildingMain wye_690 1200 false = true /\
  gfpe_required FeederDisconnect wye_690 1200 false = false.
Proof. repeat split; reflexivity. Qed.

(** The service and feeder rules differ exactly between 600 and 1000 volts
    phase to phase. *)
Theorem gap_characterized : forall s r e,
  xorb (gfpe_required ServiceDisconnect s r e)
       (gfpe_required FeederDisconnect s r e) =
  solidly_grounded_wye s && (150 <? to_ground s) &&
  (600 <? phase_to_phase s) && (phase_to_phase s <=? 1000) &&
  (1000 <=? r) && negb e.
Proof.
  intros [w g p] r e. unfold gfpe_required, voltage_limit.
  cbn [solidly_grounded_wye to_ground phase_to_phase].
  destruct w, e, (150 <? g), (1000 <=? r);
    destruct (N.leb_spec p 1000), (N.leb_spec p 600), (N.ltb_spec 600 p);
    simpl; try reflexivity; lia.
Qed.

Theorem gfpe_monotone_in_rating : forall d s r r' e,
  r <= r' -> gfpe_required d s r e = true -> gfpe_required d s r' e = true.
Proof.
  intros d s r r' e Hr H. unfold gfpe_required in *.
  apply andb_true_iff in H as [H He]. apply andb_true_iff in H as [H Hr1].
  rewrite H, He. apply N.leb_le in Hr1.
  replace (1000 <=? r') with true by (symmetry; apply N.leb_le; lia).
  reflexivity.
Qed.

(** 517.17(B): in a hospital or other building with critical care spaces or
    electrical life-support equipment, where the service or a feeder has
    ground-fault protection under 230.95 or 215.10, the next level of feeder
    disconnects downstream takes an additional step, which is not installed
    on the load side of an essential electrical system transfer switch. *)
Definition additional_step (critical_care upstream_gfpe load_side_of_transfer
    : bool) : bool :=
  critical_care && upstream_gfpe && negb load_side_of_transfer.

(** A definite-time device: pickup in amperes and the least and greatest
    time to open in milliseconds, tolerances included. *)
Record Band : Set := band { band_pickup : N; band_min : N; band_max : N }.

(** 517.17(C): fully selective, the feeder device seeing every fault the
    service device acts on and opening before the service device can. *)
Definition selective (feeder service : Band) : bool :=
  (band_pickup feeder <=? band_pickup service) &&
  (band_max feeder <? band_min service).

End GroundFault.

(******************************************************************************)
(*                                                                            *)
(*                    SECTION 15: SELECTION OF AMPACITY                       *)
(*                                                                            *)
(*  310.15(A)(2): where more than one ampacity applies along a circuit the    *)
(*  lowest is used, unless the portions of lower ampacity total no more than  *)
(*  the lesser of 3.0 m (10 ft) and 10 percent of the circuit. The circuit's  *)
(*  ampacity is the greatest usable one, never below the lowest.              *)
(*                                                                            *)
(******************************************************************************)

Module Selection.
Local Open Scope N_scope.

(** A circuit as its portions, each a length in micrometres and an
    ampacity. *)
Definition total (ps : list (N * N)) : N :=
  fold_right (fun p acc => fst p + acc) 0 ps.

(** The length of the portions whose ampacity is below [a]. *)
Definition lower (ps : list (N * N)) (a : N) : N :=
  total (filter (fun p => snd p <? a) ps).

(** The ampacity [a] of a portion may be used where the portions of lower
    ampacity total no more than the lesser of 3.0 m (10 ft), which by
    90.9(D) permits up to 10 ft, and 10 percent of the circuit. *)
Definition usable (ps : list (N * N)) (a : N) : bool :=
  existsb (fun p => snd p =? a) ps &&
  Units.permitted_up_to Units.transition_length (lower ps a) &&
  (10 * lower ps a <=? total ps).

(** The greatest usable ampacity. *)
Definition ampacity (ps : list (N * N)) : N :=
  fold_right (fun (p : N * N) acc =>
                if usable ps (snd p) then N.max (snd p) acc else acc) 0 ps.

Lemma fold_upper : forall (ps l : list (N * N)) (p : N * N),
  In p l -> usable ps (snd p) = true ->
  snd p <= fold_right (fun (p : N * N) acc =>
                         if usable ps (snd p) then N.max (snd p) acc else acc)
             0 l.
Proof.
  intros ps l. induction l as [|a l IH]; simpl; intros p Hin Hu;
    [contradiction |].
  destruct Hin as [<- | Hin].
  - rewrite Hu. lia.
  - specialize (IH p Hin Hu). destruct (usable ps (snd a)); lia.
Qed.

Theorem ampacity_upper : forall ps p, In p ps -> usable ps (snd p) = true ->
  snd p <= ampacity ps.
Proof. intros ps p. apply fold_upper. Qed.

Theorem ampacity_attained : forall ps,
  ampacity ps = 0 \/
  exists p, In p ps /\ usable ps (snd p) = true /\ ampacity ps = snd p.
Proof.
  intros ps. unfold ampacity.
  assert (G : forall l : list (N * N), incl l ps ->
    fold_right (fun (p : N * N) acc =>
                  if usable ps (snd p) then N.max (snd p) acc else acc) 0 l = 0
    \/ exists p, In p ps /\ usable ps (snd p) = true /\
       fold_right (fun (p : N * N) acc =>
                     if usable ps (snd p) then N.max (snd p) acc else acc)
         0 l = snd p).
  { induction l as [|a l IH]; simpl; intros Hl; [left; reflexivity |].
    assert (Hl' : incl l ps) by (intros q Hq; apply Hl; right; exact Hq).
    destruct (usable ps (snd a)) eqn:Ea; [| apply IH, Hl'].
    destruct (IH Hl') as [H0 | [p [Hp [Hu Heq]]]].
    - right. exists a. split; [apply Hl; left; reflexivity |].
      split; [exact Ea |]. rewrite H0. lia.
    - right. destruct (N.max_spec (snd a) (snd p)) as [[_ Hm] | [_ Hm]];
        rewrite Heq, Hm.
      + exists p. auto.
      + exists a. split; [apply Hl; left; reflexivity |]. auto. }
  apply G. intros q Hq. exact Hq.
Qed.

Lemma lower_zero : forall ps a,
  (forall q, In q ps -> a <= snd q) -> lower ps a = 0.
Proof.
  intros ps a H. unfold lower. induction ps as [|q ps IH]; [reflexivity |].
  simpl. destruct (N.ltb_spec (snd q) a) as [Hq | Hq].
  - specialize (H q (or_introl eq_refl)). lia.
  - apply IH. intros r Hr. apply H. right. exact Hr.
Qed.

(** The lowest ampacity is always usable, so the circuit's ampacity is never
    below it. *)
Theorem lowest_usable : forall ps p, In p ps ->
  (forall q, In q ps -> snd p <= snd q) -> usable ps (snd p) = true.
Proof.
  intros ps p Hin Hlow. unfold usable. rewrite (lower_zero ps (snd p) Hlow).
  assert (He : existsb (fun q => snd q =? snd p) ps = true).
  { apply existsb_exists. exists p. split; [exact Hin | apply N.eqb_refl]. }
  rewrite He. apply andb_true_iff. split; [reflexivity |].
  apply N.leb_le. lia.
Qed.

Corollary ampacity_at_least_lowest : forall ps p, In p ps ->
  (forall q, In q ps -> snd p <= snd q) -> snd p <= ampacity ps.
Proof.
  intros ps p Hin Hlow. apply ampacity_upper; [exact Hin |].
  apply lowest_usable; assumption.
Qed.

(** 2 m at 25 amperes in a 30 m circuit of 30 amperes leaves 30 amperes;
    3.1 m does not; 3.04 m, over 3.0 m but within 10 ft, does. *)
Theorem transition_examples :
  ampacity [(Units.millimetres 28000, 30); (Units.millimetres 2000, 25)] = 30 /\
  ampacity [(Units.millimetres 36900, 30); (Units.millimetres 3100, 25)] = 25 /\
  ampacity [(Units.millimetres 40000, 30); (Units.millimetres 3040, 25)] = 30.
Proof. repeat split; vm_compute; reflexivity. Qed.

End Selection.

(******************************************************************************)
(*                                                                            *)
(*                    SECTION 16: EXAMPLES                                    *)
(*                                                                            *)
(*  Branch circuits, a feeder in one or two parallel sets, a service where    *)
(*  the higher rating admits the smaller conductor, a receptacle box and an   *)
(*  EMT fill.                                                                 *)
(*                                                                            *)
(******************************************************************************)

Module Examples.
Local Open Scope N_scope.

(** Copper THHN in a dry location in a 10 ft raceway, on terminations not
    listed for a temperature. *)
Definition thhn_dry (ambient : Z) (ccc : nat) : Conditions.t :=
  Conditions.mk Material.Copper Insulation.THHN Location.Dry ambient None
    (Adjustment.Raceway (Units.feet 10)) ccc None.

(** A branch circuit carrying a 16-ampere continuous load. *)
Definition lighting (ambient : Z) (ccc : nat) (cord : bool) : Circuit.Spec :=
  Circuit.mkSpec Circuit.Branch (thhn_dry ambient ccc) Overcurrent.Breaker
    0 (Current.amperes 16) false cord 1.

Example lighting_30C :
  Circuit.design (lighting 30%Z 3 false)
  = Some (Circuit.mkDesign 20 Size.AWG12 Size.AWG12).
Proof. vm_compute. reflexivity. Qed.

(** At 50 C with six current-carrying conductors 12 AWG carries 19.68
    amperes and is protected at 20 amperes by 240.4(B). *)
Example lighting_50C :
  Conditions.ampacity (thhn_dry 50%Z 6) 20 Size.AWG12 = Some 196800 /\
  Circuit.design (lighting 50%Z 6 false)
  = Some (Circuit.mkDesign 20 Size.AWG12 Size.AWG12).
Proof. split; vm_compute; reflexivity. Qed.

(** With receptacles for portable loads 240.4(B) is not available and the
    circuit takes 10 AWG. *)
Example receptacles_50C :
  Circuit.design (lighting 50%Z 6 true)
  = Some (Circuit.mkDesign 20 Size.AWG10 Size.AWG12).
Proof. vm_compute. reflexivity. Qed.

(** A feeder carrying 320 amperes of continuous load on terminations listed
    for 75 C. *)
Definition feeder_75 : Conditions.t :=
  Conditions.mk Material.Copper Insulation.THHN Location.Dry 30%Z None
    (Adjustment.Raceway (Units.feet 100)) 3 (Some Temp.C75).

Definition feeder (sets : N) : Circuit.Spec :=
  Circuit.mkSpec Circuit.Feeder feeder_75 Overcurrent.Breaker
    0 (Current.amperes 320) false false sets.

(** Two parallel sets of 3/0 or one set of 600 kcmil, on a 400-ampere
    breaker with a 3 AWG equipment grounding conductor in each raceway. *)
Example feeder_sets :
  Circuit.design (feeder 2)
  = Some (Circuit.mkDesign 400 Size.AWG3_0 Size.AWG3) /\
  Circuit.design (feeder 1)
  = Some (Circuit.mkDesign 400 Size.KC600 Size.AWG3).
Proof. split; vm_compute; reflexivity. Qed.

(** A one-family service of aluminum THHN carrying 100 amperes of continuous
    load, on equipment not listed for a termination temperature. *)
Definition service : Circuit.Spec :=
  Circuit.mkSpec (Circuit.Service Circuit.OneFamily)
    (Conditions.mk Material.Aluminum Insulation.THHN Location.Dry 30%Z None
       (Adjustment.Raceway (Units.feet 30)) 3 None)
    Overcurrent.Breaker 0 (Current.amperes 100) false false 1.

(** Under a 100-ampere breaker 110.14(C)(1)(a) holds every size to its 60 C
    ampacity and 3/0 is the smallest that serves; under 110 amperes 2/0
    takes its 75 C ampacity and serves. *)
Theorem service_higher_rating_smaller_conductor :
  Circuit.design service = Some (Circuit.mkDesign 110 Size.AWG2_0 Size.AWG4) /\
  Circuit.rating_ok service 100 = true /\
  Circuit.rating_for service Size.AWG3_0 = Some 100 /\
  forall s, Circuit.conductor_ok service 100 s = true ->
            (Size.rank Size.AWG3_0 <= Size.rank s)%nat.
Proof.
  split; [vm_compute; reflexivity |].
  split; [vm_compute; reflexivity |].
  split; [vm_compute; reflexivity |].
  intros s Hs.
  assert (H : forallb (fun s =>
                negb (Circuit.conductor_ok service 100 s)
                || Nat.leb (Size.rank Size.AWG3_0) (Size.rank s))
                Size.all = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H s (Size.all_complete s)).
  rewrite Hs in H. simpl in H. apply Nat.leb_le, H.
Qed.

(** A duplex receptacle on two 12 AWG cables with grounding conductors and
    internal clamps needs 18.00 cubic inches. *)
Definition receptacle_box : Box.Contents :=
  Box.contents
    [(Size.AWG12, Box.Terminated); (Size.AWG12, Box.Terminated);
     (Size.AWG12, Box.Terminated); (Size.AWG12, Box.Terminated)]
    true 0 [(Size.AWG12, 1)] (Some Size.AWG12) None.

Example receptacle_box_fill :
  Box.required Box.InchPound receptacle_box = Some 1800 /\
  Box.fits Box.InchPound (Box.volume Box.InchPound Box.Device3x2x3_1_2)
    receptacle_box = true /\
  Box.fits Box.InchPound (Box.volume Box.InchPound Box.Device3x2x2_1_2)
    receptacle_box = false.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** Trade size 3/4 EMT takes ten 10 AWG THHN and not eleven. *)
Example emt_fill :
  Raceway.max_same Raceway.EMT Raceway.T3_4 211 = Some 10 /\
  Raceway.fits Raceway.EMT Raceway.T3_4 None (repeat 211 10) = true /\
  Raceway.fits Raceway.EMT Raceway.T3_4 None (repeat 211 11) = false.
Proof. repeat split; vm_compute; reflexivity. Qed.

End Examples.

(******************************************************************************)
(*                                                                            *)
(*                    SECTION 17: EXTRACTION                                  *)
(*                                                                            *)
(*  The computational content of each module is extracted to OCaml. Binary    *)
(*  naturals, integers and natural numbers become OCaml int.                  *)
(*                                                                            *)
(******************************************************************************)

From Corelib Require Import Extraction ExtrOcamlBasic.
From Stdlib Require Import ExtrOcamlNatInt ExtrOcamlZInt.

Set Extraction Output Directory ".".

Extraction "nec.ml"
  Current Units Size Material Temp Location Insulation Ampacity Correction
  Adjustment Conditions Overcurrent Grounding Circuit Dwelling Raceway Box
  GroundFault Selection.
