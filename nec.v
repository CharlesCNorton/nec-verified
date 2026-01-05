(******************************************************************************)
(*                                                                            *)
(*             NEC: National Electrical Code Wire Sizing Rules                *)
(*                                                                            *)
(*     Formal verification of NFPA 70 wire sizing and overcurrent             *)
(*     protection rules. Encodes ampacity tables, derating factors,           *)
(*     conductor fill limits, and ground fault protection thresholds.         *)
(*                                                                            *)
(*     "The purpose of this Code is the practical safeguarding of persons     *)
(*      and property from hazards arising from the use of electricity."       *)
(*     - NFPA 70, Article 90.1                                                *)
(*                                                                            *)
(*     Author: Charles C. Norton                                              *)
(*     Date: January 5, 2026                                                  *)
(*     License: MIT                                                           *)
(*                                                                            *)
(******************************************************************************)

Require Import Coq.Arith.Arith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Import ListNotations.

