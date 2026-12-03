(* Checks on the OCaml code extracted from nec.v. Exits non-zero when a
   check fails. *)

open Nec

let failures = ref 0

let check name cond =
  if not cond then begin
    incr failures;
    Printf.printf "FAIL %s\n" name
  end

let amps = Current.amperes

let thhn_dry ambient ccc =
  { Conditions.material = Material.Copper;
    insulation = Insulation.THHN;
    location = Location.Dry;
    base_ambient = ambient;
    rooftop_gap = None;
    enclosure = Adjustment.Raceway (Units.feet 10);
    ccc;
    termination_listed = None }

let lighting ambient ccc cord =
  { Circuit.kind = Circuit.Branch;
    conditions = thhn_dry ambient ccc;
    device = Overcurrent.Breaker;
    noncontinuous = 0;
    continuous = amps 16;
    rated_100 = false;
    cord_receptacles = cord;
    sets = 1 }

let feeder sets =
  { Circuit.kind = Circuit.Feeder;
    conditions =
      { (thhn_dry 30 3) with
        Conditions.enclosure = Adjustment.Raceway (Units.feet 100);
        termination_listed = Some Temp.C75 };
    device = Overcurrent.Breaker;
    noncontinuous = 0;
    continuous = amps 320;
    rated_100 = false;
    cord_receptacles = false;
    sets }

let service =
  { Circuit.kind = Circuit.Service Circuit.OneFamily;
    conditions =
      { (thhn_dry 30 3) with
        Conditions.material = Material.Aluminum;
        enclosure = Adjustment.Raceway (Units.feet 30) };
    device = Overcurrent.Breaker;
    noncontinuous = 0;
    continuous = amps 100;
    rated_100 = false;
    cord_receptacles = false;
    sets = 1 }

let design rating size egc =
  Some { Circuit.d_rating = rating; d_size = size; d_egc = egc }

let emt =
  [ Raceway.T1_2; Raceway.T3_4; Raceway.T1; Raceway.T1_1_4; Raceway.T1_1_2;
    Raceway.T2; Raceway.T2_1_2; Raceway.T3; Raceway.T3_1_2; Raceway.T4 ]

let () =
  (* Table 310.15(B)(16) *)
  check "12 AWG copper at 75 C"
    (Ampacity.table Material.Copper Temp.C75 Size.AWG12 = Some 25);
  check "2000 kcmil aluminum at 90 C"
    (Ampacity.table Material.Aluminum Temp.C90 Size.KC2000 = Some 630);
  check "no 60 C entry for 16 AWG"
    (Ampacity.table Material.Copper Temp.C60 Size.AWG16 = None);

  (* Table 310.15(B)(2)(a) and 310.15(B)(3)(c) *)
  check "90 C conductor at 40 C" (Correction.factor Temp.C90 40 = Some 91);
  check "60 C conductor at 55 and 56 C"
    (Correction.factor Temp.C60 55 = Some 41
     && Correction.factor Temp.C60 56 = None);
  check "75 C conductor below freezing"
    (Correction.factor Temp.C75 (-5) = Some 120);
  check "rooftop adder at 22 and 23 mm"
    (Correction.rooftop_adder Insulation.THHN (Some (Units.millimetres 22)) = 33
     && Correction.rooftop_adder Insulation.THHN (Some (Units.millimetres 23)) = 0
     && Correction.rooftop_adder Insulation.XHHW_2 (Some 0) = 0);

  (* Table 310.15(B)(3)(a), 376.22(B), Chapter 9 Note 4 *)
  check "adjustment percentages"
    (List.map Adjustment.percent [3; 4; 6; 7; 9; 10; 20; 21; 30; 31; 40; 41]
     = [100; 80; 80; 70; 70; 50; 50; 45; 45; 40; 40; 35]);
  check "wireway at 30 and 31 conductors"
    (Adjustment.factor Adjustment.Wireway 30 = 100
     && Adjustment.factor Adjustment.Wireway 31 = 40);
  check "nipple of 24 in."
    (Adjustment.factor (Adjustment.Raceway (Units.inches 24)) 12 = 100
     && Adjustment.factor (Adjustment.Raceway (Units.inches 25)) 12 = 50);

  (* 240.6(A) and 240.4 *)
  check "breaker rating above 19.68 A"
    (Overcurrent.at_least Overcurrent.Breaker 196800 = Some 20);
  check "fuse rating 601"
    (Overcurrent.at_least Overcurrent.Fuse (amps 600 + 1) = Some 601
     && Overcurrent.at_least Overcurrent.Breaker (amps 600 + 1) = Some 700);
  check "240.4(B) next size up"
    (Overcurrent.protects Overcurrent.Breaker Material.Copper Size.AWG12
       false 196800 20
     && not (Overcurrent.protects Overcurrent.Breaker Material.Copper
               Size.AWG12 true 196800 20));

  (* circuit sizing *)
  check "lighting at 30 C"
    (Circuit.design (lighting 30 3 false) = design 20 Size.AWG12 Size.AWG12);
  check "lighting at 50 C, six conductors"
    (Conditions.ampacity (thhn_dry 50 6) 20 Size.AWG12 = Some 196800
     && Circuit.design (lighting 50 6 false) = design 20 Size.AWG12 Size.AWG12);
  check "receptacles at 50 C, six conductors"
    (Circuit.design (lighting 50 6 true) = design 20 Size.AWG10 Size.AWG12);
  check "feeder in two sets and in one"
    (Circuit.design (feeder 2) = design 400 Size.AWG3_0 Size.AWG3
     && Circuit.design (feeder 1) = design 400 Size.KC600 Size.AWG3);
  check "service where the higher rating takes the smaller conductor"
    (Circuit.design service = design 110 Size.AWG2_0 Size.AWG4
     && Circuit.rating_for service Size.AWG3_0 = Some 100
     && not (Circuit.conductor_ok service 100 Size.AWG2_0));

  (* 310.15(B)(7) *)
  check "200 A dwelling service"
    (Dwelling.size_83 Material.Copper Temp.C75 200 = Some Size.AWG2_0
     && Dwelling.size_83 Material.Aluminum Temp.C75 200 = Some Size.AWG4_0);

  (* Table 250.122 *)
  check "400 A copper"
    (Grounding.egc_size Material.Copper 400 Size.KC600 = Some Size.AWG3);
  check "1200 kcmil aluminum"
    (Grounding.egc_size Material.Aluminum 5000 Size.KC2000 = Some Size.KC1250);
  check "not larger than the circuit conductors"
    (Grounding.egc_size Material.Copper 400 Size.AWG6 = Some Size.AWG6);

  (* Chapter 9 and Annex C *)
  check "14 AWG THHN in EMT"
    (List.map (fun t -> Raceway.max_same Raceway.EMT t 97) emt
     = List.map (fun n -> Some n) [12; 22; 35; 61; 84; 138; 241; 364; 476; 608]);
  check "6 AWG THHN in trade size 1-1/4 EMT"
    (Raceway.max_same Raceway.EMT Raceway.T1_1_4 507 = Some 12);
  check "a third conductor makes the fill pass"
    (not (Raceway.fits Raceway.EMT Raceway.T1_2 None [507; 590])
     && Raceway.fits Raceway.EMT Raceway.T1_2 None [507; 590; 97]);

  (* 314.16 *)
  let box =
    { Box.conductors =
        [ (Size.AWG12, Box.Terminated); (Size.AWG12, Box.Terminated);
          (Size.AWG12, Box.Terminated); (Size.AWG12, Box.Terminated) ];
      clamps = true;
      fitting_types = 0;
      yokes = [ (Size.AWG12, 1) ];
      egc = Some Size.AWG12;
      isolated_egc = None }
  in
  check "receptacle box"
    (Box.required Box.InchPound box = Some 1800
     && Box.fits Box.InchPound
          (Box.volume Box.InchPound Box.Device3x2x3_1_2) box
     && not (Box.fits Box.InchPound
               (Box.volume Box.InchPound Box.Device3x2x2_1_2) box));
  check "round box count for 8 AWG"
    (List.nth (Box.listed Box.Round4x1_1_4) 5 = 5
     && Box.volume Box.InchPound Box.Round4x1_1_4 / 300 = 4);
  check "loop counted twice from 12 in."
    (Box.weight (Box.Loop (Units.inches 12)) = 2
     && Box.weight (Box.Loop (Units.millimetres 302)) = 1);

  (* ground-fault protection *)
  check "Class A threshold"
    (let t = GroundFault.threshold (Current.milliamperes 5) in
     t (Current.milliamperes 6) && not (t (Current.milliamperes 4 - 1)));
  check "garage receptacle"
    (not (GroundFault.gfci_required
            (GroundFault.garage_30A GroundFault.Dwelling))
     && GroundFault.gfci_required
          (GroundFault.garage_30A GroundFault.NonDwelling));
  check "sink reach"
    (GroundFault.gfci_required (GroundFault.near_sink (Units.millimetres 1800))
     && not (GroundFault.gfci_required
               (GroundFault.near_sink (Units.millimetres 1810))));
  check "210.8(B) limits"
    (GroundFault.gfci_required (GroundFault.outdoor 50 false)
     && not (GroundFault.gfci_required (GroundFault.outdoor 60 false))
     && GroundFault.gfci_required (GroundFault.outdoor 100 true)
     && not (GroundFault.gfci_required (GroundFault.outdoor 125 true)));
  check "feeder voltage gap"
    (GroundFault.gfpe_required GroundFault.ServiceDisconnect
       GroundFault.wye_690 1200 false
     && not (GroundFault.gfpe_required GroundFault.FeederDisconnect
               GroundFault.wye_690 1200 false));
  check "ground-fault settings"
    (GroundFault.setting_ok { GroundFault.pickup = 1200; delay_ms = 1000 }
     && not (GroundFault.setting_ok
               { GroundFault.pickup = 1201; delay_ms = 100 }));

  (* 310.15(A)(2) *)
  check "transition lengths"
    (Selection.ampacity
       [ (Units.millimetres 28000, 30); (Units.millimetres 2000, 25) ] = 30
     && Selection.ampacity
          [ (Units.millimetres 36900, 30); (Units.millimetres 3100, 25) ] = 25
     && Selection.ampacity
          [ (Units.millimetres 40000, 30); (Units.millimetres 3040, 25) ] = 30);

  if !failures > 0 then begin
    Printf.printf "%d checks failed\n" !failures;
    exit 1
  end
  else print_endline "smoke checks passed"
