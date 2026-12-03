# nec-verified

`nec.v` is a Rocq formalization of the wire sizing, overcurrent protection, fill and ground-fault rules of the National Electrical Code, NFPA 70, 2017 edition, with its errata and tentative interim amendments. Every definition, statement and proof is in that one file, and its computational content is extracted to OCaml. The table values are those of the edition's text as incorporated by reference and published by Public.Resource.Org, Internet Archive item `gov.law.nfpa.nec.2017`. The reference list is at the head of the file, and each definition cites its section.

## Contents

The file is divided into numbered sections of one or more modules each. The table gives what each section states.

| Section | Modules | Statements |
|---|---|---|
| 0, 1 | `ListHelpers`, `Current`, `Units` | The least element `find` returns on a sorted list; current in tenths of a milliampere and length in micrometres; the dual SI and inch-pound dimensions of 90.9, each resolved by 90.9(D) to its lesser member where it states a requirement and its greater member where it grants a permission. |
| 2, 3 | `Size`, `Material`, `Temp`, `Location`, `Insulation` | The thirty conductor sizes of Chapter 9 Table 8 with their areas in circular mils, increasing with size; insulation ratings by location from Table 310.104(A), each named in the matching column heading of Table 310.15(B)(16). |
| 4 | `Ampacity` | Table 310.15(B)(16), increasing down each column and across each row, copper above aluminum. |
| 5 | `Correction` | Table 310.15(B)(2)(a): every entry is Equation 310.15(B)(2) at the upper end of its band, rounded to hundredths; the blank cells are the bands that reach the conductor's rating; the factor does not rise with the ambient. The rooftop adder of 310.15(B)(3)(c) applies only to raceways below the clearance the same paragraph requires. |
| 6 | `Adjustment` | Table 310.15(B)(3)(a), the counting rules of 310.15(B)(5) and (B)(6), the exemptions for nipples, trench sleeves and AC and MC cable, and the rule for wireways and gutters, under which the factor drops from 100 to 40 percent at the 31st conductor. |
| 7 | `Conditions` | A conductor's ampacity under its conditions of use, limited by the termination provisions of 110.14(C). |
| 8 | `Overcurrent` | The standard ratings of 240.6(A) and protection under 240.4(B), (C) and (D): a lower rating protects whatever a higher one does, above 800 amperes the conductor carries the rating, and the small-conductor limits are the 60 C ampacities. |
| 9 | `Grounding` | Table 250.122 in circular mils with 250.122(A) and (B); its aluminum entries of 1200 kcmil name an area no size of Table 8 has. |
| 10 | `Circuit` | Branch circuits, feeders and services under 210.19, 210.20, 215.2, 215.3, 230.42, 230.79, 230.90, 240.4, 250.122, 310.10(H) and Table 310.106(A). The sizing procedure's result complies, no compliant design has a smaller conductor, and it fails only where no design complies; for branch circuits and feeders its rating is the least the load admits. |
| 11 | `Dwelling` | The 83 percent rule of 310.15(B)(7) at each standard rating from 100 to 400 amperes, at least one size below full sizing in both metals. |
| 12 | `Raceway` | Chapter 9 Tables 1, 4, 5 and 8 with Notes 4 and 7 for eight raceways. The percentage columns of Table 4 are their percentages of the total area; the Note 7 counts are those of Informative Annex C Table C.1 for THHN in EMT; adding a conductor can turn a failing fill into a passing one. |
| 13 | `Box` | 314.16 and Tables 314.16(A) and (B) in both unit systems. In inch-pound units every count of Table 314.16(A) is the number of whole allowances its volume holds, except five 8 AWG conductors for the 4 x 1-1/4 round box; in SI units 28 counts exceed the volume. |
| 14 | `GroundFault` | The Class A band; the marina, floating building and wet procedure limits, met by every Class A device; the line isolation monitor's requirements, consistent at the 1 mA monitor current and conflicting above 1.3 mA; 210.8 and 625.54; ground-fault protection of equipment under 230.95, 215.10, 240.13 and 517.17, the feeder rule stopping at 600 volts where the others reach 1000. |
| 15 | `Selection` | 310.15(A)(2) for a circuit whose portions have different ampacities: the greatest usable ampacity, never below the lowest. |
| 16 | `Examples` | Branch circuits at two ambients, with and without receptacles for portable loads; a feeder in one and in two parallel sets; a service where a 110-ampere device admits a smaller conductor than a 100-ampere device; a receptacle box; an EMT fill. |

## Building

The file needs Rocq 9.0 and loads only the standard library; the extraction test also needs OCaml. One command compiles it and writes the extraction next to it as `nec.ml` and `nec.mli`; the warning flag turns off the lexer's notice about the quotation in the bookplate:

```
rocq compile -w -comment-terminator-in-string -Q . NEC nec.v
```

With GNU make, `make` does the same and fails on any compiler output, `make check` runs the proof checker, `make test` runs the OCaml test, and `make ci` runs all three. The tools are taken from `PATH` unless `ROCQ`, `ROCQCHK`, `OCAMLC` and `OCAMLRUN` are set.

## Verification

Compiling the file has the Rocq kernel check every proof. `make check` then runs `rocqchk` on the compiled library, which re-checks the proof terms with a separate checker and prints the axioms of the context it checked; the target fails if it lists any. `make test` compiles the extracted OCaml and runs `test/smoke.ml`, which exercises the extracted functions on the examples and at the thresholds of the tables. The workflow in `.github/workflows/ci.yml` runs `make ci` against Rocq 9.0.0 on each push to `master` and on each pull request.

## Extracted OCaml

Binary naturals, integers and natural numbers become OCaml `int`, and each module of the file becomes a module of `Nec`. Currents are in tenths of a milliampere, so `Current.amperes 16` is 16 amperes, and lengths are in micrometres.

```ocaml
open Nec

let () =
  let conditions =
    { Conditions.material = Material.Copper; insulation = Insulation.THHN;
      location = Location.Dry; base_ambient = 50; rooftop_gap = None;
      enclosure = Adjustment.Raceway (Units.feet 10); ccc = 6;
      termination_listed = None }
  in
  let spec =
    { Circuit.kind = Circuit.Branch; conditions;
      device = Overcurrent.Breaker; noncontinuous = 0;
      continuous = Current.amperes 16; rated_100 = false;
      cord_receptacles = false; sets = 1 }
  in
  match Circuit.design spec with
  | None -> print_endline "no compliant design"
  | Some d -> Printf.printf "%d A device\n" d.Circuit.d_rating
```

## Scope

The file models the rules of the 2017 edition and proves properties of that model; it is not a design tool and does not stand in for the authority having jurisdiction. The block headed "Scope of the model" at the top of `nec.v` lists the readings the model fixes where the text leaves a choice, among them the termination temperature of equipment not listed for one, the damp rating of THHW, and the reading of dual SI and inch-pound dimensions under 90.9(D). The repository is released under the MIT License, in `LICENSE`.
