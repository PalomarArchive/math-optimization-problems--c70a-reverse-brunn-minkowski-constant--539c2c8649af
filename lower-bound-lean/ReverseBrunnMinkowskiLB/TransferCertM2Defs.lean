module

public import ReverseBrunnMinkowskiLB.TransferCertSound


public section

namespace ReverseBrunnMinkowskiLB

abbrev BinRec := Int × Int × Bool × Int × Int × Int

@[expose] def checkBinInvariants : List BinRec → Bool
  | [] => true
  | [a] => isNN (a.2.1 - a.1) && isNN a.2.2.2.2.1 && isNN (capInt - a.2.2.2.2.1) &&
           (a.2.2.2.2.2 == a.1 * a.2.2.2.2.1)
  | a :: b :: rest =>
      isNN (a.2.1 - a.1) && isNN a.2.2.2.2.1 && isNN (capInt - a.2.2.2.2.1) &&
      (a.2.2.2.2.2 == a.1 * a.2.2.2.2.1) && (a.2.1 == b.1) &&
      checkBinInvariants (b :: rest)

@[expose] def checkM2BelowLoop (base kout rA rem : Int) : List BinRec → Bool
  | [] => true
  | c :: cs =>
      let ok := if isNN (rem - c.2.1) then isNN (base + (c.2.2.2.2.2 - rA * c.2.1 - kout * c.2.1)) else true
      ok && checkM2BelowLoop base kout rA rem cs

@[expose] def checkM2AboveLoop (base kin rA rem : Int) (abM onlyM : Bool) : List BinRec → Bool
  | [] => true
  | c :: cs =>
      let use := if onlyM then c.2.2.1 else !(abM && c.2.2.1)
      let ok := if use && isNN (c.1 - rem) then isNN (base + (c.2.2.2.2.2 - rA * c.2.1 + kin * c.1)) else true
      ok && checkM2AboveLoop base kin rA rem abM onlyM cs

@[expose] def checkM2BandLoop (base rA sLoB sHiB : Int) : List BinRec → Bool
  | [] => true
  | c :: cs =>
      let ok := if isNN (cScale - 1 - (sLoB + c.1)) && isNN (sHiB + c.2.1 - (cScale + 1))
                then isNN (base + (c.2.2.2.2.2 - rA * c.2.1)) else true
      ok && checkM2BandLoop base rA sLoB sHiB cs

@[expose] def checkM2Pair (a b : BinRec) (cs : List BinRec) : Bool :=
  let base0 := (a.2.2.2.1 - muInt) * cScale + (b.2.2.2.2.2 - a.2.2.2.2.1 * b.2.1)
  let kout := if a.2.2.1 then koutM else koutO
  let okBelow := checkM2BelowLoop (base0 + kout * (cScale - a.2.1 - b.2.1)) kout a.2.2.2.2.1 (cScale - a.2.1 - b.2.1) cs
  let abM := a.2.2.1 && b.2.2.1
  let okAboveO := checkM2AboveLoop (base0 + kinO * (a.1 + b.1 - cScale)) kinO a.2.2.2.2.1 (cScale - a.1 - b.1) abM false cs
  let okAboveM := !abM ||
      checkM2AboveLoop (base0 + kinM * (a.1 + b.1 - cScale)) kinM a.2.2.2.2.1 (cScale - a.1 - b.1) abM true cs
  let okBand := checkM2BandLoop base0 a.2.2.2.2.1 (a.1 + b.1) (a.2.1 + b.2.1) cs
  okBelow && okAboveO && okAboveM && okBand

@[expose] def checkM2Row (a : BinRec) : Bool :=
  binRecs.all (fun b => checkM2Pair a b binRecs)

end ReverseBrunnMinkowskiLB
