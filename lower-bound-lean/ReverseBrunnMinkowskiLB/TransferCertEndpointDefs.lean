module

public import ReverseBrunnMinkowskiLB.TransferCertM2Defs


public section

namespace ReverseBrunnMinkowskiLB

@[expose] def minSOutTerm (lim : Int) : List BinRec → Int
  | [] => 0
  | c :: rest =>
      let tail := minSOutTerm lim rest
      if c.1 < lim then min (c.2.2.2.2.2 - 26000 * c.2.1) tail else tail

@[expose] def checkSOutEndpointM0 : List BinRec → Bool
  | [] => true
  | a :: rest =>
      isNN ((a.2.2.2.1 - muInt) * cScale + (cScale - a.2.1) * (26000 - a.2.2.2.2.1)) &&
      checkSOutEndpointM0 rest

@[expose] def checkSOutEndpointM2Row (a : BinRec) : Bool :=
  let base := (a.2.2.2.1 - muInt) * cScale + (cScale - a.2.1) * (26000 - a.2.2.2.2.1)
  binRecs.all fun b =>
    if a.1 + b.1 < cScale then
      let m2 := minSOutTerm (cScale - a.1 - b.1) binRecs
      isNN (base + (b.2.2.2.2.2 - 26000 * b.2.1) + m2)
    else true

@[expose] def phiEndpointTable : List (Int × Int) :=
  [(2890, 1241329),
   (2940, 1224176),
   (2990, 1207312),
   (3040, 1190728),
   (3090, 1174415),
   (3100, 1171183),
   (3120, 1164753),
   (3140, 1158363),
   (3160, 1152014),
   (3180, 1145704),
   (3200, 1139435),
   (3220, 1133204),
   (3240, 1127012),
   (3260, 1120858),
   (3280, 1114742),
   (3300, 1108663),
   (3310, 1105637),
   (3320, 1102621),
   (3330, 1099613),
   (3340, 1096615),
   (3350, 1093625),
   (3360, 1090645),
   (3370, 1087673),
   (3380, 1084710),
   (3390, 1081756),
   (3400, 1078810),
   (3410, 1075873),
   (3420, 1072945),
   (3430, 1070025),
   (3440, 1067114),
   (3450, 1064211),
   (3460, 1061317),
   (3470, 1058431),
   (3480, 1055553),
   (3490, 1052684),
   (3500, 1049823),
   (3510, 1046970),
   (3520, 1044125),
   (3530, 1041288),
   (3540, 1038459),
   (3550, 1035638),
   (3560, 1032825),
   (3570, 1030020),
   (3580, 1027223),
   (3590, 1024433),
   (3600, 1021652),
   (3610, 1018878),
   (3620, 1016112),
   (3630, 1013353),
   (3640, 1010602),
   (3650, 1007858),
   (3680, 999673),
   (3710, 991554),
   (3740, 983500),
   (3770, 975511),
   (3800, 967585),
   (3830, 959721),
   (3860, 951918),
   (3890, 944176),
   (3920, 936494),
   (3950, 928870),
   (3980, 921304),
   (4010, 913794),
   (4040, 906341),
   (4070, 898943),
   (4100, 891599),
   (4150, 879477),
   (4200, 867501),
   (4250, 855667),
   (4300, 843971),
   (4350, 832410),
   (4400, 820981),
   (4450, 809681),
   (4500, 798508),
   (4550, 787458),
   (4600, 776529),
   (4650, 765718),
   (4700, 755023),
   (4750, 744441),
   (4780, 738145)]

@[expose] def checkTaylor12 (xI yI : Int) : Bool :=
  let sc : Nat := 1000000000
  let y : Nat := yI.toNat * 1000
  let go : Nat × Nat × Nat → Nat → Nat × Nat × Nat := fun (s, t, k) _ =>
    let k1 := k + 1
    let t1 := t * y / (sc * k1)
    (s + t1, t1, k1)
  let (s, _, _) := (List.range 11).foldl go (sc, sc, 0)
  isNN ((s : Int) * xI - (10000 * sc : Int))

end ReverseBrunnMinkowskiLB
