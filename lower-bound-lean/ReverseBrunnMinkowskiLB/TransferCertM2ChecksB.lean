module

public import ReverseBrunnMinkowskiLB.TransferCertM2Defs
import ReverseBrunnMinkowskiLB.B4IntegralSound


public section

namespace ReverseBrunnMinkowskiLB

theorem checkM2_s8 : ((binRecs.drop 40).take 5).all checkM2Row = true := by decide +kernel
theorem checkM2_s9 : ((binRecs.drop 45).take 5).all checkM2Row = true := by decide +kernel
theorem checkM2_s10 : ((binRecs.drop 50).take 5).all checkM2Row = true := by decide +kernel
theorem checkM2_s11 : ((binRecs.drop 55).take 5).all checkM2Row = true := by decide +kernel
theorem checkM2_s12 : ((binRecs.drop 60).take 5).all checkM2Row = true := by decide +kernel
theorem checkM2_s13 : ((binRecs.drop 65).take 5).all checkM2Row = true := by decide +kernel
theorem checkM2_s14 : ((binRecs.drop 70).take 5).all checkM2Row = true := by decide +kernel
theorem checkM2_s15 : (binRecs.drop 75).all checkM2Row = true := by decide +kernel

end ReverseBrunnMinkowskiLB
