module

public import ReverseBrunnMinkowskiLB.TransferCertM2Defs


public section

namespace ReverseBrunnMinkowskiLB

theorem checkM2_s0 : ((binRecs.drop 0).take 5).all checkM2Row = true := by decide +kernel
theorem checkM2_s1 : ((binRecs.drop 5).take 5).all checkM2Row = true := by decide +kernel
theorem checkM2_s2 : ((binRecs.drop 10).take 5).all checkM2Row = true := by decide +kernel
theorem checkM2_s3 : ((binRecs.drop 15).take 5).all checkM2Row = true := by decide +kernel
theorem checkM2_s4 : ((binRecs.drop 20).take 5).all checkM2Row = true := by decide +kernel
theorem checkM2_s5 : ((binRecs.drop 25).take 5).all checkM2Row = true := by decide +kernel
theorem checkM2_s6 : ((binRecs.drop 30).take 5).all checkM2Row = true := by decide +kernel
theorem checkM2_s7 : ((binRecs.drop 35).take 5).all checkM2Row = true := by decide +kernel

end ReverseBrunnMinkowskiLB
