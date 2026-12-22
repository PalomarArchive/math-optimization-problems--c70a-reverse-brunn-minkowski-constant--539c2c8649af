module

public import ReverseBrunnMinkowskiLB.TransferCertEndpointDefs
import ReverseBrunnMinkowskiLB.TransferCertM2ChecksA


public section

namespace ReverseBrunnMinkowskiLB

theorem binRecs_invariants_ok : checkBinInvariants binRecs = true := by decide +kernel
theorem checkSOutEndpointM0_ok : checkSOutEndpointM0 binRecs = true := by decide +kernel
theorem checkSOutEndpointM2_s0 : ((binRecs.drop 0).take 5).all checkSOutEndpointM2Row = true := by decide +kernel
theorem checkSOutEndpointM2_s1 : ((binRecs.drop 5).take 5).all checkSOutEndpointM2Row = true := by decide +kernel
theorem checkSOutEndpointM2_s2 : ((binRecs.drop 10).take 5).all checkSOutEndpointM2Row = true := by decide +kernel
theorem checkSOutEndpointM2_s3 : ((binRecs.drop 15).take 5).all checkSOutEndpointM2Row = true := by decide +kernel
theorem checkSOutEndpointM2_s4 : ((binRecs.drop 20).take 5).all checkSOutEndpointM2Row = true := by decide +kernel
theorem checkSOutEndpointM2_s5 : ((binRecs.drop 25).take 5).all checkSOutEndpointM2Row = true := by decide +kernel
theorem checkSOutEndpointM2_s6 : ((binRecs.drop 30).take 5).all checkSOutEndpointM2Row = true := by decide +kernel
theorem checkSOutEndpointM2_s7 : ((binRecs.drop 35).take 5).all checkSOutEndpointM2Row = true := by decide +kernel

end ReverseBrunnMinkowskiLB
