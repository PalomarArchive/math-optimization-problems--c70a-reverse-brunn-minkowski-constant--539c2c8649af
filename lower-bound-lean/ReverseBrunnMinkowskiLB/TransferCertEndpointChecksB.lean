module

public import ReverseBrunnMinkowskiLB.TransferCertEndpointDefs
import ReverseBrunnMinkowskiLB.TransferCertM2ChecksB


public section

namespace ReverseBrunnMinkowskiLB

theorem checkSOutEndpointM2_s8 : ((binRecs.drop 40).take 5).all checkSOutEndpointM2Row = true := by decide +kernel
theorem checkSOutEndpointM2_s9 : ((binRecs.drop 45).take 5).all checkSOutEndpointM2Row = true := by decide +kernel
theorem checkSOutEndpointM2_s10 : ((binRecs.drop 50).take 5).all checkSOutEndpointM2Row = true := by decide +kernel
theorem checkSOutEndpointM2_s11 : ((binRecs.drop 55).take 5).all checkSOutEndpointM2Row = true := by decide +kernel
theorem checkSOutEndpointM2_s12 : ((binRecs.drop 60).take 5).all checkSOutEndpointM2Row = true := by decide +kernel
theorem checkSOutEndpointM2_s13 : ((binRecs.drop 65).take 5).all checkSOutEndpointM2Row = true := by decide +kernel
theorem checkSOutEndpointM2_s14 : ((binRecs.drop 70).take 5).all checkSOutEndpointM2Row = true := by decide +kernel
theorem checkSOutEndpointM2_s15 : (binRecs.drop 75).all checkSOutEndpointM2Row = true := by decide +kernel
theorem phiEndpoint_taylor_ok : phiEndpointTable.all (fun p => checkTaylor12 p.1 p.2) = true := by decide +kernel

end ReverseBrunnMinkowskiLB
