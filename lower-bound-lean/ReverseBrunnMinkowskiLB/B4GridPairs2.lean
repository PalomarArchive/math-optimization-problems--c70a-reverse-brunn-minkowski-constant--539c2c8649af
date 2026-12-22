module

public import ReverseBrunnMinkowskiLB.B4GridData
import ReverseBrunnMinkowskiLB.B4GridBins5

@[expose] public section

namespace ReverseBrunnMinkowskiLB

theorem b4Grid_kinO_1 : b4CheckGridPair (b4GridBinsO.drop 95) b4GridBinsO 3 920000000000000000 = true := by decide +kernel

end ReverseBrunnMinkowskiLB
