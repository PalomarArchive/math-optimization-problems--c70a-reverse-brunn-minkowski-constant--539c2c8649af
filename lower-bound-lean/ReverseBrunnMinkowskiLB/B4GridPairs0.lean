module

public import ReverseBrunnMinkowskiLB.B4GridData

@[expose] public section

namespace ReverseBrunnMinkowskiLB

theorem b4Grid_kinM_ok : b4CheckGridPair b4GridBinsM b4GridBinsM 3 968000000000000000 = true := by decide +kernel
theorem b4Grid_koutM_0 : b4CheckGridPair (b4GridBinsM.take 40) b4BinTable 1 321600000000000000 = true := by decide +kernel
theorem b4Grid_koutM_1 : b4CheckGridPair (b4GridBinsM.drop 40) b4BinTable 1 321600000000000000 = true := by decide +kernel

end ReverseBrunnMinkowskiLB
