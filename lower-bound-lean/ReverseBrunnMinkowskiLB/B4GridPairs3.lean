module

public import ReverseBrunnMinkowskiLB.B4GridData

@[expose] public section

namespace ReverseBrunnMinkowskiLB

theorem b4Grid_koutO_0 : b4CheckGridPair (b4GridBinsO.take 64) b4BinTable 1 296000000000000000 = true := by decide +kernel
theorem b4Grid_koutO_1 : b4CheckGridPair ((b4GridBinsO.drop 64).take 64) b4BinTable 1 296000000000000000 = true := by decide +kernel
theorem b4Grid_koutO_2 : b4CheckGridPair (b4GridBinsO.drop 128) b4BinTable 1 296000000000000000 = true := by decide +kernel

end ReverseBrunnMinkowskiLB
