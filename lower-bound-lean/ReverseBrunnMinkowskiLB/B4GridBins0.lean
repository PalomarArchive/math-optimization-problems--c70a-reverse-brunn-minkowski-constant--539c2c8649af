module

public import ReverseBrunnMinkowskiLB.B4GridData

@[expose] public section

namespace ReverseBrunnMinkowskiLB

theorem b4CheckBins_0 : b4CheckBinSliceAux b4SegsLit ((b4CGridTable.drop 0).take 31) ((b4BinTable.drop 0).take 30) = true := by decide +kernel

end ReverseBrunnMinkowskiLB
