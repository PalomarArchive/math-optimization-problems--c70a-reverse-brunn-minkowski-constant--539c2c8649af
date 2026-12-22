module

public import ReverseBrunnMinkowskiLB.B4GridData

@[expose] public section

namespace ReverseBrunnMinkowskiLB

theorem b4CheckBins_1 : b4CheckBinSliceAux b4SegsLit ((b4CGridTable.drop 30).take 31) ((b4BinTable.drop 30).take 30) = true := by decide +kernel

end ReverseBrunnMinkowskiLB
