module

public import ReverseBrunnMinkowskiLB.B4GridData
import ReverseBrunnMinkowskiLB.B4GridPairs3

@[expose] public section

namespace ReverseBrunnMinkowskiLB

theorem b4CheckBins_4 : b4CheckBinSliceAux b4SegsLit ((b4CGridTable.drop 120).take 31) ((b4BinTable.drop 120).take 30) = true := by decide +kernel

end ReverseBrunnMinkowskiLB
