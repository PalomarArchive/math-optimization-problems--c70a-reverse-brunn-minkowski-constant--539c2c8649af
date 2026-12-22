module

public import ReverseBrunnMinkowskiLB.B4GridData
import ReverseBrunnMinkowskiLB.B4GridPairs0

@[expose] public section

namespace ReverseBrunnMinkowskiLB

theorem b4CheckBins_3 : b4CheckBinSliceAux b4SegsLit ((b4CGridTable.drop 90).take 31) ((b4BinTable.drop 90).take 30) = true := by decide +kernel

end ReverseBrunnMinkowskiLB
