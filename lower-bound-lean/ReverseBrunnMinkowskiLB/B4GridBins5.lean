module

public import ReverseBrunnMinkowskiLB.B4GridData
import ReverseBrunnMinkowskiLB.B4GridBins1

@[expose] public section

namespace ReverseBrunnMinkowskiLB

theorem b4CheckBins_5 : b4CheckBinSliceAux b4SegsLit ((b4CGridTable.drop 150).take 31) ((b4BinTable.drop 150).take 30) = true := by decide +kernel

end ReverseBrunnMinkowskiLB
