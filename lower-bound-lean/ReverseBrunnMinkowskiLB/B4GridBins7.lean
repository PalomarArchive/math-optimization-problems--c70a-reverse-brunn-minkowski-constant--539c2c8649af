module

public import ReverseBrunnMinkowskiLB.B4GridData
import ReverseBrunnMinkowskiLB.B4GridBins3

@[expose] public section

namespace ReverseBrunnMinkowskiLB

theorem b4CheckBins_7 : b4CheckBinSliceAux b4SegsLit ((b4CGridTable.drop 210).take 27) ((b4BinTable.drop 210).take 26) = true := by decide +kernel

end ReverseBrunnMinkowskiLB
