module

public import ReverseBrunnMinkowskiLB.B4GridData
import ReverseBrunnMinkowskiLB.B4GridBins2

@[expose] public section

namespace ReverseBrunnMinkowskiLB

theorem b4CheckBins_6 : b4CheckBinSliceAux b4SegsLit ((b4CGridTable.drop 180).take 31) ((b4BinTable.drop 180).take 30) = true := by decide +kernel

end ReverseBrunnMinkowskiLB
