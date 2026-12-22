module

public import ReverseBrunnMinkowskiLB.B4GridData
import ReverseBrunnMinkowskiLB.B4GridBins0

@[expose] public section

namespace ReverseBrunnMinkowskiLB

theorem b4CheckBins_2 : b4CheckBinSliceAux b4SegsLit ((b4CGridTable.drop 60).take 31) ((b4BinTable.drop 60).take 30) = true := by decide +kernel

end ReverseBrunnMinkowskiLB
