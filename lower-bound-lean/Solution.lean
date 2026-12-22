module

public import ReverseBrunnMinkowskiLB.DisjointPrismBridge


@[expose] public section

namespace ReverseBrunnMinkowskiLB

theorem reverse_brunn_minkowski_ge (C : ℝ) (hC : AdmissibleRBM C) :
    (120281 : ℝ) / 100000 ≤ C :=
  reverse_brunn_minkowski_ge_main C hC

end ReverseBrunnMinkowskiLB
