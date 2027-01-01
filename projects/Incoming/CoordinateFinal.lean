/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu connected-fiber argument.
-/
import ChooseLinear
import CoordinateConnected

/-! # The closed fiber in homogeneous coordinates -/

namespace MMPCheck
attribute [local instance] MvPolynomial.gradedAlgebra

/-- For homogeneous coordinates over a normal Noetherian domain containing an
infinite field, the closed fiber of the graph closure is preconnected. -/
theorem coordinate_closed_fiber (K : Type*) [Field K] [Infinite K] {R ι : Type*}
    [CommRing R] [Algebra K R] [IsNoetherianRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Finite ι] (a : ι → R) (I : Ideal R) (hI : I.IsMaximal) :
    IsPreconnected (coordinateFiber a I) :=
  coordinate_preconnected a I hI (choose_linear_form K)

end MMPCheck
