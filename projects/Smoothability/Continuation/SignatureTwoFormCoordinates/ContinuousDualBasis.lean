/-
Authors: Jack McCarthy
-/
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! The original continuous dual basis, with finite dimension derived from the supplied basis. -/

noncomputable section

namespace Module.Basis

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [Fintype ι]

open Classical in
/-- The original algebraic dual basis mapped into the actual continuous dual. -/
def cDualBasis (b : Module.Basis ι 𝕜 E) : Module.Basis ι 𝕜 (E →L[𝕜] 𝕜) := by
  letI := b.finiteDimensional_of_finite
  exact b.dualBasis.map LinearMap.toContinuousLinearMap

/-- The continuous dual basis has the original coordinate function as its value. -/
theorem cDualBasis_apply (b : Module.Basis ι 𝕜 E) (i : ι) (x : E) :
    b.cDualBasis i x = b.repr x i := by
  classical
  change b.dualBasis i x = _
  exact b.dualBasis_apply i x

/-- The original algebraic and continuous dual basis values agree. -/
theorem cDualBasis_apply_dualBasis [DecidableEq ι]
    (b : Module.Basis ι 𝕜 E) (i : ι) (x : E) :
    b.cDualBasis i x = b.dualBasis i x :=
  (cDualBasis_apply b i x).trans (b.dualBasis_apply i x).symm

@[simp]
theorem cDualBasis_apply_self [DecidableEq ι] (b : Module.Basis ι 𝕜 E) (i j : ι) :
    b.cDualBasis i (b j) = if i = j then (1 : 𝕜) else 0 := by
  simp only [cDualBasis_apply, b.repr_self, Finsupp.single_apply, eq_comm]

end Module.Basis
