import Mathlib.Analysis.Normed.Operator.Fredholm.Open
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic.Linter

/-! Constant-index strata are open and closed for a continuous Fredholm
family. A global fixed-rank model is only needed on each such stratum. -/

namespace IndexTheory.FredholmOrientation.IndexStrata

open Set Topology

variable {𝕜 B E F : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The actual analytic index gives clopen strata without any connectedness
or local compactness hypothesis on the parameter space. -/
theorem isClopen_stratum (D : B → E →L[𝕜] F) (hD : Continuous D)
    (hf : ∀ b, (D b).IsFredholm) (k : ℤ) :
    IsClopen {b | (D b).toLinearMap.index = k} := by
  have hi : Continuous (fun b => (D b).toLinearMap.index) :=
    continuous_iff_continuousAt.mpr (fun b => (hf b).index_continuousAt.comp hD.continuousAt)
  exact ((IsLocallyConstant.iff_continuous _).mpr hi).isClopen_fiber k

end IndexTheory.FredholmOrientation.IndexStrata

#lint- only unusedArguments simpNF checkType synTaut
