/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelCongr

/-! # Locality of the full heat-kernel contract in its density

Only equality on the genuine positive-gap kernel domain is used. In
particular, no equality is asserted for meaningless off-domain values.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Physical-domain equality of two densities gives equality of their
actual evolutions, including the common equal-time initial value. -/
theorem kernelEvolution_congr_kernel (g : ℝ → SmoothRiemannianMetric I M)
    {K L : KernelFunction M} {a b s t : ℝ}
    (he : EqOn (kernelUncurry L) (kernelUncurry K) (kernelDomain M a b))
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (φ : M → ℝ) (x : M) :
    kernelEvolution g L s φ t x = kernelEvolution g K s φ t x := by
  classical
  by_cases hts : t = s
  · subst t
    rw [kernelEvolution_self, kernelEvolution_self]
  have hst' : s < t := lt_of_le_of_ne hst (Ne.symm hts)
  simp only [kernelEvolution, ite_eq_right hts]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => congrArg (fun q => q * φ y)
    (he (x := ((t, x), (s, y))) ⟨has, hst', htb⟩))

end RicciFlow.Analysis.Heat.Evolving
