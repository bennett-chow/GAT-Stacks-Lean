/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Analysis.Heat.Evolving.KernelParabolicScaling

/-!
# The same full interval kernel under parabolic scaling

Every admitted closed subinterval of the exact scaled original time set
pulls back to an admitted original closed subinterval. The full closed-slab
scaling theorem therefore applies to one identical explicit rescaled kernel
on all restrictions. No replacement kernel or domain extension is used.
-/

set_option autoImplicit false
noncomputable section

open Set Manifold DifferentialGeometry
open RicciFlow.Analysis.Calculus
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The same explicit rescaled kernel satisfies the full contract on the
exact inverse-affine image of the original time set. The actual original
local endpoint regularity supplies every admitted closed restriction.
No order-connectivity or nonempty time interval is required. -/
theorem IsEvolvingHeatKernelOn.parabolic_rescale
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernelOn g J K)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J)
    (c : ℝ) (hc : 0 < c) (t₀ : ℝ) :
    IsEvolvingHeatKernelOn (rescaledMetricFamily g c hc t₀)
      ((fun t => t₀ + t / c) ⁻¹' J)
      (rescaledKernel (Module.finrank ℝ E) K c t₀) := by
  intro a b hab hsub
  let e := parabolicTime c hc t₀
  have hab' : e.symm a < e.symm b := e.symm.strictMono hab
  have hsub' : Icc (e.symm a) (e.symm b) ⊆ J := by
    intro t ht
    have ht' : e t ∈ Icc a b :=
      ⟨e.symm_apply_le.mp ht.1, e.le_symm_apply.mp ht.2⟩
    have hj := hsub ht'
    change e.symm (e t) ∈ J at hj
    simpa only [OrderIso.symm_apply_apply] using hj
  have hs := isEvolvingHeatKernel_parabolic_rescale
    (hK (e.symm a) (e.symm b) hab' hsub') hab'
    (metricFamilyLocallySmoothOn_of_locallySmoothOn hg hsub') c hc t₀
  change IsEvolvingHeatKernel (rescaledMetricFamily g c hc t₀)
    (e (e.symm a)) (e (e.symm b))
    (rescaledKernel (Module.finrank ℝ E) K c t₀) at hs
  simpa only [OrderIso.apply_symm_apply] using hs

end RicciFlow.Analysis.Heat.Evolving
