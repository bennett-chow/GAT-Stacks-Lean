/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelUniqueness
import RicciFlow.Analysis.Heat.EvolvingKernelRestriction
import RicciFlow.Bamler.Entropy.Nash

/-! # Actual density agreement on overlapping heat-kernel slabs

The contracts need not control either density outside its own slab. Comparison
of the actual heat evolutions on the overlap identifies both densities there,
including positive-gap pairs at the outer terminal endpoints.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Two original heat kernels agree on their genuine common time domain.
Only the original heat-solution contracts are used; no metric extension,
global kernel or equality at artificial diagonal values is assumed. -/
theorem IsEvolvingHeatKernel.eqOn_overlap
    {g : ℝ → SmoothRiemannianMetric I M} {K L : KernelFunction M} {a b c d : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hL : IsEvolvingHeatKernel g c d L) :
    EqOn (kernelUncurry K) (kernelUncurry L) (kernelDomain M (max a c) (min b d)) := by
  apply kernel_eqOn_of_solvesContinuousData g
  · intro s t has hst htb x
    exact hK.smooth.continuous_earlier ((le_max_left _ _).trans has) hst
      (htb.trans (min_le_left _ _)) x
  · intro s t hcs hst htd x
    exact hL.smooth.continuous_earlier ((le_max_right _ _).trans hcs) hst
      (htd.trans (min_le_right _ _)) x
  · intro s hs φ hφ
    exact (hK.solvesContinuousData s
      ⟨(le_max_left _ _).trans hs.1, hs.2.trans_le (min_le_left _ _)⟩ φ hφ).mono
        (min_le_left _ _)
  · intro s hs φ hφ
    exact (hL.solvesContinuousData s
      ⟨(le_max_right _ _).trans hs.1, hs.2.trans_le (min_le_right _ _)⟩ φ hφ).mono
        (min_le_right _ _)

omit [I.Boundaryless] in
/-- Agreement of an actual pole density preserves the original normalized
pointed Nash entropy, with the same earlier metric and reference time. -/
theorem pointedNashEntropy_eq_of_kernel_row_eq
    (g : ℝ → SmoothRiemannianMetric I M) {K L : KernelFunction M}
    {s t : ℝ} {p : M} (h : ∀ y, K p t y s = L p t y s) :
    RicciFlow.Bamler.Entropy.pointedNashEntropy g K s t p =
      RicciFlow.Bamler.Entropy.pointedNashEntropy g L s t p := by
  unfold RicciFlow.Bamler.Entropy.pointedNashEntropy
  simp only [h]

omit [I.Boundaryless] in
/-- Agreement of a pole density preserves its actual conjugate measure.
The equal-time Dirac case requires no off-domain density comparison. -/
theorem conjugateKernelMeasure_eq_of_kernel_row_eq
    (g : ℝ → SmoothRiemannianMetric I M) {K L : KernelFunction M}
    {s t : ℝ} {p : M} (h : ∀ y, K p t y s = L p t y s) :
    conjugateKernelMeasure g K t p s = conjugateKernelMeasure g L t p s := by
  unfold conjugateKernelMeasure
  simp only [h]

end RicciFlow.Analysis.Heat.Evolving
