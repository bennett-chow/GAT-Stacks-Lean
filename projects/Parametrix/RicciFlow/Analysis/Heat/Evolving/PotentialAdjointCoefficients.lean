/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.PotentialCoefficientOperations
import RicciFlow.Analysis.Heat.Evolving.VolumeRateWithinSmooth
import RicciFlow.Analysis.Heat.Evolving.VolumeRateWithinCongr
import RicciFlow.Geometry.Metric.Family.Extension

/-!
# Actual closed-slab reverse-adjoint coefficients about any constant

The reverse potential uses the actual within-time volume rate. Local smooth
extensions at both faces follow from a constructed metric collar.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Parabolic DifferentialGeometry.Geometry.Riemannian
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
/-- Metric reversal about an arbitrary constant preserves the exact original
local extension hypothesis, including the two closed time faces. -/
theorem MetricFamilyLocallySmoothOn.reverse
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (c : ℝ) :
    MetricFamilyLocallySmoothOn (fun r => g (c - r)) (c - b) (c - a) := by
  let f : ℝ × M → ℝ × M := fun p => (c - p.1, p.2)
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ f :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have hmaps (p : ℝ × M) (hp : p ∈ Icc (c - b) (c - a) ×ˢ univ) :
      f p ∈ Icc a b ×ˢ univ :=
    ⟨⟨by dsimp [f]; linarith [hp.1.2], by dsimp [f]; linarith [hp.1.1]⟩, hp.2⟩
  intro p hp
  obtain ⟨U, hU, l, hl, he⟩ := hg (f p) (hmaps p hp)
  exact ⟨f ⁻¹' U, hf.continuous.continuousAt.preimage_mem_nhds hU,
    fun p => l (f p), hl.comp hf.contMDiffOn (fun _ h => h),
    fun q hq hqs => he (f q) hq (hmaps q hqs)⟩

/-- The actual original endpoint-safe volume rate has local smooth scalar
extensions through both faces of every nondegenerate closed slab. -/
theorem volumeRateWithin_potentialLocallySmoothOn
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn g a b) :
    PotentialLocallySmoothOn (I := I) (volumeRateWithin g a b) a b := by
  obtain ⟨ε, hε, G, hG, he⟩ := exists_contMDiffOn_metric_family_extension a b hab.le g hg
  have hsub : Icc a b ⊆ Ioo (a - ε) (b + ε) := by
    intro r hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hv := contMDiffOn_half_traceTimeDerivMetric (g a) G isOpen_Ioo hG
  intro p hp
  refine ⟨Ioo (a - ε) (b + ε) ×ˢ univ,
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hsub hp.1, hp.2⟩,
    fun q => (1 / 2) * traceTimeDerivMetric I G q.1 q.2, hv, ?_⟩
  intro q _ hq
  change (1 / 2) * traceTimeDerivMetric I G q.1 q.2 = _
  rw [← volumeRateWithin_eq_half_trace_of_smooth_collar G isOpen_Ioo hG hab hsub hq.1 q.2,
    volumeRateWithin_congr_metric he hq.1 q.2]

/-- The actual reverse-adjoint potential is locally smooth on the reversed
closed slab for every choice of reversal constant. -/
theorem potentialLocallySmoothOn_reverse_adjoint
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    (hab : a < b) (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : PotentialLocallySmoothOn (I := I) Q a b) (c : ℝ) :
    PotentialLocallySmoothOn (I := I)
      (fun r x => Q (c - r) x - volumeRateWithin g a b (c - r) x) (c - b) (c - a) :=
  (hQ.sub (volumeRateWithin_potentialLocallySmoothOn hab hg)).reverse c

end RicciFlow.Analysis.Heat.Evolving
