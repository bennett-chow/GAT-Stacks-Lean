/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure
import RicciFlow.Analysis.Heat.Evolving.KernelUniqueness
import Mathlib.Topology.Compactness.Compact

/-! # Uniform relative kernel control at the actual terminal face

The supplied kernel is continuous and positive on every compact positive-gap
band. Compactness makes its relative upper comparison uniform in the earlier
time and spatial sample when the pole time approaches the original terminal
face from below. No smooth extension of the metric past that face is used.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Uniform relative density control on a fixed compact earlier-time band,
including its outer endpoint if it equals the original kernel start. -/
theorem IsEvolvingHeatKernel.eventually_kernel_le_mul_on_compact_band
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b u v T weightFactor : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hau : a ≤ u) (hvT : v < T) (hTb : T ≤ b)
    (hweightFactor : 1 < weightFactor) (p : M) :
    ∀ᶠ T' in 𝓝[≤] T, ∀ s ∈ Icc u v, ∀ y, K p T' y s ≤ weightFactor * K p T y s := by
  let w := (v + T) / 2
  have hvw : v < w := by dsimp only [w]; linarith only [hvT]
  have hwT : w < T := by dsimp only [w]; linarith only [hvT]
  let : CompactSpace (Icc u v) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hk : ContinuousOn (fun q : ℝ × ((Icc u v) × M) => K p q.1 q.2.2 q.2.1)
      (Icc w T ×ˢ univ) :=
    hK.smooth.continuousOn.comp
      (show Continuous (fun q : ℝ × ((Icc u v) × M) => ((q.1, p), ((q.2.1 : ℝ), q.2.2))) from
        by fun_prop).continuousOn
      (fun q hq => ⟨hau.trans q.2.1.property.1,
        q.2.1.property.2.trans_lt (hvw.trans_le hq.1.1), hq.1.2.trans hTb⟩)
  have hbase : Continuous (fun q : ℝ × ((Icc u v) × M) => K p T q.2.2 q.2.1) :=
    hK.smooth.continuousOn.comp_continuous
      (show Continuous (fun q : ℝ × ((Icc u v) × M) => ((T, p), ((q.2.1 : ℝ), q.2.2))) from
        by fun_prop)
      (fun q => ⟨hau.trans q.2.1.property.1, q.2.1.property.2.trans_lt hvT, hTb⟩)
  have hdiff : ContinuousOn (fun q : ℝ × ((Icc u v) × M) =>
      K p q.1 q.2.2 q.2.1 - weightFactor * K p T q.2.2 q.2.1) (Icc w T ×ˢ univ) :=
    hk.sub (continuousOn_const.mul hbase.continuousOn)
  have hevent : ∀ᶠ T' in 𝓝 T, ∀ z ∈ (univ : Set ((Icc u v) × M)),
      T' ∈ Icc w T → K p T' z.2 z.1 < weightFactor * K p T z.2 z.1 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro z _
    have hpos := hK.positive (z.1 : ℝ) T (hau.trans z.1.property.1)
      (z.1.property.2.trans_lt hvT) hTb p z.2
    have hlt : K p T z.2 z.1 - weightFactor * K p T z.2 z.1 < 0 := by
      have hh := mul_lt_mul_of_pos_right hweightFactor hpos
      linarith only [hh]
    have hh := (hdiff (T, z) ⟨⟨hwT.le, le_rfl⟩, mem_univ _⟩).eventually (gt_mem_nhds hlt)
    rw [eventually_nhdsWithin_iff] at hh
    filter_upwards [hh] with q hq hqtime
    exact sub_neg.mp (hq ⟨hqtime, mem_univ _⟩)
  filter_upwards [nhdsWithin_le_nhds hevent,
    nhdsWithin_le_nhds (eventually_gt_nhds hwT), self_mem_nhdsWithin] with T' hbound hwT' hT'T
  intro s hs y
  exact (hbound (⟨s, hs⟩, y) (mem_univ _) ⟨hwT'.le, hT'T⟩).le

/-- The same endpoint comparison holds for the actual conjugate measures,
relative to the SAME earlier Riemannian volume at every time in the band. -/
theorem IsEvolvingHeatKernel.eventually_conjugateKernelMeasure_le_smul_on_compact_band
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b u v T weightFactor : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hau : a ≤ u) (hvT : v < T) (hTb : T ≤ b)
    (hweightFactor : 1 < weightFactor) (p : M) :
    ∀ᶠ T' in 𝓝[≤] T, ∀ s ∈ Icc u v,
      conjugateKernelMeasure g K T' p s ≤
        ENNReal.ofReal weightFactor • conjugateKernelMeasure g K T p s := by
  have hw : v < T := hvT
  filter_upwards [hK.eventually_kernel_le_mul_on_compact_band hau hvT hTb hweightFactor p,
    nhdsWithin_le_nhds (eventually_gt_nhds hw)] with T' hbound hvT'
  intro s hs
  have hsT : s < T := hs.2.trans_lt hvT
  have hsT' : s < T' := hs.2.trans_lt hvT'
  have hcont : Continuous (fun y => ENNReal.ofReal (K p T y s)) :=
    ENNReal.continuous_ofReal.comp (hK.smooth.continuous_earlier (hau.trans hs.1) hsT hTb p)
  rw [conjugateKernelMeasure_of_lt g K hsT', conjugateKernelMeasure_of_lt g K hsT,
    ← withDensity_smul (ENNReal.ofReal weightFactor) hcont.measurable]
  apply withDensity_mono
  exact Eventually.of_forall fun y => by
    change ENNReal.ofReal (K p T' y s) ≤ ENNReal.ofReal weightFactor * ENNReal.ofReal (K p T y s)
    rw [← ENNReal.ofReal_mul (by linarith only [hweightFactor] : 0 ≤ weightFactor)]
    exact ENNReal.ofReal_le_ofReal (hbound s hs y)

end RicciFlow.Analysis.Heat.Evolving
