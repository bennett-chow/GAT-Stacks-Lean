/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingKernelCompactEntropy
import RicciFlow.Bamler.Entropy.NashBasepoint
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Continuous observations of the physical kernel with varying pole time

An observable may be singular where the kernel vanishes. Only its product
with the kernel must extend continuously at the limiting positive age.
This includes the potential and its square, with their actual normalization.
-/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
open RicciFlow.Bamler.Entropy
namespace RicciFlow.VolumeDichotomy
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [CompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- On compact chart tests of arbitrary boundary mass, a space-time dependent
density profile with a continuous weighted extension has the predicted limit
along the original moving poles. -/
theorem closedKernel_observation_on_moving_compact_chart
    (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (K : ℕ → KernelFunction N)
    {s t : ℝ} (hst : s < t) (T : ℕ → ℝ) (hT : Tendsto T atTop (𝓝 t)) (x : ℕ → N)
    (e : ℕ → M → N) (he : ∀ i, IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ (e i))
    (hi : ∀ i, Injective (e i)) (g₀ : SmoothRiemannianMetric (𝓡 d) M)
    (hg : MetricCInfConvergenceOnCompacts (fun i => localPullMetric (g i s) (e i) (he i)) g₀ g₀)
    (k : M → ℝ) (hk : ∀ᶠ i in atTop, Continuous (fun y => K i (x i) (T i) y s) ∧
      ∀ y, 0 ≤ K i (x i) (T i) y s)
    (hc : TendstoLocallyUniformly (fun i y => K i (x i) (T i) (e i y) s) k atTop)
    (G : ℝ → ℝ → ℝ) (w : ℝ × ℝ → ℝ)
    (hwt : ∀ z, ContinuousAt w (t, z)) (hw : ∀ T, s < T → Continuous (fun z => w (T, z)))
    (law : ∀ T, s < T → ∀ z, 0 ≤ z → w (T, z) = z * G T z)
    {C : Set M} (hC : IsCompact C) :
    Tendsto (fun i => ∫ y in e i '' C, G (T i) (K i (x i) (T i) y s)
      ∂conjugateKernelMeasure (g i) (K i) (T i) (x i) s) atTop
      (𝓝 (∫ y in C, w (t, k y) ∂riemannianVolumeMeasure (𝓡 d) M g₀)) := by
  let F i (y : M) := K i (x i) (T i) (e i y) s
  let m i := localPullMetric (g i s) (e i) (he i)
  have late := hT.eventually (Ioi_mem_nhds hst)
  have hF : ∀ᶠ i in atTop, Continuous (F i) :=
    hk.mono fun i h => h.1.comp (he i).contMDiff.continuous
  have hkc := hc.continuous hF.frequently
  have hlim : TendstoLocallyUniformly (fun i y => w (T i, F i y)) (fun y => w (t, k y)) atTop := by
    apply tendstoLocallyUniformly_iff_filter.mpr
    intro z
    let l : Filter (ℕ × M) := atTop ×ˢ 𝓝 z
    have h₁ : Tendsto (fun q : ℕ × M => k q.2) l (𝓝 (k z)) :=
      hkc.continuousAt.tendsto.comp tendsto_snd
    have h₂ : Tendsto (fun q : ℕ × M => F q.1 q.2) l (𝓝 (k z)) :=
      h₁.congr_uniformity (tendstoLocallyUniformly_iff_filter.mp hc z)
    have a := (hwt (k z)).tendsto.comp (tendsto_const_nhds.prodMk_nhds h₁)
    have b := (hwt (k z)).tendsto.comp ((hT.comp tendsto_fst).prodMk_nhds h₂)
    exact (a.prodMk_nhds b).mono_right (nhds_le_uniformity _)
  have cont := (late.and hF).mono fun i h => (hw _ h.1).comp h.2
  apply (closedLine_signed_chart_integral_tendsto m g₀ (fun B hB => hg B hB 0)
    _ _ cont hlim hC).congr'
  filter_upwards [hk, late] with i h hl
  let emb : _root_.Topology.IsOpenEmbedding (e i) :=
    .of_continuous_injective_isOpenMap (he i).contMDiff.continuous (hi i) (he i).isOpenMap
  have hB := (hC.image emb.continuous).measurableSet
  have hmap := riemannianVolumeMeasure_map_restrict_of_injective_local_isometry (m i) (g i s)
    (e i) (he i) (hi i) (fun y v w => localPullMetric_inner (g i s) (e i) (he i) y v w) C
  rw [conjugateKernelMeasure_of_lt _ _ hl, setIntegral_withDensity_eq_setIntegral_toReal_smul
    (μ := sliceVolume (g i) s) (f := fun y : N => ENNReal.ofReal (K i (x i) (T i) y s))
    (ENNReal.continuous_ofReal.comp h.1).measurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)
    (fun y => G (T i) (K i (x i) (T i) y s)) hB]
  change _ = ∫ y, _ ∂(riemannianVolumeMeasure 𝓘(ℝ, E) N (g i s)).restrict (e i '' C)
  rw [← hmap, emb.measurableEmbedding.integral_map]
  apply integral_congr_ae
  filter_upwards with y
  simpa only [Function.comp_apply, F, ENNReal.toReal_ofReal (h.2 _), smul_eq_mul] using
    law (T i) hl (F i y) (h.2 (e i y))

end RicciFlow.VolumeDichotomy
