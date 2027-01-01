/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedLineSignedTestIntegral
import RicciFlow.Bamler.Entropy.NashBasepoint
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Pointed Nash potential on compact sets of the prescribed moving-kernel chart -/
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

/-- Convergence of the actual kernel on a moving chart gives convergence of
the signed normalized logarithmic potential on the image of each compact
set. The limit density is permitted to vanish. -/
theorem closedKernel_potential_on_moving_compact_chart
    (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N) (K : ℕ → KernelFunction N)
    {s t : ℝ} (hst : s < t) (x : ℕ → N)
    (e : ℕ → M → N) (he : ∀ i, IsLocalDiffeomorph (𝓡 d) 𝓘(ℝ, E) ∞ (e i))
    (hi : ∀ i, Injective (e i)) (g₀ : SmoothRiemannianMetric (𝓡 d) M)
    (hg : MetricCInfConvergenceOnCompacts (fun i => localPullMetric (g i s) (e i) (he i)) g₀ g₀)
    (k : M → ℝ) (hk : ∀ᶠ i in atTop, Continuous (fun y => K i (x i) t y s) ∧
      ∀ y, 0 ≤ K i (x i) t y s)
    (hc : TendstoLocallyUniformly (fun i y => K i (x i) t (e i y) s) k atTop)
    {C : Set M} (hC : IsCompact C) :
    let A := (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (t-s))
    Tendsto (fun i => ∫ y in e i '' C, kernelPotential (g i) (K i) s t (x i) y
      ∂conjugateKernelMeasure (g i) (K i) t (x i) s) atTop
      (𝓝 (∫ y in C, Real.negMulLog (k y) - A * k y ∂riemannianVolumeMeasure (𝓡 d) M g₀)) := by
  intro A
  let G (z : ℝ) := Real.negMulLog z - A * z
  have hG : Continuous G := Real.continuous_negMulLog.sub (continuous_const.mul continuous_id)
  let F i (y : M) := K i (x i) t (e i y) s
  let m i := localPullMetric (g i s) (e i) (he i)
  have hF : ∀ᶠ i in atTop, Continuous (F i) :=
    hk.mono fun i h => h.1.comp (he i).contMDiff.continuous
  have hkc := hc.continuous hF.frequently
  have hlim : TendstoLocallyUniformly (fun i y => G (F i y)) (fun y => G (k y)) atTop := by
    apply tendstoLocallyUniformly_iff_filter.mpr
    intro z
    let l : Filter (ℕ × M) := atTop ×ˢ 𝓝 z
    have h₁ : Tendsto (fun q : ℕ × M => k q.2) l (𝓝 (k z)) :=
      hkc.continuousAt.tendsto.comp tendsto_snd
    have h₂ : Tendsto (fun q : ℕ × M => F q.1 q.2) l (𝓝 (k z)) :=
      h₁.congr_uniformity (tendstoLocallyUniformly_iff_filter.mp hc z)
    exact ((hG.continuousAt.tendsto.comp h₁).prodMk_nhds
      (hG.continuousAt.tendsto.comp h₂)).mono_right (nhds_le_uniformity _)
  apply (closedLine_signed_chart_integral_tendsto m g₀ (fun B hB => hg B hB 0)
    _ _ (hF.mono fun _ h => hG.comp h) hlim hC).congr'
  filter_upwards [hk] with i h
  let emb : _root_.Topology.IsOpenEmbedding (e i) :=
    .of_continuous_injective_isOpenMap (he i).contMDiff.continuous (hi i) (he i).isOpenMap
  have hB := (hC.image emb.continuous).measurableSet
  have hmap := riemannianVolumeMeasure_map_restrict_of_injective_local_isometry (m i) (g i s)
    (e i) (he i) (hi i) (fun y v w => localPullMetric_inner (g i s) (e i) (he i) y v w) C
  rw [conjugateKernelMeasure_of_lt _ _ hst, setIntegral_withDensity_eq_setIntegral_toReal_smul
    (μ := sliceVolume (g i) s) (f := fun y : N => ENNReal.ofReal (K i (x i) t y s))
    (ENNReal.continuous_ofReal.comp h.1).measurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)
    (kernelPotential (g i) (K i) s t (x i)) hB]
  change _ = ∫ y, _ ∂(riemannianVolumeMeasure 𝓘(ℝ, E) N (g i s)).restrict (e i '' C)
  rw [← hmap, emb.measurableEmbedding.integral_map]
  apply integral_congr_ae
  filter_upwards with y
  simp only [Function.comp_apply, G, F, Real.negMulLog_def, kernelPotential,
    ENNReal.toReal_ofReal (h.2 _), smul_eq_mul, A]
  ring

end RicciFlow.VolumeDichotomy
