/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.WeightedEnergy.CompactLipschitzSpatial
import RicciFlow.Analysis.Sobolev.MovingGradientEnergy
import RicciFlow.Analysis.Integration.Measure.MovingVolumeCompactTests

/-! # Original time-face continuity of local mass, error and dissipation -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem closed_interval_cutoff_energy_continuous
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b C L : ℝ} (hg : LocallySmoothOn g (Icc a b)) (hL : 0 < L)
    {w : M → ℝ}
    (hw : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (w ∘ (extChartAt I α).symm)) (hwc : HasCompactSupport w)
    (u : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (hlower : ∀ t ∈ Icc a b, ∀ x ∈ tsupport w, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * (g t).inner x v v)
    (hupper : ∀ t ∈ Icc a b, ∀ x ∈ tsupport w, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ L * q.inner x v v) :
    ContinuousOn (fun t => ∫ x, u t x ^ 2 * (g t).inner x
      (gradientFun (g t) w x) (gradientFun (g t) w x)
      ∂riemannianVolumeMeasure I M (g t)) (Icc a b) := by
  let T := Icc a b
  have hmap : Continuous (fun z : T × M => ((z.1 : ℝ), z.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have huc : Continuous (fun z : T × M => u z.1 z.2) :=
    hu.comp_continuous hmap (fun z => ⟨z.1.property, mem_univ z.2⟩)
  have hgram (α : M) (i j : Fin (Module.finrank ℝ E)) :
      ContinuousOn (fun z : T × M => chartGramMatrix (g z.1) α z.2 i j)
        (univ ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
    ((DifferentialGeometry.Geometry.Curvature.chartGramMatrix_joint_contMDiffOn
      g (Icc a b) hg.contMDiffOn α i j).continuousOn).comp
      hmap.continuousOn (fun z hz => ⟨z.1.property, hz.2⟩)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod hwc).exists_bound_of_continuousOn
    ((hu.pow 2).mono (prod_mono_right (subset_univ _)))
  have hφ : Continuous (Function.uncurry (fun (t : T) x => u t x ^ 2)) := by
    exact (huc.pow 2).congr (fun _ => rfl)
  obtain ⟨_, hecont⟩ := Sobolev.continuous_integral_moving_gradient_energy q
    (fun t : T => g t) hgram hw hwc hφ hL (le_max_right B 0)
    (fun t x hx v => hlower t t.property x hx v)
    (fun t x hx v => hupper t t.property x hx v)
    (fun t x hx => (hB (t, x) ⟨t.property, hx⟩).trans (le_max_left B 0))
  exact continuousOn_iff_continuous_domRestrict.mpr hecont

/-- Local mass, cutoff error and full product-gradient dissipation are continuous
on the original closed time interval. The fixed cutoff is only locally Lipschitz;
no global volume or solution bound is imposed. The continuity of the actual
Laplacian is qualitative and does not enter the energy constants. -/
theorem local_energy_continuousOn_closed_interval
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b C L : ℝ} (hg : LocallySmoothOn g (Icc a b)) (hL : 0 < L)
    {w : M → ℝ}
    (hw : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (w ∘ (extChartAt I α).symm)) (hw0 : ∀ x, 0 ≤ w x) (hwc : HasCompactSupport w)
    (u : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ))
    (hs : ∀ t ∈ Icc a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hlap : ContinuousOn (fun z : ℝ × M =>
      laplacian (LeviCivita (g z.1)) (g z.1) (u z.1) z.2) (Icc a b ×ˢ univ))
    (hlower : ∀ t ∈ Icc a b, ∀ x ∈ tsupport w, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * (g t).inner x v v)
    (hupper : ∀ t ∈ Icc a b, ∀ x ∈ tsupport w, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ L * q.inner x v v) :
    ContinuousOn (fun t => ∫ x, w x ^ 2 * u t x ^ 2
      ∂riemannianVolumeMeasure I M (g t)) (Icc a b) ∧
    ContinuousOn (fun t => ∫ x, u t x ^ 2 * (g t).inner x
      (gradientFun (g t) w x) (gradientFun (g t) w x)
      ∂riemannianVolumeMeasure I M (g t)) (Icc a b) ∧
    ContinuousOn (fun t => ∫ x, (g t).inner x
      (gradientFun (g t) (fun y => u t y * w y) x)
      (gradientFun (g t) (fun y => u t y * w y) x)
      ∂riemannianVolumeMeasure I M (g t)) (Icc a b) ∧
    (∀ t ∈ Icc a b, Integrable (fun x => (g t).inner x
      (gradientFun (g t) (fun y => u t y * w y) x)
      (gradientFun (g t) (fun y => u t y * w y) x))
      (riemannianVolumeMeasure I M (g t))) := by
  have hwcont := Sobolev.continuous_of_chart_locallyLipschitz hw
  have hwjoint : ContinuousOn (fun z : ℝ × M => w z.2) (Icc a b ×ˢ univ) :=
    (hwcont.comp continuous_snd).continuousOn
  have hmass := Integration.Measure.continuousOn_integral_moving_volume_compact hg q
    (τ := id) continuousOn_id (fun _ h => h)
    (F := fun t x => w x ^ 2 * u t x ^ 2)
    (((hwjoint.pow 2).mul (hu.pow 2)).congr (fun _ _ => rfl)) hwc
    (fun _ _ x hx => by
      simp only [image_eq_zero_of_notMem_tsupport hx, zero_pow (by decide : 2 ≠ 0), zero_mul])
  have hpair := Integration.Measure.continuousOn_integral_moving_volume_compact hg q
    (τ := id) continuousOn_id (fun _ h => h)
    (F := fun t x => w x ^ 2 * u t x * laplacian (LeviCivita (g t)) (g t) (u t) x)
    ((((hwjoint.pow 2).mul hu).mul hlap).congr (fun _ _ => rfl)) hwc
    (fun _ _ x hx => by
      simp only [image_eq_zero_of_notMem_tsupport hx, zero_pow (by decide : 2 ≠ 0), zero_mul])
  have herror := closed_interval_cutoff_energy_continuous q g hg hL hw hwc u hu hlower hupper
  refine ⟨hmass, herror, ?_, ?_⟩
  · apply (herror.sub hpair).congr
    intro t ht
    have he := weighted_spatial_square_of_compact_locallyLipschitz
      (g t) w (u t) hw hw0 hwc (hs t ht)
    dsimp only [Pi.sub_apply, id]
    linarith only [he]
  · intro t ht
    exact Sobolev.integrable_gradient_energy_of_chart_locallyLipschitz (g t)
      (f := fun y => u t y * w y)
      (fun α => RicciFlow.Analysis.Manifold.locallyLipschitzOn_scalarOnE_mul α (hs t ht) (hw α))
      hwc.mul_left

end RicciFlow.Analysis.Parabolic
