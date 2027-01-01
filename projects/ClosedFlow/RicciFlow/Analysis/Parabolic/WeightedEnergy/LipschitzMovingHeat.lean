/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.WeightedEnergy.LipschitzSpatial
import RicciFlow.Analysis.Integration.Measure.FiniteVolumeVariation

/-! # Moving-volume heat energy for locally Lipschitz weights -/
noncomputable section
open Bundle Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
private theorem slice_trace_continuous
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J) :
    Continuous (fun x => traceTimeDerivMetric I g t x) := by
  have hgram (α : M) (i j : Fin (Module.finrank ℝ E)) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun z : ℝ × M => chartGramMatrix (g z.1) α z.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) α).baseSet) :=
    chartGramMatrix_joint_contMDiffOn g J hg α i j
  have htrace0 : ContinuousOn (fun z : ℝ × M => traceTimeDerivMetric I g z.1 z.2)
      (J ×ˢ univ) := continuousOn_traceTimeDerivMetric_of_chartGram_contMDiffOn hJ hgram
  exact htrace0.comp_continuous (f := fun x : M => (t, x))
    ((continuous_const (y := t)).prodMk continuous_id) (fun x => ⟨ht, mem_univ x⟩)

/-- The actual moving-volume weighted squared norm has a derivative bounded
by the sharp coefficient 2k + theta. The weight is fixed in time, and only
continuous actual time derivatives and smooth solution slices are used. The
weight is chartwise locally Lipschitz with its gradient bound almost everywhere. -/
theorem weighted_heat_energy_hasDerivAt_le_of_locallyLipschitz
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (w : M → ℝ)
    (hw : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (w ∘ (extChartAt I α).symm)) (hw0 : ∀ x, 0 ≤ w x)
    (u du : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (J ×ˢ univ))
    (hdu : ContinuousOn (Function.uncurry du) (J ×ˢ univ))
    (hd : ∀ r ∈ J, ∀ x, HasDerivAt (fun s => u s x) (du r x) r)
    {t k θ : ℝ} (ht : t ∈ J)
    (hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hheat : ∀ x, du t x = laplacian (LeviCivita (g t)) (g t) (u t) x)
    (hgrad : ∀ᵐ x ∂riemannianVolumeMeasure I M (g t),
      (g t).inner x (gradientFun (g t) w x) (gradientFun (g t) w x) ≤
      k * w x ^ 2)
    (hvol : ∀ x, (1 / 2) * traceTimeDerivMetric I g t x ≤ θ) :
    ∃ D : ℝ, HasDerivAt
      (fun r => ∫ x, w x ^ 2 * u r x ^ 2 ∂riemannianVolumeMeasure I M (g r)) D t ∧
      D ≤ (2 * k + θ) * ∫ x, w x ^ 2 * u t x ^ 2 ∂riemannianVolumeMeasure I M (g t) := by
  have hcont := Sobolev.continuous_of_chart_locallyLipschitz hw
  let μ := riemannianVolumeMeasure I M (g t)
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g t)
  have hwc : ContinuousOn (fun z : ℝ × M => w z.2) (J ×ˢ univ) :=
    (hcont.comp continuous_snd).continuousOn
  have hraw := hasDerivAt_integral_riemannianVolume_of_continuous_derivative g hJ hg
    (fun r x => w x ^ 2 * u r x ^ 2)
    (fun r x => 2 * w x ^ 2 * u r x * du r x)
    (by
      apply ((hwc.pow 2).mul (hu.pow 2)).congr
      intro z _
      rfl)
    ((((hwc.pow 2).const_mul 2).mul hu).mul hdu |>.congr (fun _ _ => rfl))
    (fun r hr x => by
      convert ((hd r hr x).pow 2).const_mul (w x ^ 2) using 1
      ring) ht
  refine ⟨_, hraw, ?_⟩
  have htrace := slice_trace_continuous g hJ hg ht
  have hdc : Continuous (du t) := hdu.comp_continuous
    (continuous_const.prodMk continuous_id) (fun x => ⟨ht, mem_univ x⟩)
  have hm : Integrable (fun x => w x ^ 2 * u t x ^ 2) μ :=
    ((hcont.pow 2).mul (hs.continuous.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have htime : Integrable (fun x => w x ^ 2 * u t x * du t x) μ :=
    (((hcont.pow 2).mul hs.continuous).mul hdc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hvolume : Integrable (fun x => (1 / 2) * traceTimeDerivMetric I g t x *
      (w x ^ 2 * u t x ^ 2)) μ :=
    ((continuous_const.mul htrace).mul
      ((hcont.pow 2).mul (hs.continuous.pow 2))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hb : (∫ x, 2 * (w x ^ 2 * u t x * du t x) +
      (1 / 2) * traceTimeDerivMetric I g t x * (w x ^ 2 * u t x ^ 2) ∂μ) ≤
      ∫ x, 2 * (w x ^ 2 * u t x * du t x) + θ * (w x ^ 2 * u t x ^ 2) ∂μ := by
    apply integral_mono ((htime.const_mul 2).add hvolume)
      ((htime.const_mul 2).add (hm.const_mul θ))
    intro x
    have h := mul_le_mul_of_nonneg_right (hvol x)
      (mul_nonneg (sq_nonneg (w x)) (sq_nonneg (u t x)))
    dsimp only [Pi.add_apply]
    linarith only [h]
  rw [integral_add (htime.const_mul 2) (hm.const_mul θ), integral_const_mul,
    integral_const_mul] at hb
  have hsp := weighted_spatial_heat_le_of_locallyLipschitz (g t) w (u t) hw hw0 hs hgrad
  have he : (∫ x, 2 * w x ^ 2 * u t x * du t x +
      (1 / 2) * traceTimeDerivMetric I g t x * (w x ^ 2 * u t x ^ 2) ∂μ) =
      ∫ x, 2 * (w x ^ 2 * u t x * du t x) +
        (1 / 2) * traceTimeDerivMetric I g t x * (w x ^ 2 * u t x ^ 2) ∂μ := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by ring)
  change (∫ x, 2 * w x ^ 2 * u t x * du t x +
      (1 / 2) * traceTimeDerivMetric I g t x * (w x ^ 2 * u t x ^ 2) ∂μ) ≤ _
  rw [he]
  simp_rw [hheat] at hb ⊢
  dsimp only [μ] at hb ⊢
  linarith only [hb, hsp]

end RicciFlow.Analysis.Parabolic
