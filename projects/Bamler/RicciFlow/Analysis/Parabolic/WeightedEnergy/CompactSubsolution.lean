/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.WeightedEnergy.CompactLipschitzSpatial
import RicciFlow.Analysis.Integration.Measure.CompactFiniteVolumeVariation

/-! # Local subsolution energy with full dissipation -/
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
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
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

/-- Local moving-volume energy retains the full dissipative term. The
subsolution and volume-rate bounds are required only on the cutoff support;
the ambient manifold need not have finite volume. -/
theorem compact_subsolution_energy_hasDerivAt_le
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (w : M → ℝ)
    (hw : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (w ∘ (extChartAt I α).symm)) (hw0 : ∀ x, 0 ≤ w x) (hwcompact : HasCompactSupport w)
    (u du : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (J ×ˢ univ))
    (hdu : ContinuousOn (Function.uncurry du) (J ×ˢ univ))
    (hd : ∀ r ∈ J, ∀ x, HasDerivAt (fun s => u s x) (du r x) r)
    {t Q θ : ℝ} (ht : t ∈ J)
    (hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t))
    (hu0 : ∀ x ∈ tsupport w, 0 ≤ u t x)
    (hheat : ∀ x ∈ tsupport w,
      du t x ≤ laplacian (LeviCivita (g t)) (g t) (u t) x + Q * u t x)
    (hvol : ∀ x ∈ tsupport w, (1 / 2) * traceTimeDerivMetric I g t x ≤ θ) :
    ∃ D : ℝ, HasDerivAt
      (fun r => ∫ x, w x ^ 2 * u r x ^ 2 ∂riemannianVolumeMeasure I M (g r)) D t ∧
      D + 2 * (∫ x, (g t).inner x (gradientFun (g t) (fun y => u t y * w y) x)
        (gradientFun (g t) (fun y => u t y * w y) x)
        ∂riemannianVolumeMeasure I M (g t)) ≤
      2 * (∫ x, u t x ^ 2 * (g t).inner x (gradientFun (g t) w x)
        (gradientFun (g t) w x) ∂riemannianVolumeMeasure I M (g t)) +
      (2 * Q + θ) * ∫ x, w x ^ 2 * u t x ^ 2 ∂riemannianVolumeMeasure I M (g t) := by
  have hcont := Sobolev.continuous_of_chart_locallyLipschitz hw
  let μ := riemannianVolumeMeasure I M (g t)
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g t)
  have hwc : ContinuousOn (fun z : ℝ × M => w z.2) (J ×ˢ univ) :=
    (hcont.comp continuous_snd).continuousOn
  have hraw := hasDerivAt_integral_riemannianVolume_compact_of_continuous_derivative g hJ hg
    (fun r x => w x ^ 2 * u r x ^ 2)
    (fun r x => 2 * w x ^ 2 * u r x * du r x)
    (by
      apply ((hwc.pow 2).mul (hu.pow 2)).congr
      intro z _
      rfl)
    ((((hwc.pow 2).const_mul 2).mul hu).mul hdu |>.congr (fun _ _ => rfl))
    (fun r hr x => by
      convert ((hd r hr x).pow 2).const_mul (w x ^ 2) using 1
      ring) hwcompact (fun r hr x hx => by
        simp only [image_eq_zero_of_notMem_tsupport hx, zero_pow (by decide : 2 ≠ 0), zero_mul]) ht
  refine ⟨_, hraw, ?_⟩
  have htrace := slice_trace_continuous g hJ hg ht
  have hdc : Continuous (du t) := hdu.comp_continuous
    (continuous_const.prodMk continuous_id) (fun x => ⟨ht, mem_univ x⟩)
  have hw2 : HasCompactSupport (fun x => w x ^ 2) :=
    hwcompact.comp_left (g := fun z : ℝ => z ^ 2) (by simp)
  have hm : Integrable (fun x => w x ^ 2 * u t x ^ 2) μ :=
    ((hcont.pow 2).mul (hs.continuous.pow 2)).integrable_of_hasCompactSupport
      hw2.mul_right
  have htime : Integrable (fun x => w x ^ 2 * u t x * du t x) μ :=
    (((hcont.pow 2).mul hs.continuous).mul hdc).integrable_of_hasCompactSupport
      hw2.mul_right.mul_right
  have hvolume : Integrable (fun x => (1 / 2) * traceTimeDerivMetric I g t x *
      (w x ^ 2 * u t x ^ 2)) μ :=
    ((continuous_const.mul htrace).mul
      ((hcont.pow 2).mul (hs.continuous.pow 2))).integrable_of_hasCompactSupport
        hw2.mul_right.mul_left
  have hlap : Integrable (fun x => w x ^ 2 * u t x *
      laplacian (LeviCivita (g t)) (g t) (u t) x) μ :=
    (((hcont.pow 2).mul hs.continuous).mul
      (contMDiff_laplacian_leviCivita (g t) hs).continuous)
      |>.integrable_of_hasCompactSupport hw2.mul_right.mul_right
  have hb : (∫ x, 2 * (w x ^ 2 * u t x * du t x) +
      (1 / 2) * traceTimeDerivMetric I g t x * (w x ^ 2 * u t x ^ 2) ∂μ) ≤
      ∫ x, 2 * (w x ^ 2 * u t x * laplacian (LeviCivita (g t)) (g t) (u t) x) +
        (2 * Q + θ) * (w x ^ 2 * u t x ^ 2) ∂μ := by
    apply integral_mono ((htime.const_mul 2).add hvolume)
      ((hlap.const_mul 2).add (hm.const_mul (2 * Q + θ)))
    intro x
    by_cases hx : x ∈ tsupport w
    · have hv := mul_le_mul_of_nonneg_right (hvol x hx)
        (mul_nonneg (sq_nonneg (w x)) (sq_nonneg (u t x)))
      have hp := mul_le_mul_of_nonneg_left (hheat x hx)
        (mul_nonneg (sq_nonneg (w x)) (hu0 x hx))
      dsimp only [Pi.add_apply]
      nlinarith only [hv, hp]
    · simp only [Pi.add_apply, image_eq_zero_of_notMem_tsupport hx,
        zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, add_zero, le_refl]
  rw [integral_add (hlap.const_mul 2) (hm.const_mul (2 * Q + θ)),
    integral_const_mul, integral_const_mul] at hb
  have hsp := weighted_spatial_square_of_compact_locallyLipschitz
    (g t) w (u t) hw hw0 hwcompact hs
  have he : (∫ x, 2 * w x ^ 2 * u t x * du t x +
      (1 / 2) * traceTimeDerivMetric I g t x * (w x ^ 2 * u t x ^ 2) ∂μ) =
      ∫ x, 2 * (w x ^ 2 * u t x * du t x) +
        (1 / 2) * traceTimeDerivMetric I g t x * (w x ^ 2 * u t x ^ 2) ∂μ := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by ring)
  change (∫ x, 2 * w x ^ 2 * u t x * du t x +
      (1 / 2) * traceTimeDerivMetric I g t x * (w x ^ 2 * u t x ^ 2) ∂μ) + _ ≤ _
  rw [he]
  dsimp only [μ] at hb ⊢
  linarith only [hb, hsp]

end RicciFlow.Analysis.Parabolic
