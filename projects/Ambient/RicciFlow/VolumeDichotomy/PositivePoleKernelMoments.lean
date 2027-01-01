/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.PositivePoleKernelTransport
import RicciFlow.VolumeDichotomy.RescaledKernelSequence

/-! # Conjugate heat moments in the original coordinates at a positive pole -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


private theorem affine_square_integral {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {u : X → ℝ} (hu : AEStronglyMeasurable u ν)
    (hi : Integrable (fun x => (u x) ^ 2) ν) (a b : ℝ) :
    Integrable (fun x => (a * u x + b) ^ 2) ν ∧
      (∫ x, (a * u x + b) ^ 2 ∂ν) ≤ 2 * a^2 * (∫ x, (u x) ^ 2 ∂ν) + 2 * b^2 := by
  have hdom := (hi.const_mul (2 * a^2)).add (integrable_const (2 * b^2))
  have hle (x : X) : (a * u x + b) ^ 2 ≤ 2 * a^2 * (u x) ^ 2 + 2 * b^2 := by
    nlinarith only [sq_nonneg (a * u x - b)]
  have hI : Integrable (fun x => (a * u x + b) ^ 2) ν := by
    apply hdom.mono' (((hu.const_mul a).add aestronglyMeasurable_const).pow 2)
    filter_upwards with x
    change ‖(a * u x + b) ^ 2‖ ≤ 2 * a^2 * (u x) ^ 2 + 2 * b^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hle x
  refine ⟨hI, (integral_mono hI hdom hle).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul, integral_const]
  simp

private theorem dilation_defect_integral {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] {A : X → ℝ} (hA : Integrable A ν)
    {d : ℝ} (hd : 0 ≤ d) :
    (∫ x, |d * A x - 1| ∂ν) ≤ d * (∫ x, |A x - 1| ∂ν) + |d - 1| := by
  have hi : Integrable (fun x => |A x - 1|) ν := (hA.sub (integrable_const 1)).abs
  have hj := ((hA.const_mul d).sub (integrable_const 1)).abs
  have hu := (hi.const_mul d).add (integrable_const |d - 1|)
  have hcmp (x : X) : |d * A x - 1| ≤ d * |A x - 1| + |d - 1| := by
    rw [show d * A x - 1 = d * (A x - 1) + (d - 1) by ring]
    simpa only [abs_mul, abs_of_nonneg hd] using abs_add_le (d * (A x - 1)) (d - 1)
  apply (integral_mono hj hu hcmp).trans_eq
  simp only [Pi.add_apply]
  rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul, integral_const]
  simp

/-- Expected squared-gradient defect, at the original spatial points and times. -/
def transportedKernelDefect (hn : normalizedGradientRicciSoliton g f)
    (μ : M → ℝ → Measure M) {Q : ℝ} (hQ : 0 < Q) (h : ℝ) (x : M) (s : ℝ) : ℝ :=
  ∫ y, |normGradSqFun (localSignScaledMetric hn Q hQ s)
    (localSignCenteredPotential hn Q (f x) s) y - 1| ∂transportedPoleMeasure hn μ Q h x s

/-- Transporting the scalar coordinate through the pole diffeomorphism transports
the second moment, including both its change of normalization and its additive shift. -/
theorem transported_centered_second_moment
    (hn : normalizedGradientRicciSoliton g f) (μ : M → ℝ → Measure M)
    (hk : FixedModelKernelInputs hn μ) (hdim : Module.finrank ℝ E = 4)
    {Q h s : ℝ} (hQ : 0 < Q) (hh : h < Q) (hs : s < h) (x : M)
    (hf : 0 < f x) (hF : 0 < scalarCanonicalPotential hn (h / Q) x) :
    let d := scalarCanonicalPotential hn (h / Q) x / f x
    let b := localSignCenteredPotential hn Q (f x) h x
    let p := canonicalPoleDiffeomorph hn (h / Q) x
    let U := localSignCenteredPotential hn Q (f x) s
    let ν := transportedPoleMeasure hn μ Q h x s
    Integrable (fun y => (U y) ^ 2) ν ∧
      (∫ y, (U y) ^ 2 ∂ν) ≤ 2 * d * (2 * |s - h| *
        (1 + 2 * |(s - h) / (Q - h)| / f p)) + 2 * b^2 := by
  intro d b p U ν
  let φ := canonicalPoleDiffeomorph hn (h / Q)
  let t := (s - h) / (Q - h)
  let q := Q - h
  let UB := localSignCenteredPotential hn q (f p) (s - h)
  have hq := sub_pos.mpr hh
  have ht : t < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hs) hq
  have hp : 0 < f p := by
    change 0 < (1 - h / Q) * f p at hF
    exact pos_of_mul_pos_right hF (sub_pos.mpr ((div_lt_one hQ).mpr hh)).le
  let : IsProbabilityMeasure (μ p t) := hk.probability _ _
  obtain ⟨hi,hb⟩ := rescaled_centered_second_moment hn hdim hq p hp (μ p t)
    (scalarHeatSlice_of_comparison hn hdim μ hk.probability hk.comparison p t ht)
  have he : MeasurableEmbedding (φ.symm : M → M) := φ.symm.toHomeomorph.measurableEmbedding
  have hv (y : M) : U (φ.symm y) = Real.sqrt d * UB y + b := by
    have hz := centered_value_from_rebased hn hQ hh (hs.trans hh) x (φ.symm y) hf hF
    simpa only [φ, Diffeomorph.apply_symm_apply] using hz
  have hsq := affine_square_integral (μ p t)
    UB.contMDiff.continuous.aestronglyMeasurable hi (Real.sqrt d) b
  change Integrable _ ((μ p t).map φ.symm) ∧ (∫ y, _ ∂(μ p t).map φ.symm) ≤ _
  rw [he.integrable_map_iff, he.integral_map]
  simp only [Function.comp_def, hv]
  refine ⟨hsq.1, hsq.2.trans ?_⟩
  rw [Real.sq_sqrt (div_pos hF hf).le]
  exact add_le_add_left
    (mul_le_mul_of_nonneg_left hb (mul_nonneg (by norm_num) (div_pos hF hf).le)) _

/-- The transferred gradient defect is controlled by the recanonicalized expectation
and the normalization error. -/
theorem transportedKernelDefect_le
    (hn : normalizedGradientRicciSoliton g f) (μ : M → ℝ → Measure M)
    (hk : FixedModelKernelInputs hn μ) (hdim : Module.finrank ℝ E = 4)
    {Q h s : ℝ} (hQ : 0 < Q) (hh : h < Q) (hs : s < h) (x : M)
    (hf : 0 < f x) (hF : 0 < scalarCanonicalPotential hn (h / Q) x) :
    let d := scalarCanonicalPotential hn (h / Q) x / f x
    let p := canonicalPoleDiffeomorph hn (h / Q) x
    transportedKernelDefect hn μ hQ h x s ≤
      d * rescaledKernelDefect hn μ p (sub_pos.mpr hh) (s - h) + |d - 1| := by
  intro d p
  let φ := canonicalPoleDiffeomorph hn (h / Q)
  let t := (s - h) / (Q - h)
  let q := Q - h
  let UB := localSignCenteredPotential hn q (f p) (s - h)
  let A := normGradSqFun (localSignScaledMetric hn q (sub_pos.mpr hh) (s - h)) UB
  let U := localSignCenteredPotential hn Q (f x) s
  let G := localSignScaledMetric hn Q hQ s
  have ht : t < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hs) (sub_pos.mpr hh)
  have hp : 0 < f p := by
    change 0 < (1 - h / Q) * f p at hF
    exact pos_of_mul_pos_right hF (sub_pos.mpr ((div_lt_one hQ).mpr hh)).le
  let : IsProbabilityMeasure (μ p t) := hk.probability _ _
  have hslice := scalarHeatSlice_of_comparison hn hdim μ hk.probability hk.comparison p t ht
  have hFi : Integrable (scalarCanonicalPotential hn t) (μ p t) := by
    convert hslice.heat_integrable.sub (integrable_const (2*t)) using 1
    ext y
    change _ = scalarCanonicalPotential hn t y + _ - _
    ring
  have hAi : Integrable A (μ p t) := by
    have hS := (hk.duhamel p t ht).scalar_integrable
    have hI := (hFi.sub (hS.const_mul ((1 - t) ^ 2))).div_const (f p)
    exact hI.congr (Eventually.of_forall fun y =>
      (rescaled_centered_gradient_eq hn (sub_pos.mpr hh)
        (lt_trans (sub_neg.mpr hs) (sub_pos.mpr hh)) p y hp).symm)
  have hv (y : M) : normGradSqFun G U (φ.symm y) = d * A y := by
    simpa only [φ, Diffeomorph.apply_symm_apply] using
      centered_gradient_rebase_at_pole hn hQ hh (hs.trans hh) x (φ.symm y) hf hF
  have he : MeasurableEmbedding (φ.symm : M → M) := φ.symm.toHomeomorph.measurableEmbedding
  change (∫ y, |normGradSqFun G U y - 1| ∂(μ p t).map φ.symm) ≤ _
  rw [he.integral_map]
  simp_rw [hv]
  exact dilation_defect_integral (μ p t) hAi (div_pos hF hf).le

end RicciFlow.VolumeDichotomy
