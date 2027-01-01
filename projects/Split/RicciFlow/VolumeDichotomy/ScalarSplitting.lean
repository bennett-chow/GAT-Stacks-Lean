/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.HeatScalar
import RicciFlow.VolumeDichotomy.CanonicalHeatCoordinate

/-! # A heat coordinate at a large-potential, small-scalar pole -/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The time-slice moments obtained by testing the minimal kernel. -/
structure ScalarHeatSlice {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (μ : Measure M) (x : M) (t : ℝ) : Prop where
  heat_integrable : Integrable (scalarCanonicalHeat hn t) μ
  mean : (∫ y, scalarCanonicalHeat hn t y ∂μ) = f x
  square_integrable : Integrable (fun y => (scalarCanonicalHeat hn t y - f x)^2) μ
  variance : (∫ y, (scalarCanonicalHeat hn t y - f x)^2 ∂μ) ≤ 2*|t| * (f x+2*|t|)

/-- At fixed scale there is one potential threshold valid for every pole. -/
theorem singleHeatCoordinateTest_of_moments
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {ε r : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hr : 0 < r) :
    ∃ A : ℝ, 0 < A ∧ ∀ x : M, A ≤ f x → metricScalarAt g x ≤ 1 →
    r^2 * metricScalarAt g x ≤ ε → ∀ μ : ℝ → Measure M,
    (∀ t, IsProbabilityMeasure (μ t)) →
    (∀ t < 0, ScalarHeatSlice hn (μ t) x t) →
    (∀ t < 0, Integrable (scalarCanonicalScalar hn t) (μ t)) →
    (∀ s < 0, ∀ᵐ t ∂volume.restrict (Icc s 0), Integrable (scalarCanonicalRicciSq hn t) (μ t)) →
    (∀ s < 0, IntegrableOn (fun t => ∫ y, scalarCanonicalRicciSq hn t y ∂μ t) (Icc s 0)) →
    (∀ s < 0, (∫ y, scalarCanonicalScalar hn s y ∂μ s) +
      2 * (∫ t in Icc s 0, ∫ y, scalarCanonicalRicciSq hn t y ∂μ t) ≤ metricScalarAt g x) →
    AEStronglyMeasurable (fun t => ∫ y,
      |(scalarCanonicalPotential hn t y - (1-t)^2 * scalarCanonicalScalar hn t y) / f x - 1|
      ∂μ t) (volume.restrict (Icc (-(r^2)/ε) (-ε*r^2))) →
    SingleHeatCoordinateTest hn μ ε r (scalarCanonicalCoordinate hn x) := by
  obtain ⟨A, hA, havg⟩ := heat_coordinate_time_average_eventually_small (X := M) hr hε hε1.le
  refine ⟨A, hA, ?_⟩
  intro x hAx hS1 hsmall μ hμ hslice hSi hRi hRt hduh hmeas
  have hf := hA.trans_le hAx
  let a := -(r^2)/ε
  let b := -ε*r^2
  let B := r^2/ε
  let W := Icc a b
  let F := scalarCanonicalPotential hn
  let S := scalarCanonicalScalar hn
  let R := fun t => ∫ y, scalarCanonicalRicciSq hn t y ∂μ t
  let D := fun t => ∫ y, |(F t y - (1-t)^2 * S t y) / f x - 1| ∂μ t
  have hB : 0 ≤ B := div_nonneg (sq_nonneg _) hε.le
  have ha : a < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_pos hr)) hε
  have hb : b < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hε) (sq_pos_of_pos hr)
  have hab : a ≤ b := by
    apply (div_le_iff₀ hε).2
    have hsq : ε^2 ≤ 1 := by nlinarith
    dsimp [b]
    nlinarith [mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hsq)]
  have hw : -ε⁻¹*r^2 = a := by dsimp [a]; ring
  have hneg {t : ℝ} (ht : t ∈ W) : t < 0 := ht.2.trans_lt hb
  have hR : ∀ t, 0 ≤ R t := fun t => integral_nonneg (scalarCanonicalRicciSq_nonneg hn t)
  have hdiss (s : ℝ) (hs : s < 0) :
      (∫ y, S s y ∂μ s) + 2 * (∫ t in s..0, R t) ≤ metricScalarAt g x := by
    simpa only [intervalIntegral.integral_of_le hs.le, integral_Icc_eq_integral_Ioc, S, R] using
      hduh s hs
  have hspos (t : ℝ) (ht : t < 0) := scalarCanonicalScalar_nonneg hn (lt_trans ht zero_lt_one)
  have hES (t : ℝ) (ht : t < 0) : (∫ y, S t y ∂μ t) ≤ metricScalarAt g x :=
    scalar_expectation_le_pole (fun s => ∫ y, S s y ∂μ s) R ht.le
      (fun u _ => hR u) (hdiss t ht)
  have hFi (t : ℝ) (ht : t ∈ W) : Integrable (F t) (μ t) := by
    have : IsProbabilityMeasure (μ t) := hμ t
    have hi := ((hslice t (hneg ht)).heat_integrable).sub (integrable_const (2*t))
    convert hi using 1
    ext y
    change F t y = F t y + 2*t - 2*t
    ring
  have hvarB (t : ℝ) (ht : t ∈ W) :
      (∫ y, (F t y + 2*t - f x)^2 ∂μ t) ≤ 2*B*(f x + 2*B) := by
    apply ((hslice t (hneg ht)).variance).trans
    have htB : |t| ≤ B := abs_le.mpr ⟨by simpa only [B, a, neg_div] using ht.1,
      (hneg ht).le.trans hB⟩
    nlinarith [mul_nonneg (sub_nonneg.mpr htB) (show 0 ≤ f x + 2*B + 2*|t| by positivity)]
  have hmoment (t : ℝ) (ht : t ∈ W) := by
    have : IsProbabilityMeasure (μ t) := hμ t
    exact heat_coordinate_mean_and_defect (μ t) (F t) (S t) hf hB
      (by simpa only [a, B, neg_div] using ht.1) (hneg ht).le (hFi t ht)
      (hSi t (hneg ht)) (hspos t (hneg ht)) (hslice t (hneg ht)).mean
      (hslice t (hneg ht)).square_integrable (hvarB t ht) (hES t (hneg ht))
  have hDi : IntegrableOn D W := by
    apply (integrableOn_const (μ := volume) (s := Icc a b)
      (C := (Real.sqrt (2*B*(f x + 2*B)) + 2*B + (1+B)^2 * metricScalarAt g x) / f x)
      (by simp [Real.volume_Icc])).mono' hmeas
    apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ D t from integral_nonneg fun _ => abs_nonneg _)]
    exact (hmoment t ht).2
  have hbound := havg (f x) hAx (metricScalarAt g x) hS1 μ F S hμ hFi
    (fun t ht => hSi t (hneg ht)) (fun t ht => hspos t (hneg ht))
    (fun t ht => (hslice t (hneg ht)).mean)
    (fun t ht => (hslice t (hneg ht)).square_integrable)
    (fun t ht => (hslice t (hneg ht)).variance)
    (fun t ht => hES t (hneg ht))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hDi)
  have hstatic := scalar_moments_almost_static (fun s => ∫ y, S s y ∂μ s) R hε hε1.le
    (fun t _ => hR t) (fun t ht => integral_nonneg (hspos t ht))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ha.le).2 (hRt a ha)) hdiss hsmall hr.ne'
  have hsub : W ⊆ Icc a 0 := Icc_subset_Icc_right hb.le
  have hgrad (t : ℝ) (ht : t ∈ W) (y : M) :=
    scalarCanonicalCoordinate_gradient_identity hn (lt_trans (hneg ht) zero_lt_one) x y hf
  have hDeq : (fun t => ∫ y, |normGradSqFun (scalarCanonicalMetric hn t)
        (scalarCanonicalCoordinate hn x t) y - 1| ∂μ t) =ᵐ[volume.restrict W] D := by
    apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards with t ht
    simp only [hgrad t ht, D, F, S]
  constructor
  · exact hε
  · exact hε1
  · exact hr
  all_goals rw [hw]
  · exact fun t _ => hμ t
  · exact fun t _ => scalarCanonicalCoordinate_smooth hn x t
  · exact fun t ht y => scalarCanonicalCoordinate_heat hn hdim (lt_trans (hneg ht) zero_lt_one) x y
  · intro t ht
    have : IsProbabilityMeasure (μ t) := hμ t
    exact ((hslice t (hneg ht)).heat_integrable.sub (integrable_const (f x))).div_const _
  · exact fun t ht => (hmoment t ht).1
  · intro t ht
    have : IsProbabilityMeasure (μ t) := hμ t
    simp only [hgrad t ht]
    exact ((((hFi t ht).sub ((hSi t (hneg ht)).const_mul _)).div_const _).sub
      (integrable_const 1)).abs
  · exact hDi.congr hDeq.symm
  · rw [integral_congr_ae hDeq]
    change _ * (∫ t in Icc a b, D t) ≤ ε
    change (∫ t in a..b, D t) / r^2 ≤ ε at hbound
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at hbound
    simpa only [div_eq_mul_inv, inv_pow, mul_comm] using hbound
  · exact ae_restrict_of_ae_restrict_of_subset hsub (hRi a ha)
  · exact (hRt a ha).mono_set hsub
  · have hscaled := hstatic.1
    change r^2 * (∫ t in a..b, R t) ≤ ε/2 at hscaled
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at hscaled
    exact hscaled.trans (by linarith)
  · exact fun t ht => hSi t (hneg ht)
  · exact hstatic.2

end RicciFlow.VolumeDichotomy
