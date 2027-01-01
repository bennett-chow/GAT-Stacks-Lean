import IndexTheory.Analysis.TwoFormHeatPointwiseBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # A small-time bound for actual two-form heat correction integrals -/
noncomputable section
open Bundle Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology InnerProductSpace

namespace IndexTheory.Analysis
private theorem metric_integral_bound {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (D : MetricFiberData V)
    (f : ℝ → V) {t B : ℝ} (ht : 0 ≤ t) (hB : 0 ≤ B)
    (hf : IntervalIntegrable f volume 0 t)
    (hb : ∀ s ∈ Set.Ioc 0 t, D.inner (f s) (f s) ≤ B ^ 2) :
    D.inner (∫ s in 0..t, f s) (∫ s in 0..t, f s) ≤ (B * t) ^ 2 := by
  let W := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  obtain ⟨e, he⟩ := D.exists_metric_continuousLinearEquiv
    (MetricFiberData.ofInnerProductSpace (F := W)) (by simp [W])
  have hn (v : V) : D.inner v v = ‖e v‖ ^ 2 := by
    rw [← he, MetricFiberData.ofInnerProductSpace_inner, real_inner_self_eq_norm_sq]
  have hc : e (∫ s in 0..t, f s) = ∫ s in 0..t, e (f s) :=
    (e.toContinuousLinearMap.intervalIntegral_comp_comm hf).symm
  rw [hn, hc]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := t) (C := B) (f := fun s => e (f s)) (by
      intro s hs
      rw [Set.uIoc_of_le ht] at hs
      exact (sq_le_sq₀ (norm_nonneg _) hB).mp (by simpa only [hn] using hb s hs))
  simpa only [sub_zero, abs_of_nonneg ht] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

omit [I.Boundaryless] [T2Space M] in
private theorem tensor_fiber_form (α : DifferentialForm I M 2) (x : M) :
    riemannianFiberNormSq g 0 2 x ((smoothFormToTensor g α).toSection x) =
      (twoFormMetricData g x).inner (α x) (α x) := by
  have hu : MixedSection.eval₀ (F := E) (E := TangentSpace I) x
      (unitZeroSec (I := I) (M := M) x) = (1 : ℝ) := rfl
  have heval : (smoothFormToTensor g α).toSection x
      (unitZeroSec (I := I) (M := M) x) = (α x).toContinuousMultilinearMap := by
    ext v
    change (MixedSection.eval₀ (F := E) (E := TangentSpace I) x
      (unitZeroSec (I := I) (M := M) x)) • (α x) v = (α x) v
    rw [hu, one_smul]
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise, tensorInnerPointwise_eq_inner0S,
    twoFormMetricData_inner, heval]
  rfl

/-- The Duhamel correction is O(t), uniformly in the output point, when the
same smooth forcing has an O(s²) L² bound and a uniform fourth-order shifted
Hodge bound. This estimate does not assert that a geometric parametrix supplies
these forcing bounds or identify the correction with a kernel remainder. -/
theorem exists_twoFormHeat_duhamel_fiberNormSq_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ), 0 ≤ A → ∀ (F : ℝ → DifferentialForm I M 2)
      (t : ℝ), 0 < t → t ≤ 1 →
      (∀ s ∈ Set.Ioo 0 t, ‖smoothFormToAlternatingL2 g 2 (F s)‖ ≤ A * s ^ 2) →
      (∀ s ∈ Set.Ioo 0 t, ‖smoothFormToAlternatingL2 g 2
        (((metricHodgeLaplacianTwoForm g o +
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
            (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2)
          (F s))‖ ≤ A) → ∀ x : M,
      let f := fun s => if hs : 0 < t - s then
        smoothTwoFormHeatSemigroup g o (t - s) hs (smoothFormToAlternatingL2 g 2 (F s)) x
        else 0
      IntervalIntegrable f volume 0 t →
      (twoFormMetricData g x).inner (∫ s in 0..t, f s) (∫ s in 0..t, f s) ≤
        (C * A * t) ^ 2 := by
  obtain ⟨C₀, hC₀, hearly⟩ := exists_uniform_twoFormHeat_smallTime_fiberNormSq_bound g o
  obtain ⟨C₁, hC₁, hlate⟩ := exists_uniform_twoFormHeat_smoothInput_fiberNormSq_bound g o
  refine ⟨C₀ + C₁, add_nonneg hC₀ hC₁, fun A hA F t ht ht1 hF hLF x hf => ?_⟩
  apply metric_integral_bound (twoFormMetricData g x) _ ht.le
    (mul_nonneg (add_nonneg hC₀ hC₁) hA) hf
  intro s hs
  by_cases hst : s < t
  · have hr : 0 < t - s := sub_pos.mpr hst
    rw [dite_eq_left hr]
    rw [← tensor_fiber_form]
    have hs0 : 0 ≤ s := hs.1.le
    have hr1 : t - s ≤ 1 := by linarith [hs.1]
    by_cases hsmall : s ≤ t - s
    · have hbase := hearly (t - s) hr hr1 (smoothFormToAlternatingL2 g 2 (F s)) x
      have hb := hF s ⟨hs.1, hst⟩
      have hratio : (C₀ / (t - s) ^ 2) * (A * s ^ 2) ≤ C₀ * A := by
        have hsquare := pow_le_pow_left₀ hs0 hsmall 2
        calc
          _ = (C₀ * A) * (s ^ 2 / (t - s) ^ 2) := by ring
          _ ≤ (C₀ * A) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (sq_pos_of_pos hr)).mpr hsquare) (mul_nonneg hC₀ hA)
          _ = _ := mul_one _
      calc
        _ ≤ (C₀ / (t - s) ^ 2) ^ 2 * (A * s ^ 2) ^ 2 := hbase.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) (sq_nonneg _))
        _ = ((C₀ / (t - s) ^ 2) * (A * s ^ 2)) ^ 2 := by ring
        _ ≤ (C₀ * A) ^ 2 := pow_le_pow_left₀ (by positivity) hratio 2
        _ ≤ ((C₀ + C₁) * A) ^ 2 := pow_le_pow_left₀ (mul_nonneg hC₀ hA)
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₁) hA) 2
    · have hbase := hlate (t - s) hr (F s) x
      have hb := hLF s ⟨hs.1, hst⟩
      calc
        _ ≤ C₁ ^ 2 * A ^ 2 := hbase.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) (sq_nonneg _))
        _ = (C₁ * A) ^ 2 := by ring
        _ ≤ ((C₀ + C₁) * A) ^ 2 := pow_le_pow_left₀ (mul_nonneg hC₁ hA)
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀) hA) 2
  · have he : s = t := le_antisymm hs.2 (le_of_not_gt hst)
    subst s
    rw [dite_eq_right (show ¬ (0 : ℝ) < t - t by linarith)]
    simpa only [MetricFiberData.inner, map_zero, LinearMap.zero_apply] using
      (sq_nonneg ((C₀ + C₁) * A))

end IndexTheory.Analysis
