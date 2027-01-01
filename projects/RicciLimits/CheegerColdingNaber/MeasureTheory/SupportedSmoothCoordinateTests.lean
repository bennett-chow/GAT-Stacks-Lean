/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.SmoothCoordinateL2Tests

/-! Coordinate tests need separate only the compact set carrying the measure. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace MeasureTheory

/-- Smooth coordinate tests determine ambient L2 elements when the coordinates
are injective on a compact full-measure subset. No injectivity outside the
actual measure support is required. -/
theorem Lp.eq_of_integral_mul_smooth_coordinates_eq_on
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] {K : Set Z} (hK : IsCompact K)
    (hμK : ∀ᵐ z ∂μ, z ∈ K) {k : ℕ}
    (F : Z → EuclideanSpace ℝ (Fin k)) (hF : ContinuousOn F K) (hinj : Set.InjOn F K)
    (f g : Lp ℝ 2 μ)
    (h : ∀ ψ : EuclideanSpace ℝ (Fin k) → ℝ, ContDiff ℝ ∞ ψ →
      (∫ z, f z * ψ (F z) ∂μ) = ∫ z, g z * ψ (F z) ∂μ) : f = g := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let μK : Measure K := μ.comap Subtype.val
  have hmp : MeasurePreserving (Subtype.val : K → Z) μK μ := by
    refine ⟨measurable_subtype_coe, ?_⟩
    rw [map_comap_subtype_coe hK.measurableSet, Measure.restrict_eq_self_of_ae_mem hμK]
  let fK := Lp.compMeasurePreserving (Subtype.val : K → Z) hmp f
  let gK := Lp.compMeasurePreserving (Subtype.val : K → Z) hmp g
  have hpair (b : Lp ℝ 2 μ) (ψ : EuclideanSpace ℝ (Fin k) → ℝ) :
      (∫ x : K, Lp.compMeasurePreserving (Subtype.val : K → Z) hmp b x * ψ (F x) ∂μK) =
        ∫ z, b z * ψ (F z) ∂μ := by
    calc
      _ = ∫ x : K, b x * ψ (F x) ∂μK := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_compMeasurePreserving b hmp] with x hx
        simp only [hx, Function.comp_apply]
      _ = _ := by
        simpa only using! hmp.integral_comp
          (MeasurableEmbedding.subtype_coe hK.measurableSet) (fun z => b z * ψ (F z))
  have heq : fK = gK := by
    apply Lp.eq_of_integral_mul_smooth_coordinates_eq μK ⟨_, hF.domRestrict⟩
      (fun x y hxy => Subtype.ext (hinj x.property y.property hxy))
    intro ψ hψ
    exact (hpair f ψ).trans ((h ψ hψ).trans (hpair g ψ).symm)
  exact (Lp.isometry_compMeasurePreserving hmp).injective heq

/-- Exact norm bounds can likewise be tested only by smooth coordinate weights
on a compact full-measure set where the coordinates are injective. -/
theorem Lp.norm_le_of_supported_smooth_coordinate_inner_bound
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] {K : Set Z} (hK : IsCompact K)
    (hμK : ∀ᵐ z ∂μ, z ∈ K) {k : ℕ}
    (F : Z → EuclideanSpace ℝ (Fin k)) (hF : ContinuousOn F K) (hinj : Set.InjOn F K)
    (f : Lp ℝ 2 μ) {C : ℝ} (hC : 0 ≤ C) :
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    (∀ (ψ : EuclideanSpace ℝ (Fin k) → ℝ) (hψ : ContDiff ℝ ∞ ψ),
      |∫ z, f z * ψ (F z) ∂μ| ≤ C *
        ‖ContinuousMap.toLp 2 (μ.comap (Subtype.val : K → Z)) ℝ
          ⟨fun x => ψ (F x), hψ.continuous.comp hF.domRestrict⟩‖) → ‖f‖ ≤ C := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  intro h
  let μK : Measure K := μ.comap Subtype.val
  have hmp : MeasurePreserving (Subtype.val : K → Z) μK μ := by
    refine ⟨measurable_subtype_coe, ?_⟩
    rw [map_comap_subtype_coe hK.measurableSet, Measure.restrict_eq_self_of_ae_mem hμK]
  let fK := Lp.compMeasurePreserving (Subtype.val : K → Z) hmp f
  have hn : ‖fK‖ ≤ C := by
    apply Lp.norm_le_of_smooth_coordinate_inner_bound μK ⟨_, hF.domRestrict⟩
      (fun x y hxy => Subtype.ext (hinj x.property y.property hxy)) fK hC
    intro ψ hψ
    have heq : (∫ x : K, fK x * ψ (F x) ∂μK) = ∫ z, f z * ψ (F z) ∂μ := by
      calc
        _ = ∫ x : K, f x * ψ (F x) ∂μK := by
          apply integral_congr_ae
          filter_upwards [Lp.coeFn_compMeasurePreserving f hmp] with x hx
          change fK x = f (x : Z) at hx
          rw [hx]
        _ = _ := by
          simpa only using! hmp.integral_comp
            (MeasurableEmbedding.subtype_coe hK.measurableSet) (fun z => f z * ψ (F z))
    change |∫ x : K, fK x * ψ (F x) ∂μK| ≤ _
    rw [heq]
    exact h ψ hψ
  simpa only [fK, Lp.norm_compMeasurePreserving] using hn
end MeasureTheory
