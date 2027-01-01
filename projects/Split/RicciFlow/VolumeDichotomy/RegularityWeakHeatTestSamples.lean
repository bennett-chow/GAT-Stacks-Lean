/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularityCoordinateTruncationUnit

/-! # Continuous time pairings for every bounded saturation and compact spacetime test -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- No joint continuity or time-slice moment bound for u is necessary to
pair its bounded saturations continuously with moving compact tests. -/
theorem continuousOn_integral_value_truncation_compact_test
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {J : Set ℝ} (hJ : IsCompact J)
    {K : Set X} (hK : IsCompact K) (u φ : ℝ → X → ℝ)
    (hu : ∀ t ∈ J, ContinuousOn (u t) K) (ht : ∀ x ∈ K, ContinuousOn (fun t => u t x) J)
    (hφ : ContinuousOn (Function.uncurry φ) (J ×ˢ K)) (hz : ∀ t ∈ J, ∀ x ∉ K, φ t x = 0)
    {m : ℝ} (hm : 0 < m) :
    ContinuousOn (fun t => ∫ x, regularityValueTruncation m (u t x)*φ t x ∂μ) J := by
  let : IsFiniteMeasure (μ.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := μ)⟩
  obtain ⟨B,hB⟩ := (hJ.prod hK).exists_bound_of_continuousOn hφ
  have hc := (regularityValueTruncation_contDiff m).continuous
  have hs : ContinuousOn (fun t => ∫ x in K, regularityValueTruncation m (u t x)*φ t x ∂μ) J := by
    apply continuousOn_of_dominated (bound := fun _ => (m*(Real.pi/2))*B)
    · intro t hj
      exact ((hc.comp_continuousOn (hu t hj)).mul
        (hφ.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun x hx => ⟨hj,hx⟩))).aestronglyMeasurable hK.measurableSet
    · intro t hj
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (regularityValueTruncation_abs_le hm _) (hB (t,x) ⟨hj,hx⟩)
        (abs_nonneg _) (by positivity)
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact (hc.comp_continuousOn (ht x hx)).mul
        (hφ.comp (continuous_id.prodMk continuous_const).continuousOn (fun t hj => ⟨hj,hx⟩))
  apply hs.congr
  intro t hj
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by rw [hz t hj x hx, mul_zero])).symm

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Continuous tested time samples of the literal unit-normalized
coordinate, for every amplitude and every compact moving test. -/
theorem SingleHeatCoordinateTest.continuousOn_saturated_test_pairing
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    {hn : normalizedGradientRicciSoliton g f} {ν : ℝ → Measure M}
    {ε r a b : ℝ} {Y : ℝ → M → ℝ} (hY : SingleHeatCoordinateTest hn ν ε r Y)
    (hband : Icc a b ⊆ Icc (-ε⁻¹) (-ε)) (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    {K : Set M} (hK : IsCompact K) (φ : ℝ → M → ℝ)
    (hφ : ContinuousOn (Function.uncurry φ) (Icc a b ×ˢ K))
    (hz : ∀ t ∈ Icc a b, ∀ x ∉ K, φ t x = 0) {m : ℝ} (hm : 0 < m) :
    let q := (r^2)⁻¹
    ContinuousOn (fun t => ∫ x, regularityValueTruncation m (r⁻¹*Y (t/q) x)*φ t x ∂μ)
      (Icc a b) := by
  intro q
  apply continuousOn_integral_value_truncation_compact_test μ isCompact_Icc hK
    (fun t x => r⁻¹*Y (t/q) x) φ _ _ hφ hz hm
  · intro t ht
    have htime : t/q ∈ Icc (-ε⁻¹*r^2) (-ε*r^2) := by
      rw [show t/q = t*r^2 by dsimp only [q]; rw [div_inv_eq_mul]]
      exact ⟨mul_le_mul_of_nonneg_right (hband ht).1 (sq_nonneg _),
        mul_le_mul_of_nonneg_right (hband ht).2 (sq_nonneg _)⟩
    exact (continuous_const.mul (hY.spatial_smooth _ htime).continuous).continuousOn
  · intro x _ t ht
    exact (((hY.unit_tests.1 t (hband ht)).2 x).1).continuousAt.continuousWithinAt

end RicciFlow.VolumeDichotomy
