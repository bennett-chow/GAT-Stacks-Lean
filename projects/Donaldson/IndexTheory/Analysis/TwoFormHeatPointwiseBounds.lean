import IndexTheory.Analysis.TwoFormHeatSobolevBounds
import IndexTheory.Analysis.TwoFormHeatSmoothInputBound
import IndexTheory.Analysis.TwoFormHeatEvaluation

/-! # A uniform small-time pointwise bound for two-form heat flow -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff Topology

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

include o in
private theorem pointwise_tensor_hs4 [NeZero (Module.finrank ℝ E)] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g 0 2) (x : M),
      riemannianFiberNormSq g 0 2 x (S.toSection x) ≤
        C ^ 2 * ‖ccTensorToHs g 2 4 S‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hpoint⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical g 0 2
  obtain ⟨C₁, hC₁, hjet⟩ := hsJet_le g 2 4
  refine ⟨C₀ * C₁, by positivity, fun S x => ?_⟩
  have hp := hpoint S x
  rw [o.dimension_eq] at hp
  norm_num only [Nat.reduceDiv, Nat.reduceAdd] at hp
  have hj := hjet S
  change (∑ j ∈ Finset.range 5, ‖iteratedCovGrad g 0 2 j S‖) ≤
    C₁ * ‖ccTensorToHs g 2 4 S‖ at hj
  have hj' : (∑ j ∈ Finset.range 4, ‖iteratedCovGrad g 0 2 j S‖) ≤
      C₁ * ‖ccTensorToHs g 2 4 S‖ := by
    apply le_trans ?_ hj
    conv_rhs => rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hsum : (∑ j ∈ Finset.range 4, ‖iteratedCovGrad g 0 2 j S‖ ^ 2) ≤
      (C₁ * ‖ccTensorToHs g 2 4 S‖) ^ 2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hj' 2)
  calc
    _ ≤ C₀ ^ 2 * (C₁ * ‖ccTensorToHs g 2 4 S‖) ^ 2 :=
      hp.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
    _ = _ := by ring

/-- For small positive times, heat flow has a t⁻² pointwise tensor-norm
bound, uniform over the entire manifold and all alternating L² inputs. -/
theorem exists_uniform_twoFormHeat_smallTime_fiberNormSq_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      ∀ (f : (tensorL2AlternatingProjection g 2).range) (x : M),
        riemannianFiberNormSq g 0 2 x
          ((smoothFormToTensor g (smoothTwoFormHeatSemigroup g o t ht f)).toSection x) ≤
            (C / t ^ 2) ^ 2 * ‖f‖ ^ 2 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨C₀, hC₀, hpoint⟩ := pointwise_tensor_hs4 g o
  obtain ⟨C₁, hC₁, hheat⟩ := exists_twoFormHeatSemigroup_sobolev_bound g o 2
  refine ⟨C₀ * C₁, by positivity, fun t ht ht1 f x => ?_⟩
  obtain ⟨u, hu, hbound⟩ := hheat t ht ht1 f
  let S := smoothFormToTensor g (smoothTwoFormHeatSemigroup g o t ht f)
  have hrepr : ccTensorToHs g 2 4 S = u := by
    apply tensorHsToL2_injective (by norm_num : (0 : ℝ) ≤ 4)
    rw [tensorHsToL2_ccTensorToHs, hu]
    exact congrArg Subtype.val (smoothTwoFormHeatSemigroup_toL2 g o t ht f)
  have hp := hpoint S x
  rw [hrepr] at hp
  calc
    _ ≤ C₀ ^ 2 * ((C₁ / t ^ 2) * ‖f‖) ^ 2 :=
      hp.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hbound 2) (sq_nonneg _))
    _ = _ := by ring

/-- Heat flow from a smooth form has a pointwise bound independent of positive
time, controlled by two powers of the actual shifted Hodge Laplacian of that
same initial form. -/
theorem exists_uniform_twoFormHeat_smoothInput_fiberNormSq_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 < t)
      (α : DifferentialForm I M 2) (x : M),
      riemannianFiberNormSq g 0 2 x
        ((smoothFormToTensor g (smoothTwoFormHeatSemigroup g o t ht
          (smoothFormToAlternatingL2 g 2 α))).toSection x) ≤
        C ^ 2 * ‖smoothFormToAlternatingL2 g 2
          (((metricHodgeLaplacianTwoForm g o +
            (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
              (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2) α)‖ ^ 2 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨C₀, hC₀, hpoint⟩ := pointwise_tensor_hs4 g o
  obtain ⟨C₁, hC₁, hheat⟩ := exists_twoFormHeatSemigroup_smoothInput_sobolev_bound g o 2
  refine ⟨C₀ * C₁, by positivity, fun t ht α x => ?_⟩
  obtain ⟨u, hu, hbound⟩ := hheat t ht.le α
  let S := smoothFormToTensor g (smoothTwoFormHeatSemigroup g o t ht
    (smoothFormToAlternatingL2 g 2 α))
  have hrepr : ccTensorToHs g 2 4 S = u := by
    apply tensorHsToL2_injective (by norm_num : (0 : ℝ) ≤ 4)
    rw [tensorHsToL2_ccTensorToHs, hu]
    exact congrArg Subtype.val (smoothTwoFormHeatSemigroup_toL2 g o t ht _)
  have hp := hpoint S x
  rw [hrepr] at hp
  exact (hp.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hbound 2) (sq_nonneg _))).trans_eq (by ring)

end IndexTheory.Analysis
