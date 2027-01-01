import IndexTheory.Analysis.TwoFormHeatSobolevBounds
import IndexTheory.Analysis.TwoFormHeatJetBound

/-! # Small-time covariant derivative bounds for two-form heat flow -/

noncomputable section

open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.TensorMetric DifferentialGeometry.Geometry.Connection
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

/-- Every covariant derivative of two-form heat flow has a polynomial small-time bound.
The constant is uniform in the time, base point and alternating `L²` input. -/
theorem exists_twoFormHeat_covariantDerivative_smallTime_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      ∀ (f : (tensorL2AlternatingProjection g 2).range) (x : M),
        riemannianFiberNormSq g 0 (2 + n) x
          ((iteratedCovGrad g 0 2 n
            (smoothFormToTensor g (smoothTwoFormHeatSemigroup g o t ht f))).toSection x) ≤
          (C / t ^ (n + 2)) ^ 2 * ‖f‖ ^ 2 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let σ : ℝ := ((2 * (n + 2) : ℕ) : ℝ)
  let τ : ℝ := ((3 + n : ℕ) : ℝ)
  have hτσ : τ ≤ σ := by dsimp [τ, σ]; exact_mod_cast (by omega : 3 + n ≤ 2 * (n + 2))
  let A : TensorHs g 0 2 σ →L[ℝ] TensorHs g 0 2 τ := tensorHsInclusion hτσ
  obtain ⟨C₀, hC₀, hpoint⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical g 0 (2 + n)
  obtain ⟨C₁, hC₁, hjet⟩ := hsJet_le g (2 + n) 3
  obtain ⟨C₂, hC₂, hgrad⟩ := ccGrad_le g 2 n 3
  obtain ⟨C₃, hC₃, hheat⟩ := exists_twoFormHeatSemigroup_sobolev_bound g o (n + 2)
  refine ⟨C₀ * C₁ * C₂ * ‖A‖ * C₃, by positivity, fun t ht ht1 f x => ?_⟩
  obtain ⟨u, hu, hub⟩ := hheat t ht ht1 f
  let S := smoothFormToTensor g (smoothTwoFormHeatSemigroup g o t ht f)
  have he : ccTensorToHs g 2 σ S = u := by
    apply tensorHsToL2_injective (by dsimp [σ]; positivity)
    rw [tensorHsToL2_ccTensorToHs, hu]
    exact congrArg Subtype.val (smoothTwoFormHeatSemigroup_toL2 g o t ht f)
  have hAu : A u = ccTensorToHs g 2 τ S := by
    rw [← he]
    exact tensorHsInclusion_ccTensorToHs g 2 hτσ S
  have hs : ‖ccTensorToHs g 2 τ S‖ ≤ ‖A‖ * ((C₃ / t ^ (n + 2)) * ‖f‖) := by
    rw [← hAu]
    exact (A.le_opNorm u).trans (mul_le_mul_of_nonneg_left hub A.opNorm_nonneg)
  let D := iteratedCovGrad g 0 2 n S
  have hp := hpoint D x
  rw [o.dimension_eq] at hp
  norm_num only [Nat.reduceDiv, Nat.reduceAdd] at hp
  have hj : (∑ j ∈ Finset.range 4, ‖iteratedCovGrad g 0 (2 + n) j D‖) ≤
      C₁ * (C₂ * (‖A‖ * ((C₃ / t ^ (n + 2)) * ‖f‖))) := by
    refine (hjet D).trans (mul_le_mul_of_nonneg_left ?_ hC₁)
    exact (hgrad S).trans (mul_le_mul_of_nonneg_left hs hC₂)
  have hsum : (∑ j ∈ Finset.range 4, ‖iteratedCovGrad g 0 (2 + n) j D‖ ^ 2) ≤
      (C₁ * (C₂ * (‖A‖ * ((C₃ / t ^ (n + 2)) * ‖f‖)))) ^ 2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hj 2)
  calc
    _ ≤ C₀ ^ 2 * (C₁ * (C₂ * (‖A‖ * ((C₃ / t ^ (n + 2)) * ‖f‖)))) ^ 2 :=
      hp.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
    _ = _ := by ring

end IndexTheory.Analysis
