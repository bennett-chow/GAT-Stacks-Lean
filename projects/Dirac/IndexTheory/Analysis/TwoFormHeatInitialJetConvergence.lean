import IndexTheory.Analysis.TwoFormHeatInitialConvergence
import DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.SharpC0JetSum

/-! # Uniform covariant-jet initial convergence of smooth two-form heat flow -/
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
variable [NeZero (Module.finrank ℝ E)]

include o in
private theorem covariant_jet_sobolev_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g 0 2) (x : M),
      riemannianFiberNormSq g 0 (2 + n) x ((iteratedCovGrad g 0 2 n S).toSection x) ≤
        C ^ 2 * ‖ccTensorToHs g 2 ((3 + n : ℕ) : ℝ) S‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hpoint⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical g 0 (2 + n)
  obtain ⟨C₁, hC₁, hjet⟩ := hsJet_le g (2 + n) 3
  obtain ⟨C₂, hC₂, hgrad⟩ := ccGrad_le g 2 n 3
  refine ⟨C₀ * C₁ * C₂, by positivity, fun S x => ?_⟩
  let D := iteratedCovGrad g 0 2 n S
  have hp := hpoint D x
  rw [o.dimension_eq] at hp
  norm_num only [Nat.reduceDiv, Nat.reduceAdd] at hp
  have hj : (∑ j ∈ Finset.range 4, ‖iteratedCovGrad g 0 (2 + n) j D‖) ≤
      C₁ * (C₂ * ‖ccTensorToHs g 2 ((3 + n : ℕ) : ℝ) S‖) :=
    (hjet D).trans (mul_le_mul_of_nonneg_left (hgrad S) hC₁)
  have hsum : (∑ j ∈ Finset.range 4, ‖iteratedCovGrad g 0 (2 + n) j D‖ ^ 2) ≤
      (C₁ * (C₂ * ‖ccTensorToHs g 2 ((3 + n : ℕ) : ℝ) S‖)) ^ 2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hj 2)
  calc
    _ ≤ C₀ ^ 2 * (C₁ * (C₂ * ‖ccTensorToHs g 2 ((3 + n : ℕ) : ℝ) S‖)) ^ 2 :=
      hp.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
    _ = _ := by ring

omit [NeZero (Module.finrank ℝ E)] in
/-- Every covariant derivative of heat flow from a smooth two-form tends
uniformly to the corresponding derivative of that same initial form. This
uses the actual metric norm, uniformly over the entire compact manifold. -/
theorem tendstoUniformly_twoFormHeat_covariantDerivative_zero (n : ℕ)
    (α : DifferentialForm I M 2) :
    TendstoUniformly (fun t : ℝ => fun x : M => if ht : 0 < t then
        riemannianFiberNormSq g 0 (2 + n) x
          ((iteratedCovGrad g 0 2 n (smoothFormToTensor g
            (smoothTwoFormHeatSemigroup g o t ht (smoothFormToAlternatingL2 g 2 α) - α))).toSection x)
      else 0) (fun _ => 0) (nhdsWithin 0 (Set.Ioi 0)) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let σ : ℝ := ((2 * (n + 2) : ℕ) : ℝ)
  let τ : ℝ := ((3 + n : ℕ) : ℝ)
  have hτσ : τ ≤ σ := by dsimp [τ, σ]; exact_mod_cast (by omega : 3 + n ≤ 2 * (n + 2))
  let A : TensorHs g 0 2 σ →L[ℝ] TensorHs g 0 2 τ := tensorHsInclusion hτσ
  let u₀ := ccTensorToHs g 2 σ (smoothFormToTensor g α)
  let u : ℝ → TensorHs g 0 2 σ := fun t => if ht : 0 < t then
    ccTensorToHs g 2 σ (smoothFormToTensor g
      (smoothTwoFormHeatSemigroup g o t ht (smoothFormToAlternatingL2 g 2 α))) else u₀
  have hu : Filter.Tendsto u (nhdsWithin 0 (Set.Ioi 0)) (nhds u₀) :=
    tendsto_smoothTwoFormHeatSemigroup_toHs_zero g o (n + 2) α
  have hdiff : Filter.Tendsto (fun t => A (u t - u₀)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [Function.comp_def, sub_self, map_zero] using (A.continuous.tendsto (u₀ - u₀)).comp
      (hu.sub tendsto_const_nhds)
  obtain ⟨C, _, hbound⟩ := covariant_jet_sobolev_bound g o n
  have hmajor : Filter.Tendsto (fun t => C ^ 2 * ‖A (u t - u₀)‖ ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] using
      (hdiff.norm.pow 2).const_mul (C ^ 2)
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [hmajor.eventually (eventually_lt_nhds hε), self_mem_nhdsWithin] with t ht hpos
  have hpos' : 0 < t := hpos
  intro x
  rw [dite_eq_left hpos', dist_zero_left, Real.norm_eq_abs,
    abs_of_nonneg (riemannianFiberNormSq_nonneg g 0 (2 + n) x _)]
  have he : A (u t - u₀) = ccTensorToHs g 2 τ (smoothFormToTensor g
      (smoothTwoFormHeatSemigroup g o t hpos' (smoothFormToAlternatingL2 g 2 α) - α)) := by
    rw [map_sub]
    dsimp only [A, u, u₀]
    rw [dite_eq_left hpos', tensorHsInclusion_ccTensorToHs, tensorHsInclusion_ccTensorToHs]
    exact (map_sub ((ccToHsLin g 2 τ).comp (smoothFormToTensor g)) _ _).symm
  exact (hbound _ x).trans_lt (by simpa only [he] using ht)

end IndexTheory.Analysis
