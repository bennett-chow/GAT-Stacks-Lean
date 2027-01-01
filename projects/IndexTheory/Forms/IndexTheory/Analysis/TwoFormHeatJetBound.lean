import IndexTheory.Analysis.TwoFormHeatEvaluation
import DifferentialGeometry.Analysis.Spectral.Tensor.SmoothSection.CompactChartJetBound
import DifferentialGeometry.Analysis.Sobolev.Embedding.Reverse.HebeyToHilbertSobolev

/-! # Uniform covariant jet bounds for positive-time two-form heat flow -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
variable [NeZero (Module.finrank ℝ E)]

private def heatSobolevLinear (σ t : ℝ) (ht : 0 < t) :
    (tensorL2AlternatingProjection g 2).range →ₗ[ℝ] TensorHs g 0 2 σ :=
  (ccToHsLin g 2 σ).comp ((smoothFormToTensor g).comp (smoothTwoFormHeatSemigroup g o t ht))

private theorem heatSobolevLinear_toL2 {σ : ℝ} (hσ : 0 ≤ σ) (t : ℝ) (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 2).range) :
    tensorHsToL2 (tensorResolventL2_isCompactOperator g 0 2) hσ
        (heatSobolevLinear g o σ t ht f) =
      (twoFormHeatSemigroup g o t f : TensorL2 0 2 g) := by
  change tensorHsToL2 _ hσ
    (ccTensorToHs g 2 σ (smoothFormToTensor g (smoothTwoFormHeatSemigroup g o t ht f))) = _
  rw [tensorHsToL2_ccTensorToHs]
  exact congrArg Subtype.val (smoothTwoFormHeatSemigroup_toL2 g o t ht f)

private theorem heatSobolevLinear_continuous {σ : ℝ} (hσ : 0 ≤ σ) (t : ℝ) (ht : 0 < t) :
    Continuous (heatSobolevLinear g o σ t ht) := by
  let hc := tensorResolventL2_isCompactOperator g 0 2
  let J := tensorHsToL2 hc hσ
  apply (heatSobolevLinear g o σ t ht).continuous_of_seq_closed_graph
  intro u x y hux huy
  apply tensorHsToL2_injective hσ
  have hy := (J.continuous.tendsto y).comp huy
  have hy' : Filter.Tendsto
      (fun n => (twoFormHeatSemigroup g o t (u n) : TensorL2 0 2 g))
      Filter.atTop (nhds (J y)) := by
    change Filter.Tendsto (fun n => J (heatSobolevLinear g o σ t ht (u n)))
      Filter.atTop (nhds (J y)) at hy
    simpa only [J, heatSobolevLinear_toL2] using hy
  have hx := (((tensorL2AlternatingProjection g 2).range.subtypeL.comp
    (twoFormHeatSemigroup g o t)).continuous.tendsto x).comp hux
  exact (tendsto_nhds_unique hy' hx).trans (heatSobolevLinear_toL2 g o hσ t ht x).symm

private def heatSobolevCLM (σ : ℝ) (hσ : 0 ≤ σ) (t : ℝ) (ht : 0 < t) :
    (tensorL2AlternatingProjection g 2).range →L[ℝ] TensorHs g 0 2 σ :=
  ⟨heatSobolevLinear g o σ t ht, heatSobolevLinear_continuous g o hσ t ht⟩

omit [NeZero (Module.finrank ℝ E)] in
/-- Every covariant derivative of positive-time heat flow has an intrinsic
bound uniform over the manifold and all alternating L² inputs. The constant
may depend on the derivative order and the positive time. -/
theorem exists_uniform_twoFormHeat_covariantDerivative_bound
    (n : ℕ) (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : (tensorL2AlternatingProjection g 2).range) (x : M),
      riemannianFiberNormSq g 0 (2 + n) x
        ((iteratedCovGrad g 0 2 n
          (smoothFormToTensor g (smoothTwoFormHeatSemigroup g o t ht f))).toSection x) ≤
        C ^ 2 * ‖f‖ ^ 2 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨C₀, hC₀, hpoint⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical g 0 (2 + n)
  obtain ⟨C₁, hC₁, hjet⟩ := hsJet_le g (2 + n) 3
  obtain ⟨C₂, hC₂, hgrad⟩ := ccGrad_le g 2 n 3
  let A := heatSobolevCLM g o ((3 + n : ℕ) : ℝ) (by positivity) t ht
  refine ⟨C₀ * C₁ * C₂ * ‖A‖, by positivity, fun f x => ?_⟩
  let S := smoothFormToTensor g (smoothTwoFormHeatSemigroup g o t ht f)
  let D := iteratedCovGrad g 0 2 n S
  have hp := hpoint D x
  rw [o.dimension_eq] at hp
  norm_num only [Nat.reduceDiv, Nat.reduceAdd] at hp
  have hj : (∑ j ∈ Finset.range 4, ‖iteratedCovGrad g 0 (2 + n) j D‖) ≤
      C₁ * (C₂ * (‖A‖ * ‖f‖)) := by
    refine (hjet D).trans (mul_le_mul_of_nonneg_left ?_ hC₁)
    exact (hgrad S).trans (mul_le_mul_of_nonneg_left (A.le_opNorm f) hC₂)
  have hsum : (∑ j ∈ Finset.range 4, ‖iteratedCovGrad g 0 (2 + n) j D‖ ^ 2) ≤
      (C₁ * (C₂ * (‖A‖ * ‖f‖))) ^ 2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hj 2)
  calc
    _ ≤ C₀ ^ 2 * (C₁ * (C₂ * (‖A‖ * ‖f‖))) ^ 2 :=
      hp.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
    _ = _ := by ring

omit [NeZero (Module.finrank ℝ E)] in
/-- On every compact subset of a fixed chart, each coordinate derivative of
positive-time heat flow is uniformly bounded by the original L² input norm. -/
theorem exists_twoFormHeat_chartDerivative_bound
    (α : M) (J : Fin 2 → Fin (Module.finrank ℝ E)) (m : ℕ)
    (t : ℝ) (ht : 0 < t)
    {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hK : IsCompact K)
    (hKsub : K ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid
      (I := I) (M := M) α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : (tensorL2AlternatingProjection g 2).range) y, y ∈ K →
      ‖iteratedFDeriv ℝ m
        (tensorComponentEuclideanChart g 0 2
          (smoothFormToTensor g (smoothTwoFormHeatSemigroup g o t ht f)) α Fin.elim0 J) y‖ ≤
        C * ‖f‖ := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  let k : ℕ := 3 + m
  have hk : 2 * k > Module.finrank ℝ E + 2 * m := by rw [o.dimension_eq]; dsimp [k]; omega
  obtain ⟨C₀, hC₀, hchart⟩ := rawPullR_jet_le g 0 2 α Fin.elim0 J m k hk hK hKsub
  obtain ⟨C₁, hC₁, hpou⟩ := exists_toHs_norm_le_iteratedCovGrad_tensorL2Norm_sum g 0 2 (2 * k)
  obtain ⟨C₂, hC₂, hjet⟩ := hsJet_le g 2 (2 * (2 * k))
  let A := heatSobolevCLM g o ((2 * (2 * k) : ℕ) : ℝ) (by positivity) t ht
  refine ⟨C₀ * C₁ * C₂ * ‖A‖, by positivity, fun f y hy => ?_⟩
  let S := smoothFormToTensor g (smoothTwoFormHeatSemigroup g o t ht f)
  have hS := hpou S
  simp only [DifferentialGeometry.Analysis.Sobolev.Tensor.tensorL2Norm_toFun_eq_norm] at hS
  have hJ := (hjet S).trans (mul_le_mul_of_nonneg_left (A.le_opNorm f) hC₂)
  calc
    _ ≤ C₀ * ‖IntrinsicSobolev.SmoothCcTensor.toHs (2 * k) S‖ := hchart S y hy
    _ ≤ C₀ * (C₁ * (C₂ * (‖A‖ * ‖f‖))) :=
      mul_le_mul_of_nonneg_left
        (hS.trans (mul_le_mul_of_nonneg_left hJ hC₁)) hC₀
    _ = _ := by ring

end IndexTheory.Analysis
