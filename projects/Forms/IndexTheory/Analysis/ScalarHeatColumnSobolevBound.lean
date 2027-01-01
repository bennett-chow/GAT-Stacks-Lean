import IndexTheory.Analysis.TensorHeatSobolevSmallTime
import DifferentialGeometry.Analysis.Heat.Kernel.Regularity
import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Embedding.SmoothCoreL2
import DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.SharpC0JetSum
import DifferentialGeometry.Topology.Manifold.Orientation

/-! # Polynomial Sobolev bounds for actual scalar heat-kernel columns -/
noncomputable section
open Bundle Manifold DifferentialGeometry MeasureTheory Set
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.TensorMetric
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual scalar heat-kernel column, bundled with its spatial smoothness. -/
def scalarHeatKernelColumn (t : ℝ) (ht : 0 < t) (y : M) : SmoothScalar g :=
  ⟨fun x => heatKernel g t x y, heatKernel_left_contMDiff g ht y⟩

private def flowSlice (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (t : ℝ) (ht : 0 < t) : SmoothScalar g :=
  scalarHeatFlowSlice g f (show t / 2 < t + 1 by linarith) (half_pos ht)
    ⟨(half_lt_self ht).le, by linarith⟩

private theorem slice_sobolev (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      ∀ f : Lp ℝ 2 (riemannianVolumeMeasure I M g),
        ‖ccTensorToHs g 0 ((2 * n : ℕ) : ℝ)
          (scalarCcLift g (flowSlice g f t ht))‖ ≤ (C / t ^ n) * ‖f‖ := by
  obtain ⟨C, hC, hb⟩ := exists_tensorHeatSemigroup_sobolev_smallTime_bound g 0 0 n
  refine ⟨C, hC, fun t ht ht1 f => ?_⟩
  let U := (tensor00ScalarL2Equiv g).symm f
  have he : ccTensorToHs g 0 ((2 * n : ℕ) : ℝ)
      (scalarCcLift g (flowSlice g f t ht)) =
      DifferentialGeometry.Analysis.Spectral.tensorHeatSemigroupHs g 0 0
        ((2 * n : ℕ) : ℝ) ht U := by
    apply tensorHsToL2_injective (by positivity)
    rw [tensorHsToL2_ccTensorToHs, heat_semigroup_into_tensorHs]
    apply (tensor00ScalarL2Equiv g).injective
    rw [tensor00ScalarL2Equiv_tensorHeatSemigroup g ht.le]
    change tensor00ToScalarL2 g (SmoothCcTensor.toL2 (scalarCcLift g (flowSlice g f t ht))) = _
    rw [tensor00ToScalarL2_toL2]
    rw [scalar0ToLp_scalarCcLift]
    simpa only [U, flowSlice, LinearIsometryEquiv.apply_symm_apply] using
      scalarHeatFlowSlice_toL2_eq_heatSemigroup g f
        (show t / 2 < t + 1 by linarith) (half_pos ht)
        (show t ∈ Icc (t / 2) (t + 1) from ⟨(half_lt_self ht).le, by linarith⟩)
  rw [he]
  simpa only [U, LinearIsometryEquiv.norm_map] using hb t ht ht1 U

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M] in
private lemma tensorEval_zero_zero_scalar0
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 0) (x : M) :
    ((S.toFun x) (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E)
      (1 : ℝ))) Fin.elim0 =
      TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) S.toSection x := by
  unfold TensorRSField.scalar0 TensorRSField.rs0
  simp only [SmoothCcTensor.toFun_apply, Tensor0SField.toScalarField]
  rfl


omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M] in
private lemma separableForm_zero_apply
    (g : SmoothRiemannianMetric I M) (x : M) (v : Fin 0 → E) (w : Fin 0 → E) :
    (separableFormAt (I := I) (M := M) g x 0) v w = 1 := by
  rw [separableFormAt_apply]
  simp


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M] in
private lemma tensorInnerPointwise_smooth_zero_zero
    (g : SmoothRiemannianMetric I M) (S T : SmoothCcTensor g 0 0) (x : M) :
    tensorInnerPointwise (I := I) (M := M) g 0 0 x (S.toFun x) (T.toFun x) =
      TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) S.toSection x *
        TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) T.toSection x := by
  unfold tensorInnerPointwise
  rw [tensorInnerPointwise_0s_zero_arity]
  rw [lowerAllUpperIndices_apply]
  rw [lowerAllUpperIndices_apply]
  have hS : (separableFormAt (I := I) (M := M) g x 0
        (fun i : Fin 0 => (Fin.elim0 : Fin 0 → E) (Fin.castAdd 0 i))) =
      ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ) := by
    apply ContinuousMultilinearMap.ext
    intro w
    exact separableForm_zero_apply (I := I) (M := M) g x
      (fun i : Fin 0 => (Fin.elim0 : Fin 0 → E) (Fin.castAdd 0 i)) w
  rw [hS]
  change ((S.toFun x) (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E)
    (1 : ℝ))) Fin.elim0 *
      ((T.toFun x) (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E)
        (1 : ℝ))) Fin.elim0 =
    TensorRSField.scalar0 S.toSection x * TensorRSField.scalar0 T.toSection x
  rw [tensorEval_zero_zero_scalar0 (I := I) (M := M) g S x]
  rw [tensorEval_zero_zero_scalar0 (I := I) (M := M) g T x]


omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] in
/-- The canonical scalar lift has the original scalar squared norm in every fibre. -/
theorem riemannianFiberNormSq_scalarCcLift (f : SmoothScalar g) (x : M) :
    riemannianFiberNormSq g 0 0 x ((scalarCcLift g f).toSection x) = f.toFun x ^ 2 := by
  rw [riemannianFiberNormSq_eq_tensorInnerPointwise]
  change tensorInnerPointwise g 0 0 x ((scalarCcLift g f).toFun x) ((scalarCcLift g f).toFun x) = _
  rw [tensorInnerPointwise_smooth_zero_zero]
  have he : TensorRSField.scalar0 (scalarCcLift g f).toSection x = f.toFun x :=
    congrArg (fun a : SmoothScalar g => a.toFun x) (scalar0Cc_scalarCcLift g f)
  rw [he, sq]

private theorem pointwise_tensor_hs4 (o : ManifoldOrientation I M 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g 0 0) (x : M),
      riemannianFiberNormSq g 0 0 x (S.toSection x) ≤
        C ^ 2 * ‖ccTensorToHs g 0 4 S‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hpoint⟩ :=
    exists_riemannianFiberNorm_le_iteratedCovGrad_l2_jetSum_supercritical g 0 0
  obtain ⟨C₁, hC₁, hjet⟩ := hsJet_le g 0 4
  refine ⟨C₀ * C₁, by positivity, fun S x => ?_⟩
  have hp := hpoint S x
  rw [o.dimension_eq] at hp
  norm_num only [Nat.reduceDiv, Nat.reduceAdd] at hp
  have hj := hjet S
  change (∑ j ∈ Finset.range 5, ‖iteratedCovGrad g 0 0 j S‖) ≤
    C₁ * ‖ccTensorToHs g 0 4 S‖ at hj
  have hj' : (∑ j ∈ Finset.range 4, ‖iteratedCovGrad g 0 0 j S‖) ≤
      C₁ * ‖ccTensorToHs g 0 4 S‖ := by
    apply le_trans ?_ hj
    conv_rhs => rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (norm_nonneg _)
  have hsum : (∑ j ∈ Finset.range 4, ‖iteratedCovGrad g 0 0 j S‖ ^ 2) ≤
      (C₁ * ‖ccTensorToHs g 0 4 S‖) ^ 2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hj' 2)
  calc
    _ ≤ C₀ ^ 2 * (C₁ * ‖ccTensorToHs g 0 4 S‖) ^ 2 :=
      hp.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
    _ = _ := by ring


private theorem scalar_heat_pointwise (o : ManifoldOrientation I M 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) (x : M),
        |scalarHeatFlow g f t x| ≤ (C / t ^ 2) * ‖f‖ := by
  obtain ⟨C₀, hC₀, hp⟩ := pointwise_tensor_hs4 g o
  obtain ⟨C₁, hC₁, hs⟩ := slice_sobolev g 2
  refine ⟨C₀ * C₁, by positivity, fun t ht ht1 f x => ?_⟩
  have h := hp (scalarCcLift g (flowSlice g f t ht)) x
  rw [riemannianFiberNormSq_scalarCcLift] at h
  have hS := hs t ht ht1 f
  have hsq : (scalarHeatFlow g f t x) ^ 2 ≤ ((C₀ * C₁ / t ^ 2) * ‖f‖) ^ 2 :=
    (h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hS 2) (sq_nonneg _))).trans_eq (by ring)
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp (by simpa only [sq_abs] using hsq)

/-- In dimension four, scalar heat-kernel columns satisfy a uniform polynomial L² bound. -/
theorem exists_scalarHeatKernelColumn_l2_smallTime_bound (o : ManifoldOrientation I M 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 → ∀ y : M,
      ‖smoothToLp g (scalarHeatKernelColumn g t ht y)‖ ≤ C / t ^ 2 := by
  obtain ⟨C, hC, hp⟩ := scalar_heat_pointwise g o
  refine ⟨C, hC, fun t ht ht1 y => ?_⟩
  let f := smoothToLp g (scalarHeatKernelColumn g t ht y)
  have he : ‖f‖ ^ 2 = scalarHeatFlow g f t y := by
    rw [← real_inner_self_eq_norm_sq, smoothToLp_inner_eq_integral_mul,
      ← integral_heatKernel_mul_eq_scalarHeatFlow g f ht y]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp (scalarHeatKernelColumn g t ht y).memLp_two] with z hz
    change heatKernel g t z y * heatKernel g t z y = heatKernel g t y z * f z
    rw [heatKernel_symm g t y z]
    exact congrArg (fun a => heatKernel g t z y * a) hz.symm
  have hb : ‖f‖ * ‖f‖ ≤ (C / t ^ 2) * ‖f‖ := by
    rw [← sq, he]
    exact (le_abs_self _).trans (hp t ht ht1 f y)
  by_cases hf : ‖f‖ = 0
  · change ‖f‖ ≤ _
    rw [hf]
    positivity
  · exact le_of_mul_le_mul_right hb (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hf))

/-- Every even Sobolev norm of the actual scalar heat-kernel column has a uniform
small-time polynomial bound. -/
theorem exists_scalarHeatKernelColumn_sobolev_smallTime_bound
    (o : ManifoldOrientation I M 4) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 → ∀ y : M,
      ‖ccTensorToHs g 0 ((2 * n : ℕ) : ℝ)
        (scalarCcLift g (scalarHeatKernelColumn g t ht y))‖ ≤ C / t ^ (n + 2) := by
  obtain ⟨C₀, hC₀, hs⟩ := slice_sobolev g n
  obtain ⟨C₁, hC₁, hl⟩ := exists_scalarHeatKernelColumn_l2_smallTime_bound g o
  refine ⟨C₀ * C₁ * (2 : ℝ) ^ (n + 2), by positivity, fun t ht ht1 y => ?_⟩
  let f := smoothToLp g (scalarHeatKernelColumn g (t / 2) (half_pos ht) y)
  have he : scalarHeatKernelColumn g t ht y = flowSlice g f (t / 2) (half_pos ht) := by
    apply SmoothScalar.ext
    funext x
    change heatKernel g t x y = scalarHeatFlow g f (t / 2) x
    rw [← integral_heatKernel_mul_eq_scalarHeatFlow g f (half_pos ht) x]
    have hconv := heatKernel_convolution g (half_pos ht) (half_pos ht) x y
    rw [add_halves] at hconv
    rw [← hconv]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp
      (scalarHeatKernelColumn g (t / 2) (half_pos ht) y).memLp_two] with z hz
    exact congrArg (fun a => heatKernel g (t / 2) x z * a) hz.symm
  rw [he]
  have hh : t / 2 ≤ 1 := by linarith
  calc
    _ ≤ (C₀ / (t / 2) ^ n) * ‖f‖ := hs (t / 2) (half_pos ht) hh f
    _ ≤ (C₀ / (t / 2) ^ n) * (C₁ / (t / 2) ^ 2) :=
      mul_le_mul_of_nonneg_left (hl (t / 2) (half_pos ht) hh y) (by positivity)
    _ = _ := by rw [div_pow, div_pow, pow_add, pow_add]; field_simp

end IndexTheory.Analysis
