import IndexTheory.Analysis.TensorFirstOrderLaplacianBound
import IndexTheory.Analysis.TensorLaplacianScalarCommutator
import Mathlib.Tactic.Linter

/-! # Finite-jet bounds for scalar cutoffs and their Laplace commutators -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.TensorMetric DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral DifferentialGeometry.Analysis.Elliptic
open scoped Manifold ContDiff BigOperators
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- A Laplace-type operator after a smooth zeroth-order tensor field has a
uniform bound by the original tensor's derivatives through order two. -/
theorem exists_laplaceType_zeroOrder_tensorField_bound
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (Q K : HomTensorRSField (E := E) (M := M) 0 s s I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g 0 s) (x : M),
      let P := homTensorRSFieldApply g 0 s s Q S
      riemannianFiberNormSq g 0 s x
        ((homTensorRSFieldApply g 0 s s K P - rawTensorConnLapSmooth g 0 s P).toSection x) ≤
      C * ∑ i ∈ Finset.range 3, riemannianFiberNormSq g 0 (s + i) x
        ((iteratedCovGrad g 0 s i S).toSection x) := by
  classical
  obtain ⟨C, hC, hQ⟩ := exists_homTensorRSFieldApply_iteratedCovGrad_window_bound g 0 s s Q
  obtain ⟨CK, hCK, hK⟩ := exists_homTensorRSFieldApply_iteratedCovGrad_window_bound g 0 s s K
  let d : ℝ := (Module.finrank ℝ E : ℝ) ^ 2
  have hC0 := hC 0
  have hC2 := hC 2
  have hCK0 := hCK 0
  refine ⟨2 * CK 0 * C 0 + 2 * d * C 2, by dsimp [d]; positivity, fun S x => ?_⟩
  let P := homTensorRSFieldApply g 0 s s Q S
  let F : ℕ → ℝ := fun i => riemannianFiberNormSq g 0 (s + i) x
    ((iteratedCovGrad g 0 s i S).toSection x)
  have hF (i : ℕ) : 0 ≤ F i := riemannianFiberNormSq_nonneg g 0 (s + i) x _
  have h13 : (∑ i ∈ Finset.range 1, F i) ≤ ∑ i ∈ Finset.range 3, F i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    intro i _ _
    exact hF i
  have hP₀ : riemannianFiberNormSq g 0 s x (P.toSection x) ≤
      C 0 * ∑ i ∈ Finset.range 3, F i := by
    have hh := hQ S 0 x
    simp only [iteratedCovGrad_zero, Nat.add_zero, Nat.reduceAdd] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left h13 (hC 0))
  have hP₂ : riemannianFiberNormSq g 0 (s + 1 + 1) x
      ((covGrad g 0 (s + 1) (covGrad g 0 s P)).toSection x) ≤
      C 2 * ∑ i ∈ Finset.range 3, F i := by
    simpa only [iteratedCovGrad_succ, iteratedCovGrad_zero, Nat.add_zero,
      Nat.reduceAdd] using hQ S 2 x
  have hKP : riemannianFiberNormSq g 0 s x
      ((homTensorRSFieldApply g 0 s s K P).toSection x) ≤
      (CK 0 * C 0) * ∑ i ∈ Finset.range 3, F i := by
    have hh := hK P 0 x
    simp only [iteratedCovGrad_zero, Nat.add_zero, Nat.reduceAdd,
      Finset.sum_range_one] at hh
    exact (hh.trans (mul_le_mul_of_nonneg_left hP₀ (hCK 0))).trans_eq (by ring)
  have hLP : riemannianFiberNormSq g 0 s x
      ((rawTensorConnLapSmooth g 0 s P).toSection x) ≤
      (d * C 2) * ∑ i ∈ Finset.range 3, F i := by
    exact ((rawConnLap_fiberNormSq_le_secondCovGrad g s P x).trans
      (mul_le_mul_of_nonneg_left hP₂ (sq_nonneg _))).trans_eq (by ring)
  change riemannianFiberNormSq g 0 s x
      ((homTensorRSFieldApply g 0 s s K P).toSection x -
        (rawTensorConnLapSmooth g 0 s P).toSection x) ≤ _
  refine (riemannianFiberNormSq_sub_le g 0 s x _ _).trans ?_
  dsimp only [F] at hKP hLP ⊢
  nlinarith

/-- A scalar cutoff preserves the second-order pointwise bound for a Laplace-type operator. -/
theorem exists_laplaceType_scalarSmul_jet_bound
    (g : SmoothRiemannianMetric I M) (s : ℕ) (χ : C^∞⟮I, M; ℝ⟯)
    (K : HomTensorRSField (E := E) (M := M) 0 s s I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g 0 s) (x : M),
      let P := scalarSmul g 0 s χ S
      riemannianFiberNormSq g 0 s x
        ((homTensorRSFieldApply g 0 s s K P - rawTensorConnLapSmooth g 0 s P).toSection x) ≤
      C * ∑ i ∈ Finset.range 3, riemannianFiberNormSq g 0 (s + i) x
        ((iteratedCovGrad g 0 s i S).toSection x) := by
  let Q : HomTensorRSField (E := E) (M := M) 0 s s I :=
    ⟨fun x => χ x • (ContinuousLinearMap.id ℝ (TensorRSSpace 0 s I x)),
      Realization.contMDiff_clm_section_of_pointwise (I := I) (M := M)
        (V₁ := fun x : M => TensorRSSpace 0 s I x)
        (V₂ := fun x : M => TensorRSSpace 0 s I x)
        (φ := fun x => χ x • (ContinuousLinearMap.id ℝ (TensorRSSpace 0 s I x)))
        (fun Y => χ.contMDiff.smul_section Y.contMDiff)⟩
  obtain ⟨C, hC, hb⟩ := exists_laplaceType_zeroOrder_tensorField_bound g s Q K
  refine ⟨C, hC, fun S x => ?_⟩
  have he : homTensorRSFieldApply g 0 s s Q S = scalarSmul g 0 s χ S := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro y
    rfl
  simpa only [he] using hb S x

/-- The actual scalar-cutoff commutator of a Laplace-type operator is first order. -/
theorem exists_laplaceType_scalar_commutator_firstOrder_bound
    (g : SmoothRiemannianMetric I M) (s : ℕ) (χ : C^∞⟮I, M; ℝ⟯)
    (K : HomTensorRSField (E := E) (M := M) 0 s s I) :
    let L := fun S : SmoothCcTensor g 0 s =>
      homTensorRSFieldApply g 0 s s K S - rawTensorConnLapSmooth g 0 s S
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g 0 s) (x : M),
      riemannianFiberNormSq g 0 s x
        ((L (scalarSmul g 0 s χ S) - scalarSmul g 0 s χ (L S)).toSection x) ≤
      C * ∑ i ∈ Finset.range 2, riemannianFiberNormSq g 0 (s + i) x
        ((iteratedCovGrad g 0 s i S).toSection x) := by
  obtain ⟨Q₀, Q₁, hQ⟩ := exists_laplaceType_scalar_commutator_coefficients g 0 s χ
  obtain ⟨C, hC, hb⟩ := exists_firstOrder_tensorField_jet_bound g s Q₀ Q₁
  refine ⟨C 0, hC 0, fun S x => ?_⟩
  dsimp only
  rw [hQ K S]
  simpa only [iteratedCovGrad_zero, Nat.add_zero, Nat.reduceAdd] using hb S 0 x

end IndexTheory.Analysis
