import IndexTheory.Analysis.HomTensorL2JetBound
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.FiberNormJets
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Iterated.Linear
import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.SobolevBounds.Intrinsic.RoughLaplacianSecondDerivative

/-! # Pointwise bounds for a connection Laplacian after a first-order operator

A cutoff commutator of a connection Laplacian with a scalar
function has the form `Q₀ S + Q₁ ∇S`. Its image under a Laplace-type operator
therefore requires at most three derivatives of the input. The smooth coefficient
fields supply their own bounds by compactness.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral DifferentialGeometry.Analysis.Elliptic
open scoped Manifold ContDiff BigOperators

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- A smooth first-order tensor operator has a uniform finite-jet bound on a compact manifold. -/
theorem exists_firstOrder_tensorField_jet_bound
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (Q₀ : HomTensorRSField (E := E) (M := M) 0 s s I)
    (Q₁ : HomTensorRSField (E := E) (M := M) 0 (s + 1) s I) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ (S : SmoothCcTensor g 0 s) (j : ℕ) (x : M),
      riemannianFiberNormSq g 0 (s + j) x
        ((iteratedCovGrad g 0 s j
          (homTensorRSFieldApply g 0 s s Q₀ S +
            homTensorRSFieldApply g 0 (s + 1) s Q₁ (covGrad g 0 s S))).toSection x) ≤
      C j * ∑ i ∈ Finset.range (j + 2), riemannianFiberNormSq g 0 (s + i) x
        ((iteratedCovGrad g 0 s i S).toSection x) := by
  classical
  obtain ⟨C₀, hC₀, hb₀⟩ :=
    exists_homTensorRSFieldApply_iteratedCovGrad_window_bound g 0 s s Q₀
  obtain ⟨C₁, hC₁, hb₁⟩ :=
    exists_homTensorRSFieldApply_iteratedCovGrad_window_bound g 0 (s + 1) s Q₁
  refine ⟨fun j => 2 * C₀ j + 2 * C₁ j,
    fun j => add_nonneg (mul_nonneg (by norm_num) (hC₀ j))
      (mul_nonneg (by norm_num) (hC₁ j)), fun S j x => ?_⟩
  let F : ℕ → ℝ := fun i => riemannianFiberNormSq g 0 (s + i) x
    ((iteratedCovGrad g 0 s i S).toSection x)
  have hF (i : ℕ) : 0 ≤ F i := riemannianFiberNormSq_nonneg g 0 (s + i) x _
  have hsum₀ : (∑ i ∈ Finset.range (j + 1), F i) ≤
      ∑ i ∈ Finset.range (j + 2), F i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    intro i _ _
    exact hF i
  have hsum₁ : (∑ i ∈ Finset.range (j + 1), F (i + 1)) ≤
      ∑ i ∈ Finset.range (j + 2), F i := by
    have he := Finset.sum_range_succ' F (j + 1)
    have h0 := hF 0
    have hn : j + 1 + 1 = j + 2 := by omega
    rw [hn] at he
    linarith
  have h₀ := (hb₀ S j x).trans (mul_le_mul_of_nonneg_left hsum₀ (hC₀ j))
  have h₁ := hb₁ (covGrad g 0 s S) j x
  have hshift :
      (∑ i ∈ Finset.range (j + 1),
        riemannianFiberNormSq g 0 (s + 1 + i) x
          ((iteratedCovGrad g 0 (s + 1) i (covGrad g 0 s S)).toSection x)) =
      ∑ i ∈ Finset.range (j + 1), F (i + 1) := by
    apply Finset.sum_congr rfl
    intro i _
    exact riemannianFiberNormSq_iteratedCovGrad_covGrad_comm_rs g 0 s i S x
  rw [hshift] at h₁
  have h₁' := h₁.trans (mul_le_mul_of_nonneg_left hsum₁ (hC₁ j))
  rw [iteratedCovGrad_add]
  change riemannianFiberNormSq g 0 (s + j) x
      (((iteratedCovGrad g 0 s j (homTensorRSFieldApply g 0 s s Q₀ S)).toSection x) +
        ((iteratedCovGrad g 0 s j
          (homTensorRSFieldApply g 0 (s + 1) s Q₁ (covGrad g 0 s S))).toSection x)) ≤ _
  refine (riemannianFiberNormSq_add_le g 0 (s + j) x _ _).trans ?_
  dsimp only [F] at h₀ h₁' ⊢
  nlinarith

variable [NeZero (Module.finrank ℝ E)]

/-- A Laplace-type operator applied after a smooth first-order tensor operator is
controlled pointwise by the input derivatives of orders zero through three. -/
theorem exists_laplaceType_firstOrder_tensorField_bound
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (Q₀ : HomTensorRSField (E := E) (M := M) 0 s s I)
    (Q₁ : HomTensorRSField (E := E) (M := M) 0 (s + 1) s I)
    (K : HomTensorRSField (E := E) (M := M) 0 s s I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensor g 0 s) (x : M),
      let P := homTensorRSFieldApply g 0 s s Q₀ S +
        homTensorRSFieldApply g 0 (s + 1) s Q₁ (covGrad g 0 s S)
      riemannianFiberNormSq g 0 s x
        ((homTensorRSFieldApply g 0 s s K P - rawTensorConnLapSmooth g 0 s P).toSection x) ≤
      C * ∑ i ∈ Finset.range 4, riemannianFiberNormSq g 0 (s + i) x
        ((iteratedCovGrad g 0 s i S).toSection x) := by
  classical
  obtain ⟨C, hC, hP⟩ := exists_firstOrder_tensorField_jet_bound g s Q₀ Q₁
  obtain ⟨CK, hCK, hK⟩ :=
    exists_homTensorRSFieldApply_iteratedCovGrad_window_bound g 0 s s K
  let d : ℝ := (Module.finrank ℝ E : ℝ) ^ 2
  have hC0 := hC 0
  have hC2 := hC 2
  have hCK0 := hCK 0
  refine ⟨2 * CK 0 * C 0 + 2 * d * C 2, by dsimp [d]; positivity, fun S x => ?_⟩
  let P := homTensorRSFieldApply g 0 s s Q₀ S +
    homTensorRSFieldApply g 0 (s + 1) s Q₁ (covGrad g 0 s S)
  let F : ℕ → ℝ := fun i => riemannianFiberNormSq g 0 (s + i) x
    ((iteratedCovGrad g 0 s i S).toSection x)
  have hF (i : ℕ) : 0 ≤ F i := riemannianFiberNormSq_nonneg g 0 (s + i) x _
  have h24 : (∑ i ∈ Finset.range 2, F i) ≤ ∑ i ∈ Finset.range 4, F i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    intro i _ _
    exact hF i
  have hP₀ : riemannianFiberNormSq g 0 s x (P.toSection x) ≤
      C 0 * ∑ i ∈ Finset.range 4, F i := by
    have hh := hP S 0 x
    simp only [iteratedCovGrad_zero, Nat.add_zero, Nat.reduceAdd] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left h24 (hC 0))
  have hP₂ : riemannianFiberNormSq g 0 (s + 1 + 1) x
      ((covGrad g 0 (s + 1) (covGrad g 0 s P)).toSection x) ≤
      C 2 * ∑ i ∈ Finset.range 4, F i := by
    simpa only [iteratedCovGrad_succ, iteratedCovGrad_zero, Nat.add_zero,
      Nat.reduceAdd] using hP S 2 x
  have hKP : riemannianFiberNormSq g 0 s x
      ((homTensorRSFieldApply g 0 s s K P).toSection x) ≤
      (CK 0 * C 0) * ∑ i ∈ Finset.range 4, F i := by
    have hh := hK P 0 x
    simp only [iteratedCovGrad_zero, Nat.add_zero, Nat.reduceAdd,
      Finset.sum_range_one] at hh
    exact (hh.trans (mul_le_mul_of_nonneg_left hP₀ (hCK 0))).trans_eq (by ring)
  have hLP : riemannianFiberNormSq g 0 s x
      ((rawTensorConnLapSmooth g 0 s P).toSection x) ≤
      (d * C 2) * ∑ i ∈ Finset.range 4, F i := by
    have hh := rawConnLap_fiberNormSq_le_secondCovGrad g s P x
    exact (hh.trans (mul_le_mul_of_nonneg_left hP₂ (sq_nonneg _))).trans_eq (by ring)
  change riemannianFiberNormSq g 0 s x
      ((homTensorRSFieldApply g 0 s s K P).toSection x -
        (rawTensorConnLapSmooth g 0 s P).toSection x) ≤ _
  refine (riemannianFiberNormSq_sub_le g 0 s x _ _).trans ?_
  dsimp only [F] at hKP hLP ⊢
  nlinarith

end IndexTheory.Analysis
