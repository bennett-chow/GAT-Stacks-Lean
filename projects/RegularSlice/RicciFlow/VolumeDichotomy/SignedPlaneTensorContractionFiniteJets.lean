/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedPlaneTensorContractionPolynomial
import RicciFlow.VolumeDichotomy.SignedPlaneTensorContractionNorm
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Scaling

/-! # Finite physical jet calculus for curvature contraction polynomials -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- A common physical bound for the zeroth, first and second covariant jets. -/
def signedTensorJetsBound (g : SmoothRiemannianMetric I M) {s : ℕ}
    (A : Tensor0SField (I := I) (M := M) ∞ s) (C : ℝ) (x : M) : Prop :=
  ∀ j : ℕ, j ≤ 2 → Real.sqrt (normSq0S g x (s + j) (iterCov g s A j x)) ≤ C

theorem signedTensorJetsBound_product (g : SmoothRiemannianMetric I M)
    {s q : ℕ} (A : Tensor0SField (I := I) (M := M) ∞ s)
    (B : Tensor0SField (I := I) (M := M) ∞ q) (x : M)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : signedTensorJetsBound g A a x) (hB : signedTensorJetsBound g B b x) :
    signedTensorJetsBound g (tensor0SFieldProduct ∞ A B) (4 * a * b) x := by
  classical
  obtain ⟨basis,hON⟩ := exists_orthonormal_basis (I := I) g x
  have hinv : MetricInverseInBasis g x basis identityInvMetric := by
    have h := metricInverseInBasis_of_orthonormal g basis hON
    intro i j
    simpa [identityInvMetric,diagonalInvMetric] using h i j
  intro k hk
  have hp := iterCov_product_sqrtNormSq_le g x basis hinv k A B
  have hc : (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
      Real.sqrt (normSq0S g x (s + j) (iterCov g s A j x)) *
      Real.sqrt (normSq0S g x (q + (k - j)) (iterCov g q B (k - j) x))) ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * a * b := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (hA j (by omega)) (Nat.cast_nonneg _))
      (hB (k - j) (by omega)) (Real.sqrt_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ha)
  have hs : (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * a * b) ≤ 4 * a * b := by
    interval_cases k <;> norm_num [Finset.sum_range_succ] <;> nlinarith [mul_nonneg ha hb]
  exact hp.trans (hc.trans hs)

theorem signedTensorJetsBound_permutation (g : SmoothRiemannianMetric I M)
    {s t : ℕ} (A : Tensor0SField (I := I) (M := M) ∞ s) (e : Fin s ≃ Fin t)
    (x : M) {C : ℝ} (hA : signedTensorJetsBound g A C x) :
    signedTensorJetsBound g (Tensor0SField.domDomCongr ∞ e A) C x := by
  classical
  obtain ⟨basis,hON⟩ := exists_orthonormal_basis (I := I) g x
  have hinv : MetricInverseInBasis g x basis identityInvMetric := by
    have h := metricInverseInBasis_of_orthonormal g basis hON
    intro i j
    simpa [identityInvMetric,diagonalInvMetric] using h i j
  intro j hj
  rw [normSq0S_iterCov_domDomCongr g e A j x basis hinv]
  exact hA j hj

theorem signedTensorJetsBound_add (g : SmoothRiemannianMetric I M) {s : ℕ}
    (A B : Tensor0SField (I := I) (M := M) ∞ s) (x : M) {a b : ℝ}
    (hA : signedTensorJetsBound g A a x) (hB : signedTensorJetsBound g B b x) :
    signedTensorJetsBound g (A + B) (a + b) x := by
  intro j hj
  rw [iterCov_add,ContMDiffSection.coe_add,Pi.add_apply]
  exact (sqrt_normSq0S_add_le g x (s + j) _ _).trans (add_le_add (hA j hj) (hB j hj))

theorem signedTensorJetsBound_sub (g : SmoothRiemannianMetric I M) {s : ℕ}
    (A B : Tensor0SField (I := I) (M := M) ∞ s) (x : M) {a b : ℝ}
    (hA : signedTensorJetsBound g A a x) (hB : signedTensorJetsBound g B b x) :
    signedTensorJetsBound g (A - B) (a + b) x := by
  intro j hj
  rw [iterCov_sub,ContMDiffSection.coe_sub,Pi.sub_apply]
  exact (sqrt_normSq0S_sub_le g x (s + j) _ _).trans (add_le_add (hA j hj) (hB j hj))

private theorem iterCov_const_smul (g : SmoothRiemannianMetric I M) {s : ℕ}
    (A : Tensor0SField (I := I) (M := M) ∞ s) (c : ℝ) (j : ℕ) :
    iterCov g s (c • A) j = c • iterCov g s A j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterCov_succ,ih,covStep_smul,← iterCov_succ]

theorem signedTensorJetsBound_smul (g : SmoothRiemannianMetric I M) {s : ℕ}
    (A : Tensor0SField (I := I) (M := M) ∞ s) (c : ℝ) (x : M)
    {a : ℝ} (hA : signedTensorJetsBound g A a x) :
    signedTensorJetsBound g (c • A) (|c| * a) x := by
  intro j hj
  rw [iterCov_const_smul,ContMDiffSection.coe_smul,Pi.smul_apply,sqrt_normSq0S_smul]
  exact mul_le_mul_of_nonneg_left (hA j hj) (abs_nonneg c)

theorem signedTensorJetsBound_trace (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 4) {s : ℕ}
    (A : Tensor0SField (I := I) (M := M) ∞ (s + 2)) (x : M)
    {a : ℝ} (hA : signedTensorJetsBound g A a x) :
    signedTensorJetsBound g (metricTraceFirstTwoField g A) ((4:ℝ)^(s + 4) * a) x := by
  intro j hj
  have ht := iterCov_metricTrace_normSq_le g A j x
  rw [hdim] at ht
  have hs := Real.sqrt_le_sqrt ht
  rw [Real.sqrt_mul (by positivity)] at hs
  have hc : Real.sqrt ((4:ℝ)^(s + j + 2)) ≤ (4:ℝ)^(s + 4) := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact hs.trans (mul_le_mul hc (hA j hj) (Real.sqrt_nonneg _) (by positivity))

/-- A convenient coarse insertion constant in dimension four. -/
def signedInsertionJetConstant (s : ℕ) (a b : ℝ) : ℝ :=
  (4:ℝ)^(s + 4) * (4 * a * b)

theorem signedTensorJetsBound_insertion (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 4) {s : ℕ}
    (A : Tensor0SField (I := I) (M := M) ∞ (s + 1))
    (β : Tensor0SField (I := I) (M := M) ∞ 1) (x : M)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : signedTensorJetsBound g A a x) (hB : signedTensorJetsBound g β b x) :
    signedTensorJetsBound g (signedCovectorInsertion g A β)
      (signedInsertionJetConstant s a b) x := by
  exact signedTensorJetsBound_trace g hdim _ x
    (signedTensorJetsBound_permutation g _ (finRotate (s + 2)) x
      (signedTensorJetsBound_product g A β x ha hb hA hB))

theorem signedTensorJetsBound_metric (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 4) (x : M) :
    signedTensorJetsBound g (metricTensorField g) 2 x := by
  classical
  intro j hj
  rcases j with _ | j
  · change Real.sqrt (normSq0S g x 2 (metricTensorField g x)) ≤ 2
    rw [metricTrace_metricField_eq0S]
    obtain ⟨basis,hON⟩ := exists_orthonormal_basis (I := I) g x
    have hinv : MetricInverseInBasis g x basis identityInvMetric := by
      have h := metricInverseInBasis_of_orthonormal g basis hON
      intro i k
      simpa [identityInvMetric,diagonalInvMetric] using h i k
    have hn := normSq0S_metricTensor0S_eq_card g basis identityInvMetric hinv
    have hc : Fintype.card (Fin (Module.finrank ℝ (TangentSpace I x))) = 4 := by
      rw [Fintype.card_fin]
      change Module.finrank ℝ E = 4
      exact hdim
    rw [hn,hc]
    norm_num
  · rw [iterCov_metric_zero,ContMDiffSection.coe_zero,Pi.zero_apply]
    rw [(normSq0S_eq_zero_iff g x _ 0).mpr rfl]
    norm_num

end RicciFlow.VolumeDichotomy
