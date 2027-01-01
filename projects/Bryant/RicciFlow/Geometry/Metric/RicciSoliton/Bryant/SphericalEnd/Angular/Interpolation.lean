/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.TensorHeat
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.TraceBound
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.CovariantTwoTensor
import DifferentialGeometry.Geometry.Metric.Tensor.Scaling

/-! # Covariant interpolation on a closed link

Zhao–Zhu, *Rigidity of the Bryant Ricci soliton*, §2.2, interpolate the variation
of the normalized level metric using its intrinsic angular derivatives. Here a
maximum of `ε |∇A|² + |A|²` yields a first-derivative estimate uniform over all
metrics on a compact manifold. Iteration gives a positive power at every order.
The metric and its Levi-Civita derivative may both vary with the level parameter.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.TensorMetric
open BryantBlueprint BryantLaw
noncomputable section
namespace BryantBlueprint.SphericalEnd

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (n := ∞)
/-- The pointwise Hilbert–Schmidt norm of the iterated Levi-Civita derivative. -/
def intrinsicTensorJetNorm (g : SmoothRiemannianMetric I M) {k : ℕ} (A : Field k) (j : ℕ)
    (x : M) : ℝ := Real.sqrt (tensorSquare g (iterCov g k A j) x)

omit [CompactSpace M] in
private theorem tensor_laplacian_lower (g : SmoothRiemannianMetric I M) {k : ℕ} (A : Field k)
    {a b : ℝ} (x : M) (hA : intrinsicTensorJetNorm g A 0 x ≤ a)
    (hB : intrinsicTensorJetNorm g A 2 x ≤ b) :
    2 * tensorSquare g (covStep g k A) x -
        2 * (√((Module.finrank ℝ E : ℝ) ^ (k+2)) * b) * a ≤
      weightedLaplacian g 0 (tensorSquare g A) x := by
  have hi := abs_inner0S_le g x k (weightedRoughLaplacian0S g 0 A x) (A x)
  have hrough := traceNormSq_le g x (covStep g (k+1) (covStep g k A) x)
  rw [zero_drift_roughLaplacian] at hi
  have ht := (Real.sqrt_le_sqrt hrough).trans_eq (Real.sqrt_mul (by positivity) _)
  have hbound := hi.trans (mul_le_mul
    (ht.trans (mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg _))) hA
    (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hB)))
  have h := weightedLaplacian_normSq0S g 0 A x
  change weightedLaplacian g 0 (tensorSquare g A) x =
    2 * _ + 2 * tensorSquare g (covStep g k A) x at h
  rw [zero_drift_roughLaplacian] at h
  linarith only [h, (abs_le.mp hbound).1]

/-- A uniform bound for the first three derivatives and a small zeroth-order
norm give a gradient bound with a dimensional constant independent of the metric. -/
theorem covariant_gradient_sq_le (g : SmoothRiemannianMetric I M) {k : ℕ} (A : Field k)
    {ε B₁ B₂ B₃ : ℝ} (hε : 0 < ε)
    (h₀ : ∀ x, intrinsicTensorJetNorm g A 0 x ≤ ε)
    (h₁ : ∀ x, intrinsicTensorJetNorm g A 1 x ≤ B₁)
    (h₂ : ∀ x, intrinsicTensorJetNorm g A 2 x ≤ B₂)
    (h₃ : ∀ x, intrinsicTensorJetNorm g A 3 x ≤ B₃) (x : M) :
    (intrinsicTensorJetNorm g A 1 x)^2 ≤
      (1 + √((Module.finrank ℝ E : ℝ) ^ (k+3)) * B₃ * B₁ +
        √((Module.finrank ℝ E : ℝ) ^ (k+2)) * B₂) * ε := by
  let D := covStep g k A
  let c := √((Module.finrank ℝ E : ℝ) ^ (k+3)) * B₃ * B₁ +
    √((Module.finrank ℝ E : ℝ) ^ (k+2)) * B₂
  let F := ε • tensorSquare g D + tensorSquare g A
  obtain ⟨y, _, hmax⟩ := isCompact_univ.exists_isMaxOn (⟨x, mem_univ _⟩ : (univ : Set M).Nonempty)
    F.contMDiff.continuous.continuousOn
  have hΔ := weightedLaplacian_nonpos_of_localMax g 0 F (hmax.isLocalMax univ_mem)
  dsimp only [F] at hΔ
  rw [weightedLaplacian_add, weightedLaplacian_const_smul] at hΔ
  have hd := tensor_laplacian_lower g D y (h₁ y) (h₃ y)
  have ha := tensor_laplacian_lower g A y (h₀ y) (h₂ y)
  have hN : 0 ≤ tensorSquare g (covStep g (k+1) D) y :=
    normSq0S_nonneg g y (k+2) (covStep g (k+1) D y)
  have hdy : tensorSquare g D y ≤ c * ε := by
    dsimp only [c]
    change 2 * tensorSquare g D y - _ ≤ _ at ha
    nlinarith only [hΔ, mul_le_mul_of_nonneg_left hd hε.le, ha, mul_nonneg hε.le hN]
  have hAx : 0 ≤ tensorSquare g A x := normSq0S_nonneg g _ _ _
  have hAy := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h₀ y) 2
  change (√(tensorSquare g A y))^2 ≤ ε^2 at hAy
  rw [Real.sq_sqrt (show 0 ≤ tensorSquare g A y from normSq0S_nonneg g y k _)] at hAy
  have hxy : ε * tensorSquare g D x + tensorSquare g A x ≤
      ε * tensorSquare g D y + tensorSquare g A y := hmax (mem_univ x)
  change (√(tensorSquare g D x))^2 ≤ _
  rw [Real.sq_sqrt (show 0 ≤ tensorSquare g D x from normSq0S_nonneg g x (k+1) _)]
  apply (mul_le_mul_iff_right₀ hε).mp
  dsimp only [c] at hdy
  nlinarith only [hxy, hAx, hAy, mul_le_mul_of_nonneg_left hdy hε.le]

/-- If the zeroth order is of size `s ^ (-a)` and every derivative is uniformly
bounded in the metric at that same parameter, order `j` is of size
`s^(-a/2^j)`. The constants and starting radii may depend on the order.
In particular the bounds are integrable with respect to `ds/s` when `a > 0`. -/
theorem intrinsicTensorJetNorm_power_decay (g : ℝ → SmoothRiemannianMetric I M) {k : ℕ}
    (A : ℝ → Field k) {a : ℝ} (h₀ : ∃ C > 0, ∀ᶠ s in atTop, ∀ x,
      intrinsicTensorJetNorm (g s) (A s) 0 x ≤ C * s ^ (-a))
    (hb : ∀ j : ℕ, 0 < j → ∃ B ≥ 0, ∀ᶠ s in atTop, ∀ x, intrinsicTensorJetNorm (g s) (A s) j x ≤ B)
    (j : ℕ) :
    ∃ C > 0, ∀ᶠ s in atTop, ∀ x,
      intrinsicTensorJetNorm (g s) (A s) j x ≤ C * s ^ (-a / 2^j) := by
  induction j with
  | zero => simpa using h₀
  | succ j ih =>
    obtain ⟨K, hK, hlow⟩ := ih
    obtain ⟨B₁, hB₁, h₁⟩ := hb (j+1) (by omega)
    obtain ⟨B₂, hB₂, h₂⟩ := hb (j+2) (by omega)
    obtain ⟨B₃, hB₃, h₃⟩ := hb (j+3) (by omega)
    let D := 1 + √((Module.finrank ℝ E : ℝ) ^ ((k+j)+3)) * B₃ * B₁ +
      √((Module.finrank ℝ E : ℝ) ^ ((k+j)+2)) * B₂
    have hD : 0 < D := by dsimp [D]; positivity
    refine ⟨√(D*K), Real.sqrt_pos.mpr (mul_pos hD hK), ?_⟩
    filter_upwards [hlow, h₁, h₂, h₃, eventually_gt_atTop (0 : ℝ)] with s hs h1 h2 h3 hpos
    intro x
    have hscale : 0 < K * s ^ (-a / 2^j) := mul_pos hK (Real.rpow_pos_of_pos hpos _)
    have H := covariant_gradient_sq_le (g s) (iterCov (g s) k (A s) j) hscale hs h1 h2 h3 x
    change intrinsicTensorJetNorm (g s) (A s) (j+1) x ^ 2 ≤ D * (K * s^(-a/2^j)) at H
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (mul_pos hD hK).le, ← Real.rpow_mul_natCast hpos.le]
    have he : (-a / (2:ℝ)^(j+1)) * (2 : ℕ) = -a / 2^j := by
      rw [pow_succ]
      push_cast
      ring
    simpa only [he, mul_assoc] using H

variable [CompleteSpace E]

omit [CompactSpace M] [I.Boundaryless] in
private theorem scaled_two_tensor_jet (g : SmoothRiemannianMetric I M) (A : Field 2)
    (j : ℕ) (s : ℝ) (x : M) :
    intrinsicTensorJetNorm g (s • A) j x = |s| * tensor02CovDerivNormWith j A g g x := by
  classical
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  rw [tensor02CovDerivNormWith_eq_iterCov A g j b (metricInverseInBasis_of_orthonormal g b hb)]
  unfold intrinsicTensorJetNorm
  rw [Geometry.Tensor.iterCov_smul]
  exact sqrt_normSq0S_smul g x (2+j) s _

/-- Application to the velocity tensor of a level metric. If `s A_s` is small
at order zero and intrinsically bounded at higher orders in `g_s`, every
derivative of `A_s` has integrable radial decay. This applies with
`A_s = ∂ₛg_s`; the estimate holds for any such family of covariant two-tensors. -/
theorem two_tensor_derivatives_integrable_rate (g : ℝ → SmoothRiemannianMetric I M)
    (A : ℝ → Field 2) {a : ℝ} (ha : 0 < a)
    (h₀ : ∃ C > 0, ∀ᶠ s in atTop, ∀ x,
      s * tensor02CovDerivNormWith 0 (A s) (g s) (g s) x ≤ C * s ^ (-a))
    (hb : ∀ j : ℕ, 0 < j → ∃ B ≥ 0, ∀ᶠ s in atTop, ∀ x,
      s * tensor02CovDerivNormWith j (A s) (g s) (g s) x ≤ B) (j : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C > 0, ∀ᶠ s in atTop, ∀ x,
      tensor02CovDerivNormWith j (A s) (g s) (g s) x ≤ C * s ^ (-1 - δ) := by
  have h : ∀ j, ∀ᶠ s in atTop, ∀ x, intrinsicTensorJetNorm (g s) (s • A s) j x =
      s * tensor02CovDerivNormWith j (A s) (g s) (g s) x := by
    intro i
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    intro x
    rw [scaled_two_tensor_jet, abs_of_pos hs]
  obtain ⟨C, hC, hZ⟩ := h₀
  have hlow : ∀ᶠ s in atTop, ∀ x, intrinsicTensorJetNorm (g s) (s • A s) 0 x ≤ C*s ^ (-a) := by
    filter_upwards [h 0, hZ] with s he hs
    exact fun x => (he x).trans_le (hs x)
  have hall (i : ℕ) (hi : 0 < i) : ∃ B ≥ 0, ∀ᶠ s in atTop, ∀ x,
      intrinsicTensorJetNorm (g s) (s • A s) i x ≤ B := by
    obtain ⟨B, hB, H⟩ := hb i hi
    refine ⟨B, hB, ?_⟩
    filter_upwards [h i, H] with s he hs
    exact fun x => (he x).trans_le (hs x)
  obtain ⟨K, hK, HK⟩ := intrinsicTensorJetNorm_power_decay g (fun s => s • A s)
    ⟨C, hC, hlow⟩ hall j
  refine ⟨a/2^j, by positivity, K, hK, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), HK, h j] with s hs hK' he
  intro x
  apply (mul_le_mul_iff_right₀ hs).mp
  rw [← he]
  convert hK' x using 1
  rw [sub_eq_add_neg, ← neg_div, Real.rpow_add hs, Real.rpow_neg_one]
  field_simp

end BryantBlueprint.SphericalEnd
