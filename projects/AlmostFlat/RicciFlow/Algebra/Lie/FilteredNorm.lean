/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Algebra.Lie.LowerCentralSeries
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Norms obtained by rescaling a filtered Lie algebra basis

A finite real basis defines a positive definite inner product by declaring its
vectors orthonormal. Rescaling the vectors of filtration degree `i` by `δ⁻ⁱ`
therefore gives those original vectors length `δⁱ`.

If every nonzero bracket coefficient increases degree by at least one, all
rescaled bracket coefficients are bounded by `δ` times their original magnitude.
The resulting estimate controls the bracket on arbitrary vectors in the actual
induced Euclidean norm. Lower central series adapted bases supply the required
support condition. No grading of the Lie algebra is assumed.
-/

noncomputable section

open Module

namespace Module.Basis

variable {ι L : Type*}

section Module
variable [AddCommGroup L] [Module ℝ L]

/-- Rescale a basis vector of degree `d i` by the reciprocal of `δ ^ d i`. -/
def filteredRescale (b : Basis ι ℝ L) (d : ι → ℕ) (δ : ℝ) (hδ : δ ≠ 0) : Basis ι ℝ L :=
  b.unitsSMul (fun i => (Units.mk0 (δ ^ d i) (pow_ne_zero _ hδ))⁻¹)

@[simp] theorem filteredRescale_apply (b : Basis ι ℝ L) (d : ι → ℕ) (δ : ℝ)
    (hδ : δ ≠ 0) (i : ι) : b.filteredRescale d δ hδ i = (δ ^ d i)⁻¹ • b i := by
  simp [filteredRescale, Basis.unitsSMul_apply, Units.smul_def]

@[simp] theorem filteredRescale_repr (b : Basis ι ℝ L) (d : ι → ℕ) (δ : ℝ)
    (hδ : δ ≠ 0) (v : L) (k : ι) :
    (b.filteredRescale d δ hδ).repr v k = δ ^ d k * b.repr v k := by
  simp [filteredRescale, Basis.repr_unitsSMul, Units.smul_def]

section Euclidean
variable [Fintype ι]

/-- The linear equivalence identifying a finite real basis with Euclidean coordinates. -/
def euclideanCoordinates (b : Basis ι ℝ L) : L ≃ₗ[ℝ] EuclideanSpace ℝ ι :=
  b.equivFun.trans (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm

@[simp] theorem euclideanCoordinates_apply (b : Basis ι ℝ L) (v : L) (i : ι) :
    b.euclideanCoordinates v i = b.repr v i := rfl

/-- The Euclidean norm for which the supplied finite basis is orthonormal. -/
def euclideanNorm (b : Basis ι ℝ L) (v : L) : ℝ := ‖b.euclideanCoordinates v‖

/-- The positive definite inner product pulled back from Euclidean coordinates. -/
@[instance_reducible]
def euclideanInnerProductCore (b : Basis ι ℝ L) : InnerProductSpace.Core ℝ L where
  inner x y := inner ℝ (b.euclideanCoordinates x) (b.euclideanCoordinates y)
  conj_inner_symm x y := inner_conj_symm _ _
  re_inner_nonneg x := inner_self_nonneg
  add_left x y z := by simp only [map_add, inner_add_left]
  smul_left x y r := by simp only [map_smul, inner_smul_left]
  definite x hx := b.euclideanCoordinates.injective (by
    simpa only [map_zero] using (inner_self_eq_zero.mp hx))

/-- The coordinate norm is exactly the norm induced by the constructed inner product. -/
theorem euclideanNorm_eq_sqrt_inner (b : Basis ι ℝ L) (v : L) :
    b.euclideanNorm v = Real.sqrt (b.euclideanInnerProductCore.inner v v) := by
  exact norm_eq_sqrt_re_inner (𝕜 := ℝ) (b.euclideanCoordinates v)

/-- Each coordinate is bounded by the Euclidean coordinate norm. -/
theorem abs_repr_le_euclideanNorm (b : Basis ι ℝ L) (v : L) (i : ι) :
    |b.repr v i| ≤ b.euclideanNorm v := by
  exact PiLp.norm_apply_le (b.euclideanCoordinates v) i

@[simp] theorem euclideanNorm_basis (b : Basis ι ℝ L) (i : ι) :
    b.euclideanNorm (b i) = 1 := by
  classical
  have he : b.euclideanCoordinates (b i) = PiLp.single 2 i (1 : ℝ) := by
    ext j
    simp [PiLp.single_apply, Finsupp.single_apply, eq_comm]
  simp [euclideanNorm, he]

/-- The sum of absolute coordinates bounds the Euclidean coordinate norm. -/
theorem euclideanNorm_le_sum_abs_repr (b : Basis ι ℝ L) (v : L) :
    b.euclideanNorm v ≤ ∑ i, |b.repr v i| := by
  calc
    b.euclideanNorm v = ‖∑ i, b.repr v i • b.euclideanCoordinates (b i)‖ := by
      simpa only [euclideanNorm, map_sum, map_smul] using
        (congrArg (fun z => ‖b.euclideanCoordinates z‖) (b.sum_repr v)).symm
    _ ≤ ∑ i, ‖b.repr v i • b.euclideanCoordinates (b i)‖ := norm_sum_le _ _
    _ = ∑ i, |b.repr v i| := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [norm_smul]
      change |b.repr v i| * b.euclideanNorm (b i) = _
      rw [euclideanNorm_basis, mul_one]

/-- The rescaled metric has the claimed positive diagonal weights in the original basis. -/
theorem filteredRescale_inner (b : Basis ι ℝ L) (d : ι → ℕ)
    (δ : ℝ) (hδ : δ ≠ 0) (x y : L) :
    (b.filteredRescale d δ hδ).euclideanInnerProductCore.inner x y =
      ∑ i, (δ ^ d i) ^ 2 * b.repr x i * b.repr y i := by
  change (∑ i, (b.filteredRescale d δ hδ).repr y i *
    (b.filteredRescale d δ hδ).repr x i) = _
  simp only [filteredRescale_repr]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Squared coordinate norm equals the constructed inner product on the diagonal. -/
theorem euclideanNorm_sq (b : Basis ι ℝ L) (v : L) :
    b.euclideanNorm v ^ 2 = b.euclideanInnerProductCore.inner v v := by
  exact norm_sq_eq_re_inner (𝕜 := ℝ) (b.euclideanCoordinates v)

/-- Weights at most one make the rescaled norm no larger than the original norm. -/
theorem euclideanNorm_filteredRescale_le (b : Basis ι ℝ L) (d : ι → ℕ)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (v : L) :
    (b.filteredRescale d δ hδ.ne').euclideanNorm v ≤ b.euclideanNorm v := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2, euclideanCoordinates_apply]
  apply Finset.sum_le_sum
  intro i hi
  rw [filteredRescale_repr, norm_mul]
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr
  have hp : ‖δ ^ d i‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (pow_pos hδ _)]
    exact pow_le_one₀ hδ.le hδ1
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (norm_nonneg (b.repr v i))

/-- The rescaled positive quadratic form is dominated by the original form. -/
theorem filteredRescale_inner_self_le (b : Basis ι ℝ L) (d : ι → ℕ)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (v : L) :
    (b.filteredRescale d δ hδ.ne').euclideanInnerProductCore.inner v v ≤
      b.euclideanInnerProductCore.inner v v := by
  rw [← euclideanNorm_sq, ← euclideanNorm_sq]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (euclideanNorm_filteredRescale_le b d δ hδ hδ1 v)

/-- The original degree-`d i` basis vector has rescaled length `δ ^ d i`. -/
theorem euclideanNorm_filteredRescale_basis (b : Basis ι ℝ L) (d : ι → ℕ)
    (δ : ℝ) (hδ : 0 < δ) (i : ι) :
    (b.filteredRescale d δ hδ.ne').euclideanNorm (b i) = δ ^ d i := by
  have he : δ ^ d i • b.filteredRescale d δ hδ.ne' i = b i := by
    rw [filteredRescale_apply, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero _ hδ.ne'), one_smul]
  calc
    (b.filteredRescale d δ hδ.ne').euclideanNorm (b i) =
        (b.filteredRescale d δ hδ.ne').euclideanNorm
          (δ ^ d i • b.filteredRescale d δ hδ.ne' i) := congrArg _ he.symm
    _ = ‖δ ^ d i‖ * (b.filteredRescale d δ hδ.ne').euclideanNorm
        (b.filteredRescale d δ hδ.ne' i) := by simp only [euclideanNorm, map_smul, norm_smul]
    _ = δ ^ d i := by
      rw [euclideanNorm_basis, mul_one, Real.norm_eq_abs, abs_of_pos (pow_pos hδ _)]

end Euclidean
end Module

section Lie
variable [LieRing L] [LieAlgebra ℝ L]

/-- The exact moving-basis formula for the actual Lie bracket coefficients. -/
theorem filteredRescale_bracket_coeff (b : Basis ι ℝ L) (d : ι → ℕ) (δ : ℝ)
    (hδ : δ ≠ 0) (i j k : ι) :
    (b.filteredRescale d δ hδ).repr
      ⁅b.filteredRescale d δ hδ i, b.filteredRescale d δ hδ j⁆ k =
      (δ ^ d k / (δ ^ d i * δ ^ d j)) * b.repr ⁅b i, b j⁆ k := by
  simp [smul_lie, lie_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

private lemma pow_div_mul_le (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (i j k : ℕ) (hk : i + j + 1 ≤ k) :
    δ ^ k / (δ ^ i * δ ^ j) ≤ δ := by
  have he : δ ^ k = δ ^ (k - (i + j)) * δ ^ (i + j) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [← pow_add, he, mul_div_cancel_right₀ _ (pow_ne_zero _ hδ.ne')]
  exact pow_le_of_le_one hδ.le hδ1 (by omega)

/-- Strictly increasing bracket degrees make each moving coefficient decay at least linearly. -/
theorem abs_filteredRescale_bracket_coeff_le (b : Basis ι ℝ L) (d : ι → ℕ)
    (hsupport : ∀ i j k, d k < d i + d j + 1 → b.repr ⁅b i, b j⁆ k = 0)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (i j k : ι) :
    |(b.filteredRescale d δ hδ.ne').repr
      ⁅b.filteredRescale d δ hδ.ne' i, b.filteredRescale d δ hδ.ne' j⁆ k| ≤
      δ * |b.repr ⁅b i, b j⁆ k| := by
  rw [filteredRescale_bracket_coeff, abs_mul]
  by_cases hk : d i + d j + 1 ≤ d k
  · rw [abs_of_nonneg (by positivity : 0 ≤ δ ^ d k / (δ ^ d i * δ ^ d j))]
    exact mul_le_mul_of_nonneg_right (pow_div_mul_le δ hδ hδ1 _ _ _ hk) (abs_nonneg _)
  · simp [hsupport i j k (by omega)]

/-- A basis adapted to the lower central filtration has strictly increasing bracket degrees. -/
theorem lie_repr_eq_zero_of_lowerCentralSeries (b : Basis ι ℝ L) (d : ι → ℕ)
    (hmem : ∀ i, b i ∈ LieModule.lowerCentralSeries ℝ L L (d i))
    (hvanish : ∀ k v, v ∈ LieModule.lowerCentralSeries ℝ L L (d k + 1) → b.repr v k = 0)
    (i j k : ι) (hk : d k < d i + d j + 1) : b.repr ⁅b i, b j⁆ k = 0 := by
  apply hvanish k
  exact LieModule.antitone_lowerCentralSeries ℝ L L (by omega)
    (LieModule.lie_mem_lowerCentralSeries (hmem i) (hmem j))

variable [Fintype ι]

private theorem euclideanNorm_lie_le_sum (b : Basis ι ℝ L) (x y : L) :
    b.euclideanNorm ⁅x, y⁆ ≤
      ∑ i, ∑ j, |b.repr x i| * |b.repr y j| * b.euclideanNorm ⁅b i, b j⁆ := by
  have he : b.euclideanCoordinates ⁅x, y⁆ =
      ∑ i, ∑ j, (b.repr x i * b.repr y j) • b.euclideanCoordinates ⁅b i, b j⁆ := by
    conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [sum_lie_sum, smul_lie, lie_smul, map_sum, map_smul, smul_smul, mul_comm]
  rw [euclideanNorm, he]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  simp only [norm_smul, norm_mul, Real.norm_eq_abs, euclideanNorm, le_refl]

/-- A finite, nonnegative coefficient bound for the Lie bracket in a supplied basis. -/
def bracketCoeffSum (b : Basis ι ℝ L) : ℝ := ∑ i, ∑ j, ∑ k, |b.repr ⁅b i, b j⁆ k|

theorem bracketCoeffSum_nonneg (b : Basis ι ℝ L) : 0 ≤ b.bracketCoeffSum := by
  unfold bracketCoeffSum
  positivity

/-- A genuine bilinear bracket bound in the basis-induced inner product norm. -/
theorem euclideanNorm_lie_le (b : Basis ι ℝ L) (x y : L) :
    b.euclideanNorm ⁅x, y⁆ ≤ b.bracketCoeffSum * b.euclideanNorm x * b.euclideanNorm y := by
  refine (euclideanNorm_lie_le_sum b x y).trans ?_
  calc
    (∑ i, ∑ j, |b.repr x i| * |b.repr y j| * b.euclideanNorm ⁅b i, b j⁆)
        ≤ ∑ i, ∑ j, b.euclideanNorm x * b.euclideanNorm y *
            (∑ k, |b.repr ⁅b i, b j⁆ k|) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul
      · exact mul_le_mul (abs_repr_le_euclideanNorm b x i) (abs_repr_le_euclideanNorm b y j)
          (abs_nonneg _) (norm_nonneg _)
      · exact euclideanNorm_le_sum_abs_repr b ⁅b i, b j⁆
      · exact norm_nonneg _
      · exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
    _ = b.bracketCoeffSum * b.euclideanNorm x * b.euclideanNorm y := by
      simp only [← Finset.mul_sum, bracketCoeffSum]
      ring

/-- The sum of all bracket coefficient magnitudes decays linearly under filtered rescaling. -/
theorem bracketCoeffSum_filteredRescale_le (b : Basis ι ℝ L) (d : ι → ℕ)
    (hsupport : ∀ i j k, d k < d i + d j + 1 → b.repr ⁅b i, b j⁆ k = 0)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (b.filteredRescale d δ hδ.ne').bracketCoeffSum ≤ δ * b.bracketCoeffSum := by
  unfold bracketCoeffSum
  simp only [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
    Finset.sum_le_sum fun k hk => abs_filteredRescale_bracket_coeff_le b d hsupport δ hδ hδ1 i j k

/-- Filtered rescaling makes the bilinear norm of the actual bracket at most `δ` times a
fixed constant depending only on the original basis and bracket. -/
theorem euclideanNorm_filteredRescale_lie_le (b : Basis ι ℝ L) (d : ι → ℕ)
    (hsupport : ∀ i j k, d k < d i + d j + 1 → b.repr ⁅b i, b j⁆ k = 0)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (x y : L) :
    (b.filteredRescale d δ hδ.ne').euclideanNorm ⁅x, y⁆ ≤
      (δ * b.bracketCoeffSum) * (b.filteredRescale d δ hδ.ne').euclideanNorm x *
        (b.filteredRescale d δ hδ.ne').euclideanNorm y := by
  refine (euclideanNorm_lie_le _ x y).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (bracketCoeffSum_filteredRescale_le b d hsupport δ hδ hδ1)
      (norm_nonneg _)) (norm_nonneg _)

/-- The bracket decay estimate for a lower central series adapted basis, with its support
condition proved from the lower central series bracket inclusion. -/
theorem euclideanNorm_filteredRescale_lie_le_of_lowerCentralSeries
    (b : Basis ι ℝ L) (d : ι → ℕ)
    (hmem : ∀ i, b i ∈ LieModule.lowerCentralSeries ℝ L L (d i))
    (hvanish : ∀ k v, v ∈ LieModule.lowerCentralSeries ℝ L L (d k + 1) → b.repr v k = 0)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (x y : L) :
    (b.filteredRescale d δ hδ.ne').euclideanNorm ⁅x, y⁆ ≤
      (δ * b.bracketCoeffSum) * (b.filteredRescale d δ hδ.ne').euclideanNorm x *
        (b.filteredRescale d δ hδ.ne').euclideanNorm y :=
  euclideanNorm_filteredRescale_lie_le b d
    (lie_repr_eq_zero_of_lowerCentralSeries b d hmem hvanish) δ hδ hδ1 x y

end Lie
end Module.Basis
