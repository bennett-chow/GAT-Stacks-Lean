import Continuation.SignatureFiniteParametrix.Diagonal
import Continuation.SignatureExteriorEnergy.Integrated
import Continuation.SignatureStarEndomorphism.Laws

/-! Uniform Gaussian coefficient estimates after the first two starred traces vanish. -/
noncomputable section
open Bundle Manifold Filter DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators RealInnerProductSpace Topology

namespace IndexTheory
open CurvatureCoordinates4 Analysis

theorem gaussian_rpow_eq {t : ℝ} (ht : 0 < t) :
    (4 * Real.pi * t) ^ (-(4 : ℝ) / 2) = ((4 * Real.pi * t) ^ 2)⁻¹ := by
  have hpos : 0 ≤ 4 * Real.pi * t := by positivity
  rw [show (-(4 : ℝ) / 2) = -(2 : ℝ) by norm_num, Real.rpow_neg hpos, Real.rpow_two]

private theorem gaussian_inv_mul {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ((4 * Real.pi * t) ^ 2)⁻¹ * (t ^ 2 * x) = (1 / (4 * Real.pi) ^ 2) * x := by
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
  rw [mul_pow, mul_inv, one_div, mul_assoc, inv_mul_cancel_left₀ ht2]

private theorem abs_gaussian_coefficient_tail_le (N : ℕ) (hN : 2 ≤ N) (τ : ℕ → ℝ)
    (h0 : τ 0 = 0) (h1 : τ 1 = 0) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    |((4 * Real.pi * t) ^ 2)⁻¹ * ∑ j ∈ Finset.range (N + 1), t ^ j * τ j -
        (1 / (4 * Real.pi) ^ 2) * τ 2| ≤
      ((1 / (4 * Real.pi) ^ 2) * ∑ j ∈ Finset.Ico 3 (N + 1), |τ j|) * t := by
  have hc : (0 : ℝ) < 1 / (4 * Real.pi) ^ 2 := by positivity
  have h3 : ∑ j ∈ Finset.range 3, t ^ j * τ j = t ^ 2 * τ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1]
    ring
  have hsplit : ∑ j ∈ Finset.range (N + 1), t ^ j * τ j =
      t ^ 2 * τ 2 + ∑ j ∈ Finset.Ico 3 (N + 1), t ^ j * τ j := by
    rw [← Finset.sum_range_add_sum_Ico (fun j => t ^ j * τ j) (by omega : 3 ≤ N + 1), h3]
  have hterm (j : ℕ) (hj : j ∈ Finset.Ico 3 (N + 1)) :
      |((4 * Real.pi * t) ^ 2)⁻¹ * (t ^ j * τ j)| ≤ (1 / (4 * Real.pi) ^ 2) * |τ j| * t := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Ico.mp hj).1
    have hk : t ^ (k + 1) ≤ t := pow_le_of_le_one ht.le ht1 (Nat.succ_ne_zero k)
    have hk0 : 0 ≤ t ^ (k + 1) := pow_nonneg ht.le _
    have he : ((4 * Real.pi * t) ^ 2)⁻¹ * (t ^ (3 + k) * τ (3 + k)) =
        (1 / (4 * Real.pi) ^ 2) * τ (3 + k) * t ^ (k + 1) := by
      rw [show t ^ (3 + k) * τ (3 + k) = t ^ 2 * (τ (3 + k) * t ^ (k + 1)) by ring,
        gaussian_inv_mul ht]
      ring
    rw [he, abs_mul, abs_mul, abs_of_nonneg hk0, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left hk (mul_nonneg hc.le (abs_nonneg _))
  have hmain : ((4 * Real.pi * t) ^ 2)⁻¹ * ∑ j ∈ Finset.range (N + 1), t ^ j * τ j -
      (1 / (4 * Real.pi) ^ 2) * τ 2 =
      ∑ j ∈ Finset.Ico 3 (N + 1), ((4 * Real.pi * t) ^ 2)⁻¹ * (t ^ j * τ j) := by
    rw [hsplit, mul_add, gaussian_inv_mul ht, Finset.mul_sum]
    ring
  rw [hmain]
  calc |∑ j ∈ Finset.Ico 3 (N + 1), ((4 * Real.pi * t) ^ 2)⁻¹ * (t ^ j * τ j)|
      ≤ ∑ j ∈ Finset.Ico 3 (N + 1), |((4 * Real.pi * t) ^ 2)⁻¹ * (t ^ j * τ j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.Ico 3 (N + 1), (1 / (4 * Real.pi) ^ 2) * |τ j| * t :=
        Finset.sum_le_sum hterm
    _ = ((1 / (4 * Real.pi) ^ 2) * ∑ j ∈ Finset.Ico 3 (N + 1), |τ j|) * t := by
        rw [Finset.mul_sum, Finset.sum_mul]

private theorem abs_sub_le_of_gaussian_split {ι : Type*} [Fintype ι] (N : ℕ) (hN : 2 ≤ N)
    (τ : ℕ → ℝ) (h0 : τ 0 = 0) (h1 : τ 1 = 0) (ρ A : ι → ℝ) {t c T D : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hc : c = ((4 * Real.pi * t) ^ 2)⁻¹)
    (hT : T = ∑ i, ρ i + c * ∑ j ∈ Finset.range (N + 1), t ^ j * τ j)
    (hD : (1 / (4 * Real.pi) ^ 2) * τ 2 = D) (hρ : ∀ i, |ρ i| ≤ A i * t) :
    |T - D| ≤
      (∑ i, A i + (1 / (4 * Real.pi) ^ 2) * ∑ j ∈ Finset.Ico 3 (N + 1), |τ j|) * t := by
  subst hc hT hD
  have htail := abs_gaussian_coefficient_tail_le N hN τ h0 h1 ht ht1
  have hsum : |∑ i, ρ i| ≤ (∑ i, A i) * t := by
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hρ i)
  rw [add_sub_assoc, add_mul]
  exact (abs_add_le _ _).trans (add_le_add hsum htail)

theorem abs_functional_remainder_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] ℝ) (k : V) (w : ℕ → V) (s : Finset ℕ) (c t : ℝ) {δ : ℝ}
    (h : |L (k - c • ∑ j ∈ s, t ^ j • w j)| ≤ δ) :
    |L k - c * ∑ j ∈ s, t ^ j * L (w j)| ≤ δ := by
  have e : L (k - c • ∑ j ∈ s, t ^ j • w j) = L k - c * ∑ j ∈ s, t ^ j * L (w j) := by
    simp only [_root_.map_sub, _root_.map_smul, _root_.map_sum, smul_eq_mul]
  rw [← e]
  exact h

theorem abs_sum_sub_le_of_columns {ι : Type*} [Fintype ι] (N : ℕ) (hN : 2 ≤ N)
    (x : ι → ℝ) (y : ℕ → ι → ℝ) (A : ι → ℝ) {t c T D : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hc : c = ((4 * Real.pi * t) ^ 2)⁻¹) (hT : T = ∑ i, x i)
    (hx : ∀ i, |x i - c * ∑ j ∈ Finset.range (N + 1), t ^ j * y j i| ≤ A i * t)
    (h0 : ∑ i, y 0 i = 0) (h1 : ∑ i, y 1 i = 0)
    (hD : (1 / (4 * Real.pi) ^ 2) * ∑ i, y 2 i = D) :
    |T - D| ≤ (∑ i, A i + (1 / (4 * Real.pi) ^ 2) *
      ∑ j ∈ Finset.Ico 3 (N + 1), |∑ i, y j i|) * t := by
  refine abs_sub_le_of_gaussian_split N hN (fun j => ∑ i, y j i) h0 h1
    (fun i => x i - c * ∑ j ∈ Finset.range (N + 1), t ^ j * y j i) A ht ht1 hc ?_ hD hx
  have hswap : ∑ i, ∑ j ∈ Finset.range (N + 1), t ^ j * y j i =
      ∑ j ∈ Finset.range (N + 1), t ^ j * ∑ i, y j i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
  rw [hT, Finset.sum_sub_distrib, ← Finset.mul_sum, hswap, sub_add_cancel]

theorem le_uniform_constant_mul (N : ℕ) (A : ℝ) (y : ℕ → Fin 6 → ℝ) {t X c₀ : ℝ}
    (ht : 0 ≤ t) (hc₀ : 0 ≤ c₀)
    (hX : X ≤ (∑ _i : Fin 6, A + c₀ * ∑ j ∈ Finset.Ico 3 (N + 1), |∑ i, y j i|) * t)
    (hy : ∀ j ≤ N, ∀ i, |y j i| ≤ A) :
    X ≤ (6 * A + c₀ * (N * (6 * A))) * t := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (hy 0 (Nat.zero_le N) 0)
  have h6A : 0 ≤ 6 * A := mul_nonneg (by norm_num) hA
  have hsumA : ∑ _i : Fin 6, A = 6 * A := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hτ (j : ℕ) (hj : j ∈ Finset.Ico 3 (N + 1)) : |∑ i, y j i| ≤ 6 * A := by
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
    calc |∑ i, y j i| ≤ ∑ i, |y j i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 6, A := Finset.sum_le_sum fun i _ => hy j hjN i
      _ = 6 * A := hsumA
  have hcard : ∑ j ∈ Finset.Ico 3 (N + 1), |∑ i, y j i| ≤ N * (6 * A) := by
    calc ∑ j ∈ Finset.Ico 3 (N + 1), |∑ i, y j i|
        ≤ ∑ _j ∈ Finset.Ico 3 (N + 1), 6 * A := Finset.sum_le_sum hτ
      _ = ((Finset.Ico 3 (N + 1)).card : ℝ) * (6 * A) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * (6 * A) := by
        refine mul_le_mul_of_nonneg_right ?_ h6A
        rw [Nat.card_Ico]
        exact Nat.cast_le.mpr (by omega)
  refine hX.trans (mul_le_mul_of_nonneg_right ?_ ht)
  rw [hsumA]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcard hc₀)


end IndexTheory
