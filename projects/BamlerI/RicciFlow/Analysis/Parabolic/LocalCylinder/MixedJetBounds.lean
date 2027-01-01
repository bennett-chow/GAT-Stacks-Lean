/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.SpatialTimeJetBounds
import RicciFlow.Analysis.Parabolic.LocalCylinder.MixedEvolutionBound

/-! # Uniform actual mixed jets of every finite order -/
set_option autoImplicit false
noncomputable section
open Set Metric
open scoped ContDiff
namespace RicciFlow.Analysis.Parabolic.LocalCylinder

/-- An explicit rectangle-of-jets constant, defined before any solution or
coefficient family, by induction on time order. -/
def mixedJetInteriorCoefficient (n : ℕ) (ell K : ℝ) : ℕ → ℕ → ℝ → ℝ → ℝ
  | 0, m, R, r => jetInteriorNormSumCoefficient n ell K m R r
  | k + 1, m, R, r => mixedJetInteriorCoefficient n ell K k m R r +
      (∑ j ∈ Finset.range (m + 1), ((n : ℝ) ^ 2 + n + 1) * 2 ^ (k + j) * K) *
        mixedJetInteriorCoefficient n ell K k (m + 2) R r

/-- The rectangle constant is nonnegative for a nonnegative coefficient bound. -/
theorem mixedJetInteriorCoefficient_nonneg (n k m : ℕ) {ell K R r : ℝ} (hK : 0 ≤ K) :
    0 ≤ mixedJetInteriorCoefficient n ell K k m R r := by
  induction k generalizing m with
  | zero =>
    unfold mixedJetInteriorCoefficient jetInteriorNormSumCoefficient
    exact Finset.sum_nonneg (fun j _ => Real.sqrt_nonneg _)
  | succ k ih =>
    exact add_nonneg (ih m) (mul_nonneg (Finset.sum_nonneg (fun j _ => by positivity))
      (ih (m + 2)))

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [ProperSpace E] [Fintype ι]

/-- The original scalar PDE and its outer scalar bound control the whole
finite rectangle of actual mixed derivatives on each smaller closed cylinder.
Every lower-time solution bound is discharged by induction, and the top time
uses the same original closed-slab derivatives throughout. -/
theorem coordinate_mixed_jet_sum_bound
    {b R r ell K M : ℝ} (hr : 0 < r) (hrR : r < R) (hR : R ≤ 1)
    (hell : 0 < ell) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (x₀ : E) {U : Set E} (hU : IsOpen U) (hball : closedBall x₀ R ⊆ U)
    (e : OrthonormalBasis ι ℝ E) (A : ℝ → E → Matrix ι ι ℝ)
    (drift : ℝ → E → E) (c u : ℝ → E → ℝ) (k m : ℕ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc (b - R ^ 2) b ×ˢ U))
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p : ℝ × E => A p.1 p.2 i j)
      (Icc (b - R ^ 2) b ×ˢ ball x₀ R))
    (hB : ContDiffOn ℝ ∞ (Function.uncurry drift) (Icc (b - R ^ 2) b ×ˢ ball x₀ R))
    (hc : ContDiffOn ℝ ∞ (Function.uncurry c) (Icc (b - R ^ 2) b ×ˢ ball x₀ R))
    (hAsymm : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ ball x₀ R, (A t x).IsHermitian)
    (helliptic : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ ball x₀ R, ∀ z : ι → ℝ,
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, A t x i j * z i * z j)
    (hAK : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ ball x₀ R,
      ∀ i ≤ k, ∀ j ≤ m + 2 * k, ∀ l q, ‖iteratedFDeriv ℝ j
        (fun y => iteratedDerivWithin i (fun s => A s y l q) (Icc (b - R ^ 2) b) t) x‖ ≤ K)
    (hBK : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ ball x₀ R,
      ∀ i ≤ k, ∀ j ≤ m + 2 * k, ‖iteratedFDeriv ℝ j
        (fun y => iteratedDerivWithin i (fun s => drift s y) (Icc (b - R ^ 2) b) t) x‖ ≤ K)
    (hcK : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ ball x₀ R,
      ∀ i ≤ k, ∀ j ≤ m + 2 * k, ‖iteratedFDeriv ℝ j
        (fun y => iteratedDerivWithin i (fun s => c s y) (Icc (b - R ^ 2) b) t) x‖ ≤ K)
    (hPDE : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ ball x₀ R,
      cylinderOperator (b - R ^ 2) b e A drift u t x = c t x * u t x)
    (hbound : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ closedBall x₀ R, |u t x| ≤ M) :
    ∀ t ∈ Icc (b - r ^ 2) b, ∀ x ∈ closedBall x₀ r,
      (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (m + 1),
        ‖iteratedFDeriv ℝ j (fun y => iteratedDerivWithin i
          (fun s => u s y) (Icc (b - R ^ 2) b) t) x‖) ≤
        mixedJetInteriorCoefficient (Fintype.card ι) ell K k m R r * M := by
  have hR0 : 0 < R := hr.trans hrR
  have hab : b - R ^ 2 < b := by nlinarith [sq_pos_of_pos hR0]
  have hballU : ball x₀ R ⊆ U := ball_subset_closedBall.trans hball
  have huR := hu.mono (prod_mono Subset.rfl hballU)
  have hAs (t : ℝ) (ht : t ∈ Icc (b - R ^ 2) b) (i j : ι) :
      ContDiffOn ℝ ∞ (fun y => A t y i j) (ball x₀ R) :=
    (hA i j).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy => ⟨ht, hy⟩)
  have hBs (t : ℝ) (ht : t ∈ Icc (b - R ^ 2) b) :
      ContDiffOn ℝ ∞ (drift t) (ball x₀ R) :=
    hB.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy => ⟨ht, hy⟩)
  have hcs (t : ℝ) (ht : t ∈ Icc (b - R ^ 2) b) :
      ContDiffOn ℝ ∞ (c t) (ball x₀ R) :=
    hc.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy => ⟨ht, hy⟩)
  induction k generalizing m with
  | zero =>
    intro t ht x hx
    simp only [Nat.zero_add, Finset.sum_range_one, iteratedDerivWithin_zero]
    have hh (j : ℕ) (hj : j ∈ Finset.range (m + 1)) :
        ‖iteratedFDeriv ℝ j (u t) x‖ ≤ Real.sqrt ((Fintype.card ι : ℝ) ^ j *
          jetInteriorSumCoefficient (Fintype.card ι) ell K j R r) * M := by
      apply coordinate_spatial_jet_bound hr hrR hR hell hK hM x₀ hU hball e A drift c u j
        hu hAs hBs hcs hAsymm helliptic _ _ _ hPDE hbound t ht x hx
      · intro s hs y hy l hl i q
        simpa only [iteratedDerivWithin_zero] using
          hAK s hs y hy 0 (by omega) l (by simp only [Finset.mem_range] at hj; omega) i q
      · intro s hs y hy l hl
        simpa only [iteratedDerivWithin_zero] using
          hBK s hs y hy 0 (by omega) l (by simp only [Finset.mem_range] at hj; omega)
      · intro s hs y hy l hl
        simpa only [iteratedDerivWithin_zero] using
          hcK s hs y hy 0 (by omega) l (by simp only [Finset.mem_range] at hj; omega)
    exact (Finset.sum_le_sum hh).trans_eq (by
      simp only [mixedJetInteriorCoefficient, jetInteriorNormSumCoefficient, Finset.sum_mul])
  | succ k ih =>
    have hp (p : ℕ) (hp : p ≤ m + 2) := ih (m := p)
      (fun s hs y hy i hi j hj => hAK s hs y hy i (by omega) j (by omega))
      (fun s hs y hy i hi j hj => hBK s hs y hy i (by omega) j (by omega))
      (fun s hs y hy i hi j hj => hcK s hs y hy i (by omega) j (by omega))
    intro t ht x hx
    have htR : t ∈ Icc (b - R ^ 2) b := ⟨by nlinarith [ht.1], ht.2⟩
    have hxR : x ∈ ball x₀ R := closedBall_subset_ball hrR hx
    let S := mixedJetInteriorCoefficient (Fintype.card ι) ell K k (m + 2) R r * M
    have hprev := hp (m + 2) le_rfl t ht x hx
    have huS (i : ℕ) (hi : i ≤ k) (j : ℕ) (hj : j ≤ m + 2) :
        ‖iteratedFDeriv ℝ j (fun y => iteratedDerivWithin i
          (fun s => u s y) (Icc (b - R ^ 2) b) t) x‖ ≤ S := by
      have h₁ := Finset.single_le_sum (s := Finset.range (m + 2 + 1))
        (f := fun l => ‖iteratedFDeriv ℝ l (fun y => iteratedDerivWithin i
          (fun s => u s y) (Icc (b - R ^ 2) b) t) x‖)
        (fun l _ => norm_nonneg _) (Finset.mem_range.mpr (by omega : j < m + 2 + 1))
      have h₂ := Finset.single_le_sum (s := Finset.range (k + 1))
        (f := fun q => ∑ l ∈ Finset.range (m + 2 + 1),
          ‖iteratedFDeriv ℝ l (fun y => iteratedDerivWithin q
            (fun s => u s y) (Icc (b - R ^ 2) b) t) x‖)
        (fun q _ => Finset.sum_nonneg (fun l _ => norm_nonneg _))
        (Finset.mem_range.mpr (by omega : i < k + 1))
      exact (h₁.trans h₂).trans hprev
    have hnext (j : ℕ) (hj : j ∈ Finset.range (m + 1)) :
        ‖iteratedFDeriv ℝ j (fun y => iteratedDerivWithin (k + 1)
          (fun s => u s y) (Icc (b - R ^ 2) b) t) x‖ ≤
        ((Fintype.card ι : ℝ) ^ 2 + Fintype.card ι + 1) * 2 ^ (k + j) * K * S := by
      apply norm_mixed_jet_time_successor_le hab isOpen_ball e A drift c u hA hB hc huR
        hPDE htR hxR k j hK
      · intro i hi l hl
        exact hAK t htR x hxR i (by omega) l (by simp only [Finset.mem_range] at hj; omega)
      · intro i hi l hl
        exact hBK t htR x hxR i (by omega) l (by simp only [Finset.mem_range] at hj; omega)
      · intro i hi l hl
        exact hcK t htR x hxR i (by omega) l (by simp only [Finset.mem_range] at hj; omega)
      · intro i hi l hl
        exact huS i hi l (by simp only [Finset.mem_range] at hj; omega)
    rw [Finset.sum_range_succ]
    have hh := add_le_add (hp m (by omega) t ht x hx) (Finset.sum_le_sum hnext)
    exact hh.trans_eq (by
      simp only [mixedJetInteriorCoefficient, S, ← Finset.sum_mul]
      ring)

/-- Every actual mixed solution jet has an explicit uniform interior bound
from the original PDE, coefficient jets and outer scalar bound. -/
theorem coordinate_mixed_jet_bound
    {b R r ell K M : ℝ} (hr : 0 < r) (hrR : r < R) (hR : R ≤ 1)
    (hell : 0 < ell) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (x₀ : E) {U : Set E} (hU : IsOpen U) (hball : closedBall x₀ R ⊆ U)
    (e : OrthonormalBasis ι ℝ E) (A : ℝ → E → Matrix ι ι ℝ)
    (drift : ℝ → E → E) (c u : ℝ → E → ℝ) (k m : ℕ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc (b - R ^ 2) b ×ˢ U))
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p : ℝ × E => A p.1 p.2 i j)
      (Icc (b - R ^ 2) b ×ˢ ball x₀ R))
    (hB : ContDiffOn ℝ ∞ (Function.uncurry drift) (Icc (b - R ^ 2) b ×ˢ ball x₀ R))
    (hc : ContDiffOn ℝ ∞ (Function.uncurry c) (Icc (b - R ^ 2) b ×ˢ ball x₀ R))
    (hAsymm : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ ball x₀ R, (A t x).IsHermitian)
    (helliptic : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ ball x₀ R, ∀ z : ι → ℝ,
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, A t x i j * z i * z j)
    (hAK : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ ball x₀ R,
      ∀ i ≤ k, ∀ j ≤ m + 2 * k, ∀ l q, ‖iteratedFDeriv ℝ j
        (fun y => iteratedDerivWithin i (fun s => A s y l q) (Icc (b - R ^ 2) b) t) x‖ ≤ K)
    (hBK : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ ball x₀ R,
      ∀ i ≤ k, ∀ j ≤ m + 2 * k, ‖iteratedFDeriv ℝ j
        (fun y => iteratedDerivWithin i (fun s => drift s y) (Icc (b - R ^ 2) b) t) x‖ ≤ K)
    (hcK : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ ball x₀ R,
      ∀ i ≤ k, ∀ j ≤ m + 2 * k, ‖iteratedFDeriv ℝ j
        (fun y => iteratedDerivWithin i (fun s => c s y) (Icc (b - R ^ 2) b) t) x‖ ≤ K)
    (hPDE : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ ball x₀ R,
      cylinderOperator (b - R ^ 2) b e A drift u t x = c t x * u t x)
    (hbound : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ closedBall x₀ R, |u t x| ≤ M) :
    ∀ t ∈ Icc (b - r ^ 2) b, ∀ x ∈ closedBall x₀ r,
      ‖iteratedFDeriv ℝ m (fun y => iteratedDerivWithin k
        (fun s => u s y) (Icc (b - R ^ 2) b) t) x‖ ≤
        mixedJetInteriorCoefficient (Fintype.card ι) ell K k m R r * M := by
  have hh := coordinate_mixed_jet_sum_bound hr hrR hR hell hK hM x₀ hU hball e A drift c u
    k m hu hA hB hc hAsymm helliptic hAK hBK hcK hPDE hbound
  intro t ht x hx
  have h₁ := Finset.single_le_sum (s := Finset.range (m + 1))
    (f := fun j => ‖iteratedFDeriv ℝ j (fun y => iteratedDerivWithin k
      (fun s => u s y) (Icc (b - R ^ 2) b) t) x‖)
    (fun j _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  have h₂ := Finset.single_le_sum (s := Finset.range (k + 1))
    (f := fun i => ∑ j ∈ Finset.range (m + 1),
      ‖iteratedFDeriv ℝ j (fun y => iteratedDerivWithin i
        (fun s => u s y) (Icc (b - R ^ 2) b) t) x‖)
    (fun i _ => Finset.sum_nonneg (fun j _ => norm_nonneg _))
    (Finset.mem_range.mpr (Nat.lt_succ_self k))
  exact (h₁.trans h₂).trans (hh t ht x hx)

end RicciFlow.Analysis.Parabolic.LocalCylinder
