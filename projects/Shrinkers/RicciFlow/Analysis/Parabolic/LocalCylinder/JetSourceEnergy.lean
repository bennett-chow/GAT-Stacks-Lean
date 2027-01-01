/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.JetSourceBound
import RicciFlow.Analysis.Parabolic.LocalCylinder.JetEnergyInequality

/-! # Actual differentiated-source energy bounds from the original PDE -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Analysis.Calculus
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- An explicit coefficient for the sum of squared actual k-th sources. -/
def jetSourceSquareCoefficient (n k : ℕ) (K : ℝ) : ℝ :=
  (n : ℝ) ^ k * jetSourceCoefficient n K k 0 ^ 2 * (k + 2 : ℕ) *
    ∑ j ∈ Finset.range (k + 2), (n : ℝ) ^ j

/-- The original scalar PDE and actual coefficient jets imply a squared
source bound by the actual energies through order k+1. No source estimate
or higher-jet bound is assumed. -/
theorem cylinderOperator_coordinateJet_source_energy_le
    {a b : ℝ} (hab : a < b) {U : Set E} (hU : IsOpen U)
    (e : OrthonormalBasis ι ℝ E) (A : ℝ → E → Matrix ι ι ℝ)
    (drift : ℝ → E → E) (c u : ℝ → E → ℝ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ U))
    (hA : ∀ t ∈ Icc a b, ∀ i j, ContDiffOn ℝ ∞ (fun y => A t y i j) U)
    (hB : ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (drift t) U)
    (hc : ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (c t) U)
    (hPDE : ∀ t ∈ Icc a b, ∀ x ∈ U,
      cylinderOperator a b e A drift u t x = c t x * u t x)
    {t : ℝ} (ht : t ∈ Icc a b) {x : E} (hx : x ∈ U) (k : ℕ)
    {K : ℝ} (hK : 0 ≤ K)
    (hAK : ∀ j ≤ k, ∀ i l, ‖iteratedFDeriv ℝ j (fun y => A t y i l) x‖ ≤ K)
    (hBK : ∀ j ≤ k, ‖iteratedFDeriv ℝ j (drift t) x‖ ≤ K)
    (hcK : ∀ j ≤ k, ‖iteratedFDeriv ℝ j (c t) x‖ ≤ K) :
    (∑ v : Fin k → ι, cylinderOperator a b e A drift
        (fun s y => coordinateJetComponent e k (u s) v y) t x ^ 2) ≤
      jetSourceSquareCoefficient (Fintype.card ι) k K *
        ((∑ j ∈ Finset.range (k + 1), coordinateJetEnergy e j (u t) x) +
          coordinateJetEnergy e (k + 1) (u t) x) := by
  classical
  let S : ℝ := ∑ j ∈ Finset.range (k + 2), ‖iteratedFDeriv ℝ j (u t) x‖
  let P : ℝ := ∑ j ∈ Finset.range (k + 2), (Fintype.card ι : ℝ) ^ j
  let W : ℝ := ∑ j ∈ Finset.range (k + 2), coordinateJetEnergy e j (u t) x
  let C := jetSourceCoefficient (Fintype.card ι) K k 0
  have hC : 0 ≤ C := jetSourceCoefficient_nonneg _ _ _ hK
  have hS : 0 ≤ S := Finset.sum_nonneg (fun j _ => norm_nonneg _)
  have hw (j : ℕ) : 0 ≤ coordinateJetEnergy e j (u t) x :=
    Finset.sum_nonneg (fun v _ => sq_nonneg _)
  have hslice : ContDiffOn ℝ ∞ (u t) U :=
    hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy => ⟨ht, hy⟩)
  have huS (j : ℕ) (hj : j ≤ k + 1) : ‖iteratedFDeriv ℝ j (u t) x‖ ≤ S := by
    exact Finset.single_le_sum (s := Finset.range (k + 2))
      (f := fun l => ‖iteratedFDeriv ℝ l (u t) x‖) (fun l _ => norm_nonneg _)
      (Finset.mem_range.mpr (by omega))
  have hSrc (v : Fin k → ι) :
      |cylinderOperator a b e A drift
        (fun s y => coordinateJetComponent e k (u s) v y) t x| ≤ C * S := by
    rw [cylinderOperator_coordinateJet_eq_source hab hU e A drift c u hu
      (fun s hs y hy i j => ((hA s hs i j).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
      (fun s hs y hy => ((hB s hs).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp))
      hPDE k v ht hx]
    have h := norm_iteratedFDeriv_coordinateJetSource_le hU e (A t) (drift t) (c t) (u t)
      (hA t ht) (hB t ht) (hc t ht) hslice hx k 0 v hK hS
      (by simpa only [Nat.add_zero] using hAK)
      (by simpa only [Nat.add_zero] using hBK)
      (by simpa only [Nat.add_zero] using hcK)
      (by simpa only [Nat.add_zero] using huS)
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h
  have hsources : (∑ v : Fin k → ι, cylinderOperator a b e A drift
        (fun s y => coordinateJetComponent e k (u s) v y) t x ^ 2) ≤
      (Fintype.card ι : ℝ) ^ k * C ^ 2 * S ^ 2 := by
    have hh := Finset.sum_le_sum (s := Finset.univ) (fun v _ =>
      (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hC hS)).2 (hSrc v))
    simp only [sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow] at hh
    exact hh.trans_eq (by ring)
  have hnorm (j : ℕ) (hj : j ∈ Finset.range (k + 2)) :
      ‖iteratedFDeriv ℝ j (u t) x‖ ^ 2 ≤ P * coordinateJetEnergy e j (u t) x := by
    have hp : (Fintype.card ι : ℝ) ^ j ≤ P :=
      Finset.single_le_sum (fun l _ => by positivity) hj
    exact (norm_iteratedFDeriv_sq_le_coordinateJetEnergy e j (u t) x).trans
      (mul_le_mul_of_nonneg_right hp (hw j))
  have hsum : (∑ j ∈ Finset.range (k + 2), ‖iteratedFDeriv ℝ j (u t) x‖ ^ 2) ≤ P * W := by
    calc
      _ ≤ ∑ j ∈ Finset.range (k + 2), P * coordinateJetEnergy e j (u t) x :=
        Finset.sum_le_sum hnorm
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hsquare : S ^ 2 ≤ (k + 2 : ℕ) * (P * W) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (k + 2))
      (fun _ => (1 : ℝ)) (fun j => ‖iteratedFDeriv ℝ j (u t) x‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  have hm := mul_le_mul_of_nonneg_left hsquare
    (show 0 ≤ (Fintype.card ι : ℝ) ^ k * C ^ 2 by positivity)
  have result := hsources.trans hm
  have he : W = (∑ j ∈ Finset.range (k + 1), coordinateJetEnergy e j (u t) x) +
      coordinateJetEnergy e (k + 1) (u t) x := Finset.sum_range_succ _ (k + 1)
  rw [he] at result
  exact result.trans_eq (by dsimp [jetSourceSquareCoefficient, C, P]; ring)

/-- The original scalar PDE and actual coefficient jet bounds give the
coercive higher-jet energy inequality, with no assumed source estimate. -/
theorem cylinderOperator_coordinateJetEnergy_le_of_pde
    {a b : ℝ} (hab : a < b) {U : Set E} (hU : IsOpen U)
    (e : OrthonormalBasis ι ℝ E) (A : ℝ → E → Matrix ι ι ℝ)
    (drift : ℝ → E → E) (c u : ℝ → E → ℝ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc a b ×ˢ U))
    (hA : ∀ t ∈ Icc a b, ∀ i j, ContDiffOn ℝ ∞ (fun y => A t y i j) U)
    (hB : ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (drift t) U)
    (hc : ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (c t) U)
    (hPDE : ∀ t ∈ Icc a b, ∀ x ∈ U,
      cylinderOperator a b e A drift u t x = c t x * u t x)
    {t : ℝ} (ht : t ∈ Icc a b) {x : E} (hx : x ∈ U) (k : ℕ)
    {K : ℝ} (hK : 0 ≤ K)
    (hAK : ∀ j ≤ k, ∀ i l, ‖iteratedFDeriv ℝ j (fun y => A t y i l) x‖ ≤ K)
    (hBK : ∀ j ≤ k, ‖iteratedFDeriv ℝ j (drift t) x‖ ≤ K)
    (hcK : ∀ j ≤ k, ‖iteratedFDeriv ℝ j (c t) x‖ ≤ K)
    {ell : ℝ} (hell : 0 < ell)
    (helliptic : ∀ z : ι → ℝ, ell * (∑ i, z i ^ 2) ≤
      ∑ i, ∑ j, A t x i j * z i * z j) :
    cylinderOperator a b e A drift (fun s y => coordinateJetEnergy e k (u s) y) t x ≤
      -ell * coordinateJetEnergy e (k + 1) (u t) x +
        (2 * (1 + (1 + jetSourceSquareCoefficient (Fintype.card ι) k K) / ell + ell)) *
          ∑ j ∈ Finset.range (k + 1), coordinateJetEnergy e j (u t) x := by
  have hQ : 0 ≤ jetSourceSquareCoefficient (Fintype.card ι) k K := by
    unfold jetSourceSquareCoefficient
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg (fun j _ => by positivity)
  have hs := cylinderOperator_coordinateJet_source_energy_le hab hU e A drift c u hu
    hA hB hc hPDE ht hx k hK hAK hBK hcK
  have hs' : (∑ v : Fin k → ι, cylinderOperator a b e A drift
        (fun s y => coordinateJetComponent e k (u s) v y) t x ^ 2) ≤
      (Real.sqrt (jetSourceSquareCoefficient (Fintype.card ι) k K)) ^ 2 *
        ((∑ j ∈ Finset.range (k + 1), coordinateJetEnergy e j (u t) x) +
          coordinateJetEnergy e (k + 1) (u t) x) := by
    rwa [Real.sq_sqrt hQ]
  have h := cylinderOperator_coordinateJetEnergy_le hU e A drift u k hu ht hx
    hell helliptic hs'
  simpa only [Real.sq_sqrt hQ] using h

end RicciFlow.Analysis.Parabolic.LocalCylinder
