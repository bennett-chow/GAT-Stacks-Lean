/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.SpatialJetBounds
import RicciFlow.Analysis.Parabolic.LocalCylinder.TimeJetSpatialBound

/-! # Uniform bounds for every spatial jet of the first time derivative -/
set_option autoImplicit false
noncomputable section
open Set Metric
open scoped ContDiff
namespace RicciFlow.Analysis.Parabolic.LocalCylinder

/-- A common numerical bound for the first k spatial operator norms. -/
def jetInteriorNormSumCoefficient (n : ℕ) (ell K : ℝ) (k : ℕ) (R r : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    Real.sqrt ((n : ℝ) ^ j * jetInteriorSumCoefficient n ell K j R r)

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [ProperSpace E] [Fintype ι]

/-- Actual uniform mixed derivatives with one time derivative and arbitrary
finite spatial order follow from the original PDE and the outer scalar bound.
All spatial-jet estimates are discharged by the checked finite induction.
The numerical constant is fixed before choosing any solution family. -/
theorem coordinate_spatial_time_jet_bound
    {b R r ell K M : ℝ} (hr : 0 < r) (hrR : r < R) (hR : R ≤ 1)
    (hell : 0 < ell) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (x₀ : E) {U : Set E} (hU : IsOpen U) (hball : closedBall x₀ R ⊆ U)
    (e : OrthonormalBasis ι ℝ E) (A : ℝ → E → Matrix ι ι ℝ)
    (drift : ℝ → E → E) (c u : ℝ → E → ℝ) (m : ℕ)
    (hu : ContDiffOn ℝ ∞ (Function.uncurry u) (Icc (b - R ^ 2) b ×ˢ U))
    (hA : ∀ t ∈ Icc (b - R ^ 2) b, ∀ i j,
      ContDiffOn ℝ ∞ (fun y => A t y i j) (ball x₀ R))
    (hB : ∀ t ∈ Icc (b - R ^ 2) b, ContDiffOn ℝ ∞ (drift t) (ball x₀ R))
    (hc : ∀ t ∈ Icc (b - R ^ 2) b, ContDiffOn ℝ ∞ (c t) (ball x₀ R))
    (hAsymm : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ ball x₀ R, (A t x).IsHermitian)
    (helliptic : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ ball x₀ R, ∀ z : ι → ℝ,
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, A t x i j * z i * z j)
    (hAK : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ ball x₀ R, ∀ j ≤ m + 2, ∀ i l,
      ‖iteratedFDeriv ℝ j (fun y => A t y i l) x‖ ≤ K)
    (hBK : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ ball x₀ R, ∀ j ≤ m + 2,
      ‖iteratedFDeriv ℝ j (drift t) x‖ ≤ K)
    (hcK : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ ball x₀ R, ∀ j ≤ m + 2,
      ‖iteratedFDeriv ℝ j (c t) x‖ ≤ K)
    (hPDE : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ ball x₀ R,
      cylinderOperator (b - R ^ 2) b e A drift u t x = c t x * u t x)
    (hbound : ∀ t ∈ Icc (b - R ^ 2) b, ∀ x ∈ closedBall x₀ R, |u t x| ≤ M) :
    ∀ t ∈ Icc (b - r ^ 2) b, ∀ x ∈ closedBall x₀ r,
      ‖iteratedFDeriv ℝ m
        (fun y => derivWithin (fun s => u s y) (Icc (b - R ^ 2) b) t) x‖ ≤
      ((Fintype.card ι : ℝ) ^ 2 + 2) * 2 ^ m * K *
        jetInteriorNormSumCoefficient (Fintype.card ι) ell K (m + 2) R r * M := by
  let S := jetInteriorNormSumCoefficient (Fintype.card ι) ell K (m + 2) R r * M
  have hS : 0 ≤ S := mul_nonneg
    (Finset.sum_nonneg (fun j _ => Real.sqrt_nonneg _)) hM
  intro t ht x hx
  have htR : t ∈ Icc (b - R ^ 2) b := by
    exact ⟨by nlinarith [ht.1], ht.2⟩
  have hxR : x ∈ ball x₀ R := (closedBall_subset_ball hrR) hx
  have hslice : ContDiffOn ℝ ∞ (u t) (ball x₀ R) :=
    (hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun y hy => ⟨htR, hy⟩)).mono (ball_subset_closedBall.trans hball)
  have huS (j : ℕ) (hj : j ≤ m + 2) : ‖iteratedFDeriv ℝ j (u t) x‖ ≤ S := by
    have hh := coordinate_spatial_jet_bound hr hrR hR hell hK hM x₀ hU hball
      e A drift c u j hu hA hB hc hAsymm helliptic
      (fun s hs y hy l hl => hAK s hs y hy l (hl.trans hj))
      (fun s hs y hy l hl => hBK s hs y hy l (hl.trans hj))
      (fun s hs y hy l hl => hcK s hs y hy l (hl.trans hj)) hPDE hbound t ht x hx
    have hterm : Real.sqrt ((Fintype.card ι : ℝ) ^ j *
        jetInteriorSumCoefficient (Fintype.card ι) ell K j R r) ≤
        jetInteriorNormSumCoefficient (Fintype.card ι) ell K (m + 2) R r :=
      Finset.single_le_sum (s := Finset.range (m + 2 + 1))
        (f := fun l => Real.sqrt ((Fintype.card ι : ℝ) ^ l *
          jetInteriorSumCoefficient (Fintype.card ι) ell K l R r))
        (fun l _ => Real.sqrt_nonneg _) (Finset.mem_range.mpr (by omega))
    exact hh.trans (mul_le_mul_of_nonneg_right hterm hM)
  have hh := norm_iteratedFDeriv_time_derivative_le isOpen_ball e A drift c u
    (hA t htR) (hB t htR) (hc t htR) hslice hxR (hPDE t htR) m hK hS
    (fun j hj => hAK t htR x hxR j (by omega))
    (fun j hj => hBK t htR x hxR j (by omega))
    (fun j hj => hcK t htR x hxR j (by omega)) huS
  exact hh.trans_eq (by dsimp [S]; ring)

end RicciFlow.Analysis.Parabolic.LocalCylinder
