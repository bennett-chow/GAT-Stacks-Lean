/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.Jets

/-! # Eventual local actual jet bounds from the original coordinate PDE -/
set_option autoImplicit false
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology NNReal
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
open RicciFlow.Analysis.Calculus
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [ProperSpace E] [Fintype ι]

/-- The original equation and finite coefficient-jet bounds give an eventual
uniform bound on an actual mixed jet in a strictly smaller cylinder. The output
uses derivatives within the smaller closed time interval, retaining its top. -/
theorem exists_eventual_inner_mixed_jet_bound
    {a a₁ b R r ell K M : ℝ} (haa : a < a₁) (hab : a₁ < b) (hrR : r < R)
    (hell : 0 < ell) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (x₀ : E) {U : Set E} (hU : IsOpen U) (hball : closedBall x₀ R ⊆ U)
    (e : OrthonormalBasis ι ℝ E) (A : ℕ → ℝ → E → Matrix ι ι ℝ)
    (drift : ℕ → ℝ → E → E) (c u : ℕ → ℝ → E → ℝ) (k m : ℕ)
    (hu : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (Function.uncurry (u n)) (Icc a b ×ˢ U))
    (hA : ∀ᶠ n in atTop, ∀ i j,
      ContDiffOn ℝ ∞ (fun p : ℝ × E => A n p.1 p.2 i j) (Icc a b ×ˢ ball x₀ R))
    (hB : ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (Function.uncurry (drift n)) (Icc a b ×ˢ ball x₀ R))
    (hc : ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (Function.uncurry (c n)) (Icc a b ×ˢ ball x₀ R))
    (hAsymm : ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, (A n t x).IsHermitian)
    (helliptic : ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R, ∀ z : ι → ℝ,
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ j, A n t x i j * z i * z j)
    (hAK : ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R,
      ∀ i ≤ k, ∀ j ≤ m + 2 * k, ∀ l q, ‖iteratedFDeriv ℝ j
        (fun y => iteratedDerivWithin i (fun s => A n s y l q) (Icc a b) t) x‖ ≤ K)
    (hBK : ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R,
      ∀ i ≤ k, ∀ j ≤ m + 2 * k, ‖iteratedFDeriv ℝ j
        (fun y => iteratedDerivWithin i (fun s => drift n s y) (Icc a b) t) x‖ ≤ K)
    (hcK : ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R,
      ∀ i ≤ k, ∀ j ≤ m + 2 * k, ‖iteratedFDeriv ℝ j
        (fun y => iteratedDerivWithin i (fun s => c n s y) (Icc a b) t) x‖ ≤ K)
    (hPDE : ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ x ∈ ball x₀ R,
      cylinderOperator a b e (A n) (drift n) (u n) t x = c n t x * u n t x)
    (hbound : ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ x ∈ closedBall x₀ R, |u n t x| ≤ M) :
    ∃ C : ℝ≥0, ∀ᶠ n in atTop, ∀ t ∈ Icc a₁ b, ∀ x ∈ closedBall x₀ r,
      ‖iteratedFDeriv ℝ m (fun y => iteratedDerivWithin k
        (fun s => u n s y) (Icc a₁ b) t) x‖ ≤ C := by
  let C := mixedJetInteriorCoefficient (Fintype.card ι) ell K k m
    (interiorCylinderRadius R r a a₁) (interiorCylinderRadius R r a a₁ / 2) * M
  refine ⟨⟨max C 0, le_max_right _ _⟩, ?_⟩
  filter_upwards [hu, hA, hB, hc, hAsymm, helliptic, hAK, hBK, hcK, hPDE, hbound]
    with n hun hAn hBn hcn hsymn helln hAKn hBKn hcKn hPDEn hMn
  intro t ht x hx
  have hxU : x ∈ U := hball (closedBall_subset_closedBall hrR.le hx)
  rw [mixed_jet_time_restrict (Icc_subset_Icc haa.le le_rfl)
    (uniqueDiffOn_Icc hab) (uniqueDiffOn_Icc (haa.trans hab)) hU hun ht hxU]
  exact (coordinate_mixed_jet_bound_on_inner_cylinder haa hab.le hrR hell hK hM x₀ hU
    hball e (A n) (drift n) (c n) (u n) k m hun hAn hBn hcn hsymn helln
    hAKn hBKn hcKn hPDEn hMn t ht x hx).trans (le_max_left _ _)

end RicciFlow.Analysis.Parabolic.LocalCylinder
