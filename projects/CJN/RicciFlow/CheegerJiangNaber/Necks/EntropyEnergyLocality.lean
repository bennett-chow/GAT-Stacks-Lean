/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.EnergyGoodSet

/-! Locality of the original admissible energy and its actual low-energy set. -/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal NNReal
namespace CheegerJiangNaber.NeckGeometry
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X}

/-- The admissible small-scale average only observes positive times at most
two and points in B2 when its center lies in B15/8. -/
theorem admissibleBallAverage_congr_on_buffer (N : NeckGeometry n k δ η p)
    {W₁ W₂ : ℝ → X → ℝ}
    (hW : ∀ t : ℝ, 0 < t → t ≤ 2 → ∀ y ∈ ball p 2, W₁ t y = W₂ t y)
    {x : X} (hx : x ∈ ball p (15 / 8)) {s : ℝ} (hs : 0 < s) (hsmax : s ≤ 1 / 32) :
    N.admissibleBallAverage W₁ s x = N.admissibleBallAverage W₂ s x := by
  classical
  unfold admissibleBallAverage
  split_ifs
  · apply congrArg (fun q : ℝ≥0∞ => (neckPackingMeasure k N.centers N.radius (ball x s))⁻¹ * q)
    apply setLIntegral_congr_fun isOpen_ball.measurableSet
    intro y hy
    have hy2 : y ∈ ball p 2 := by
      have hd := dist_triangle y x p
      have hyx : dist y x < s := hy
      have hxp : dist x p < 15 / 8 := hx
      change dist y p < 2
      linarith only [hd, hyx, hxp, hsmax]
    have hs2 : s ^ 2 ≤ (1 / 32 : ℝ) ^ 2 :=
      (sq_le_sq₀ hs.le (by norm_num)).mpr hsmax
    dsimp only
    rw [hW (s ^ 2 / 2) (by positivity) (by nlinarith only [hs2]) y hy2,
      hW (2 * s ^ 2) (by positivity) (by nlinarith only [hs2]) y hy2]
  · rfl

/-- Local agreement passes to the exact source sum, without global
measurability or a fictitious entropy value at time zero. -/
theorem admissibleDyadicEnergy_congr_on_buffer (N : NeckGeometry n k δ η p)
    {W₁ W₂ : ℝ → X → ℝ}
    (hW : ∀ t : ℝ, 0 < t → t ≤ 2 → ∀ y ∈ ball p 2, W₁ t y = W₂ t y)
    {x : X} (hx : x ∈ ball p (15 / 8)) :
    N.admissibleDyadicEnergy W₁ x = N.admissibleDyadicEnergy W₂ x := by
  apply tsum_congr
  intro j
  apply N.admissibleBallAverage_congr_on_buffer hW hx (dyadicScale_pos _)
  have hh : dyadicScale (5 + j) ≤ dyadicScale 5 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right 5 j)
  norm_num [dyadicScale] at hh ⊢
  exact hh

/-- The actual energy good set is unchanged by any extension that agrees on
the observation buffer; measurability can therefore be proved using that extension. -/
theorem energyGoodSet_congr_on_buffer (N : NeckGeometry n k δ η p)
    {W₁ W₂ : ℝ → X → ℝ}
    (hW : ∀ t : ℝ, 0 < t → t ≤ 2 → ∀ y ∈ ball p 2, W₁ t y = W₂ t y) (a : ℝ) :
    N.energyGoodSet W₁ a = N.energyGoodSet W₂ a := by
  ext x
  constructor
  · rintro ⟨hx, henergy⟩
    refine ⟨hx, ?_⟩
    change N.admissibleDyadicEnergy W₂ x ≤ ENNReal.ofReal a
    rw [← N.admissibleDyadicEnergy_congr_on_buffer hW hx.2]
    exact henergy
  · rintro ⟨hx, henergy⟩
    refine ⟨hx, ?_⟩
    change N.admissibleDyadicEnergy W₁ x ≤ ENNReal.ofReal a
    rw [N.admissibleDyadicEnergy_congr_on_buffer hW hx.2]
    exact henergy

end CheegerJiangNaber.NeckGeometry
