/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Necks.RadiusControl

/-! A small center controls every radius; otherwise the initial positive-floor base applies. -/

noncomputable section
open Set Metric MeasureTheory
open scoped NNReal
namespace CheegerJiangNaber.NeckGeometry
variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
  {n k : ℕ} {δ : ℝ≥0} {η : ℝ} {p : X}

/-- The radius at one center controls every removed radius in B_2. -/
theorem radius_le_of_one_small_center (N : NeckGeometry n k δ η p)
    (x : N.centers) {a : ℝ} (hx : (N.radius x : ℝ) ≤ a) (y : N.centers) :
    (N.radius y : ℝ) ≤ a + 4 * (δ : ℝ) := by
  have hx' : dist (x : X) p < 2 := N.centers_subset x.property
  have hy' : dist (y : X) p < 2 := N.centers_subset y.property
  have hd : dist (x : X) (y : X) ≤ 4 := by
    have ht := dist_triangle (x : X) p (y : X)
    rw [dist_comm p (y : X)] at ht
    linarith
  have hh := N.radius_le_add_mul_dist x y
  nlinarith [mul_le_mul_of_nonneg_left hd δ.coe_nonneg]

/-- A center below the initial floor makes all radii small enough for the
B_(31/16) and dyadic Fubini buffer budgets. -/
theorem radius_le_one_div_128_of_small_center (N : NeckGeometry n k δ η p)
    (hδ : δ ≤ 1 / 1024) (x : N.centers) (hx : (N.radius x : ℝ) ≤ 1 / 1024)
    (y : N.centers) : (N.radius y : ℝ) ≤ 1 / 128 := by
  have hh := N.radius_le_of_one_small_center x hx y
  have hδR : (δ : ℝ) ≤ 1 / 1024 := by exact_mod_cast hδ
  linarith

/-- For delta<=2^(-10), either the proved initial packing base applies, or
all center radii are at most 2^(-7). No global positive minimum is assumed. -/
theorem initial_floor_or_small_radii (N : NeckGeometry n k δ η p)
    (hδ : δ ≤ 1 / 1024) :
    (∀ x : N.centers, ((2 : ℝ) ^ 10)⁻¹ ≤ (N.radius x : ℝ)) ∨
      (∀ x : N.centers, (N.radius x : ℝ) ≤ 1 / 128) := by
  classical
  by_cases hf : ∀ x : N.centers, ((2 : ℝ) ^ 10)⁻¹ ≤ (N.radius x : ℝ)
  · exact Or.inl hf
  · push Not at hf
    obtain ⟨x, hx⟩ := hf
    right
    exact N.radius_le_one_div_128_of_small_center hδ x (by norm_num at hx ⊢; exact hx.le)

end CheegerJiangNaber.NeckGeometry
