/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.NeckEnds.Affine

/-! Quantitative control of the affine radius change between exact and buffered endpoints. -/
noncomputable section
open Set Manifold Metric Filter
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)

/-- The canonical correction extends the model interval at both ends. In normalized
coordinates the slope and the radial translation are small at every source radius,
with constants independent of the ratio of the two endpoints. -/
theorem exists_buffered_end_parameters (Q : RoundSphereQuotient V 3) {a b w : ℝ}
    (ha : 0 < a) (hab : 4 * a ≤ b) (hw : 0 ≤ w) (hw' : w ≤ 1 / 8) :
    ∃ (l c : ℝ) (E : PartialDiffeomorph J J (positiveRadius × Q.Q) (positiveRadius × Q.Q) ∞),
      1 ≤ l ∧ |l-1| ≤ 2*w ∧ |c| ≤ 4*w*a ∧
      E.source = (fun z => z.1.val) ⁻¹' Ioo a b ∧
      E.target = (fun z => z.1.val) ⁻¹' Ioo ((1-2*w)*a) ((1+w/2)*b) ∧
      (∀ z ∈ E.source, (E z).1.val = l*z.1.val+c ∧ (E z).2 = z.2) ∧
      ∀ x : V, ‖x‖ ∈ Ioo a b →
        E (roundShellCover Q x) = roundShellCover Q ((l + c / ‖x‖) • x) := by
  have hd : 0 < b-a := by linarith
  let q := (2*a+b/2)/(b-a)
  have hq : 0 ≤ q := div_nonneg (by linarith) hd.le
  have hq' : q ≤ 2 := (div_le_iff₀ hd).mpr (by linarith)
  let l := 1+w*q
  let c := -(2*w+w*q)*a
  have h₁ : 1 ≤ l := le_add_of_nonneg_right (mul_nonneg hw hq)
  have h₂ : |l-1| ≤ 2*w := by
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    dsimp [l]
    linarith [mul_le_mul_of_nonneg_left hq' hw]
  have hc : |c| ≤ 4*w*a := by
    have hs : c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith [mul_nonneg hw hq]) ha.le
    rw [abs_of_nonpos hs]
    dsimp [c]
    have hq₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq' hw) ha.le
    linarith
  have he₁ : l*a+c = (1-2*w)*a := by dsimp [l,c]; ring
  have he₂ : l*b+c = (1+w/2)*b := by
    have he : q*(b-a) = 2*a+b/2 := div_mul_cancel₀ _ hd.ne'
    dsimp [l,c]
    linear_combination w*he
  have hu : 0 < (1-2*w)*a := mul_pos (by linarith) ha
  obtain ⟨E,hS,hT,hE⟩ := exists_affine_round_shell_map Q ha hu (zero_lt_one.trans_le h₁) he₁ he₂
  refine ⟨l,c,E,h₁,h₂,hc,hS,hT,hE,?_⟩
  intro x hx
  have hpos : 0 < ‖x‖ := ha.trans hx.1
  have h₀ := norm_ne_zero_iff.mp hpos.ne'
  have hs : roundShellCover Q x ∈ E.source := by
    rw [hS]
    change (roundShellCover Q x).1.val ∈ Ioo a b
    rwa [roundShellCover_radius Q x h₀]
  obtain ⟨hr,hang⟩ := hE _ hs
  rw [roundShellCover_radius Q x h₀] at hr
  have hR : 0 < l + c / ‖x‖ := by
    have hp : 0 < l*‖x‖+c := hr ▸ (E (roundShellCover Q x)).1.property
    have hdiv := div_pos hp hpos
    rwa [add_div,mul_div_cancel_right₀ _ hpos.ne'] at hdiv
  rw [← roundShellDilation_cover Q hR h₀]
  refine Prod.ext (Subtype.ext ?_) hang
  change (E (roundShellCover Q x)).1.val = (l+c/‖x‖)*(roundShellCover Q x).1.val
  rw [hr,roundShellCover_radius Q x h₀]
  field_simp

end DifferentialGeometry.FourManifold
