/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Contracts
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Changing radius on a spherical exterior without changing angle -/

open Set Manifold
open scoped Manifold ContDiff Topology
noncomputable section
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)

/-- Replace Euclidean radius by σ and preserve the angular variable away from the origin. -/
def radialMap (σ : ℝ → ℝ) (x : Euc 4) : Euc 4 := (σ ‖x‖ / ‖x‖) • x

theorem norm_radialMap {σ : ℝ → ℝ} {x : Euc 4} (hx : 0 < ‖x‖) (hσ : 0 ≤ σ ‖x‖) :
    ‖radialMap σ x‖ = σ ‖x‖ := by
  rw [radialMap, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hσ hx.le)]
  field_simp

theorem radialMap_inverse {σ τ : ℝ → ℝ} {x : Euc 4} (hx : 0 < ‖x‖) (hσ : 0 < σ ‖x‖)
    (hτσ : τ (σ ‖x‖) = ‖x‖) : radialMap τ (radialMap σ x) = x := by
  change (τ ‖radialMap σ x‖ / ‖radialMap σ x‖) • radialMap σ x = x
  rw [norm_radialMap hx hσ.le, hτσ, radialMap, smul_smul]
  rw [show ‖x‖ / σ ‖x‖ * (σ ‖x‖ / ‖x‖) = 1 by field_simp, one_smul]

theorem smooth_radialMap {σ : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a) (hσ : ContDiffOn ℝ ∞ σ (Ioi a)) :
    ContDiffOn ℝ ∞ (radialMap σ) {x | a < ‖x‖} := by
  intro x hx
  have hpos := lt_of_le_of_lt ha hx
  have hn : ContDiffAt ℝ ∞ (norm : Euc 4 → ℝ) x := contDiffAt_norm ℝ (norm_pos_iff.mp hpos)
  exact (((hσ.contDiffAt (isOpen_Ioi.mem_nhds hx)).comp x hn).div hn hpos.ne').smul
    (contDiffAt_id (x := x)) |>.contDiffWithinAt

/-- Smooth radial inverse maps on two rays define a diffeomorphism of actual Euclidean exteriors. -/
def exteriorRadialDiffeomorph (σ τ : ℝ → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hσ : ContDiffOn ℝ ∞ σ (Ioi a)) (hτ : ContDiffOn ℝ ∞ τ (Ioi b))
    (hmap : MapsTo σ (Ioi a) (Ioi b)) (hmap' : MapsTo τ (Ioi b) (Ioi a))
    (hleft : LeftInvOn τ σ (Ioi a)) (hright : RightInvOn τ σ (Ioi b)) :
    PartialDiffeomorph I₄ I₄ (Euc 4) (Euc 4) ∞ where
  toFun := radialMap σ
  invFun := radialMap τ
  source := {x | a < ‖x‖}
  target := {x | b < ‖x‖}
  map_source' := fun x hx => by
    change b < ‖radialMap σ x‖
    rw [norm_radialMap (ha.trans_lt hx) (hb.trans (hmap hx).le)]
    exact hmap hx
  map_target' := fun x hx => by
    change a < ‖radialMap τ x‖
    rw [norm_radialMap (hb.trans_lt hx) (ha.trans (hmap' hx).le)]
    exact hmap' hx
  left_inv' := fun x hx => radialMap_inverse (ha.trans_lt hx) (hb.trans_lt (hmap hx)) (hleft hx)
  right_inv' := fun x hx => radialMap_inverse (hb.trans_lt hx) (ha.trans_lt (hmap' hx)) (hright hx)
  open_source := isOpen_lt continuous_const continuous_norm
  open_target := isOpen_lt continuous_const continuous_norm
  contMDiffOn_toFun := (smooth_radialMap ha hσ).contMDiffOn
  contMDiffOn_invFun := (smooth_radialMap hb hτ).contMDiffOn

end BryantBlueprint
