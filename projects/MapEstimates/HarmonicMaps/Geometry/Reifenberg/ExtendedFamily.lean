/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.SubspaceFamily
import HarmonicMaps.Geometry.AffinePlaneComparison

/-!
# Extended Reifenberg planes from admissible original centers

The small-scale branch chooses one source center for each pair (x,r),
with c(y)≤r and |x−y|≤r/250. Thus changing the smoothed scale changes
admissibility, not the plane at a query admissible for both scales. The
large-scale branch uses the seed. The choice need not be continuous.
-/
open Set Metric
open scoped NNReal
noncomputable section
namespace Reifenberg
variable {E : Type*} [NormedAddCommGroup E]

private def originalCenter (c : E → ℝ) (x : E) (r : ℝ) : E := by
  classical
  exact if h : ∃ y ∈ ball (0 : E) 1, c y ≤ r ∧ dist x y ≤ r / 250 then h.choose else 0

private theorem originalCenter_spec {c : E → ℝ} {x : E} {r : ℝ}
    (h : ∃ y ∈ ball (0 : E) 1, c y ≤ r ∧ dist x y ≤ r / 250) :
    originalCenter c x r ∈ ball (0 : E) 1 ∧ c (originalCenter c x r) ≤ r ∧
      dist x (originalCenter c x r) ≤ r / 250 := by
  simp only [originalCenter, dite_eq_left h]
  exact h.choose_spec

variable [NormedSpace ℝ E]

/-- Extend the source planes using a source center chosen once per query.
The scale specifies admissibility; inadmissible queries are assigned the seed. -/
def extendedPlane (c : E → ℝ) (L : E → ℝ → AffineSubspace ℝ E)
    (σ : E → ℝ) (x : E) (r : ℝ) : AffineSubspace ℝ E :=
  if r < 1 / 1000 ∧ σ x ≤ r then L (originalCenter c x r) (1000 * r)
    else L 0 ((c 0 + 2) / 2)

/-- The large-scale branch is exactly the admissible seed plane. -/
theorem extendedPlane_eq_seed (c : E → ℝ) (L : E → ℝ → AffineSubspace ℝ E)
    (σ : E → ℝ) (x : E) {r : ℝ} (hr : 1 / 1000 ≤ r) :
    extendedPlane c L σ x r = L 0 ((c 0 + 2) / 2) := by
  simp only [extendedPlane, not_lt.mpr hr, false_and, ite_false]

/-- The small-scale branch retains both the original cutoff and center bounds. -/
theorem extendedPlane_eq_source {c σ : E → ℝ} (L : E → ℝ → AffineSubspace ℝ E)
    (hcenter : ∀ x, σ x < 2000 → ∃ y ∈ ball (0 : E) 1,
      c y ≤ σ x ∧ dist x y ≤ σ x / 250) {x : E} {r : ℝ}
    (hσr : σ x ≤ r) (hr : r < 1 / 1000) :
    ∃ y ∈ ball (0 : E) 1, c y ≤ r ∧ dist x y ≤ r / 250 ∧
      extendedPlane c L σ x r = L y (1000 * r) := by
  have hex : ∃ y ∈ ball (0 : E) 1, c y ≤ r ∧ dist x y ≤ r / 250 := by
    obtain ⟨y, hy, hcy, hxy⟩ := hcenter x (by linarith)
    exact ⟨y, hy, hcy.trans hσr, hxy.trans (by linarith)⟩
  have h := originalCenter_spec hex
  exact ⟨_, h.1, h.2.1, h.2.2,
    by simp only [extendedPlane, ite_eq_left (And.intro hr hσr)]⟩

/-- A query admissible for two stages has exactly the same plane at both.
This is a choice-consistency statement, not merely a small Hausdorff error. -/
theorem extendedPlane_eq_of_admissible (c : E → ℝ) (L : E → ℝ → AffineSubspace ℝ E)
    {σ τ : E → ℝ} {x : E} {r : ℝ} (hσ : σ x ≤ r) (hτ : τ x ≤ r) :
    extendedPlane c L σ x r = extendedPlane c L τ x r := by
  simp only [extendedPlane, hσ, hτ, and_true]

end Reifenberg

namespace IsReifenbergSubspaceFamily
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {δ : ℝ≥0} {c σ : E → ℝ} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)
include hF

/-- Admissible centers retain a sharper cutoff comparison than the coarse
10⁻³ bound: the original cutoff is at most (26/25) times the smoothed scale. -/
theorem cutoff_le_mul_of_admissible_centers
    (hcenter : ∀ x, σ x < 2000 → ∃ y ∈ ball (0 : E) 1,
      c y ≤ σ x ∧ dist x y ≤ σ x / 250) {x : E} (hx : x ∈ ball (0 : E) 1) :
    c x ≤ (26 / 25 : ℝ) * σ x := by
  by_cases hsmall : σ x < 2000
  · obtain ⟨y, hy, hcy, hxy⟩ := hcenter x hsmall
    have h := hF.cutoff_lipschitz.dist_le_mul x hx y hy
    rw [Real.dist_eq] at h
    norm_num only [NNReal.coe_ofNat] at h
    have h' := le_abs_self (c x - c y)
    linarith
  · have hc := (hF.cutoff_bounds x hx).2
    have hσ : 2000 ≤ σ x := le_of_not_gt hsmall
    linarith

/-- The extended plane at a positive admissible radius contains an actual point. -/
theorem extendedPlane_nonempty
    (hcenter : ∀ x, σ x < 2000 → ∃ y ∈ ball (0 : E) 1,
      c y ≤ σ x ∧ dist x y ≤ σ x / 250) {x : E} {r : ℝ}
    (hr : 0 < r) (hσr : σ x ≤ r) :
    Nonempty (Reifenberg.extendedPlane c L σ x r) := by
  by_cases hsmall : r < 1 / 1000
  · obtain ⟨y, hy, hcy, _hxy, he⟩ := Reifenberg.extendedPlane_eq_source L hcenter hσr hsmall
    rw [he]
    obtain ⟨a, ha, _har⟩ := hF.intersects y hy (1000 * r)
      (by positivity) (by linarith) (by linarith)
    exact ⟨⟨a, ha⟩⟩
  · rw [Reifenberg.extendedPlane_eq_seed c L σ x (le_of_not_gt hsmall)]
    obtain ⟨a, ha, _har⟩ := hF.seed_scale_properties.2.2.2
    exact ⟨⟨a, ha⟩⟩

/-- Every admissible extended plane still has the prescribed finite dimension. -/
theorem extendedPlane_dimension
    (hpos : ∀ x, 0 < σ x)
    (hcenter : ∀ x, σ x < 2000 → ∃ y ∈ ball (0 : E) 1,
      c y ≤ σ x ∧ dist x y ≤ σ x / 250) {x : E} {r : ℝ} (hσr : σ x ≤ r) :
    FiniteDimensional ℝ (Reifenberg.extendedPlane c L σ x r).direction ∧
      Module.finrank ℝ (Reifenberg.extendedPlane c L σ x r).direction = k := by
  by_cases hr : r < 1 / 1000
  · obtain ⟨y, hy, hcy, _hxy, he⟩ := Reifenberg.extendedPlane_eq_source L hcenter hσr hr
    rw [he]
    have hr0 : 0 < r := (hpos x).trans_le hσr
    exact hF.dimension y hy _ (by positivity) (by linarith) (by linarith)
  · rw [Reifenberg.extendedPlane_eq_seed c L σ x (le_of_not_gt hr)]
    obtain ⟨h₁, h₂, h₃, _h₄⟩ := hF.seed_scale_properties
    exact hF.dimension 0 (mem_ball_self (by norm_num)) _ (by linarith) h₂.le h₃.le

/-- The small admissible extended plane meets B_(2r)(x); its source's
1000r intersection alone is not used as the final nonemptiness radius. -/
theorem extendedPlane_intersects_small
    (hδ : (δ : ℝ) ≤ 1 / 4) (hpos : ∀ x, 0 < σ x)
    (hcenter : ∀ x, σ x < 2000 → ∃ y ∈ ball (0 : E) 1,
      c y ≤ σ x ∧ dist x y ≤ σ x / 250) {x : E} {r : ℝ}
    (hσr : σ x ≤ r) (hr : r < 1 / 1000) :
    ((Reifenberg.extendedPlane c L σ x r : Set E) ∩ ball x (2 * r)).Nonempty := by
  obtain ⟨y, hy, hcy, hxy, he⟩ := Reifenberg.extendedPlane_eq_source L hcenter hσr hr
  rw [he]
  exact hF.scaled_plane_intersects hδ hy ((hpos x).trans_le hσr) hcy hr hxy

end IsReifenbergSubspaceFamily
