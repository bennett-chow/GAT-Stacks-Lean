/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Coordinates
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Group.Bounded

/-! # The actual nonlinear Bryant forcing on a protected compact box

The rational definition is totalized, but smoothness is asserted only where
its denominator is nonzero. Uniform bounds are constructed from this actual map.
-/
noncomputable section
open Set
open scoped ContDiff
namespace BryantProfile

/-- The nonlinear part of the divided profile system. -/
def nonlinear (s : ℝ) (u : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (0, (-u.2.1 ^ 2 + u.2.1 * u.2.2 + 2 * u.1 * u.2.1 - u.1 * u.2.2) /
    (2 * (1 + s * u.1)),
    (-2 * u.2.1 ^ 2 + 3 * u.2.1 * u.2.2 + 4 * u.1 * u.2.1 - 3 * u.1 * u.2.2) /
    (2 * (1 + s * u.1)))

/-- The actual shifted forcing for the triangular Green equation. -/
def forcing (k s : ℝ) (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  coordinates (nonlinear s (initial k + coordinates.symm v))

/-- The only denominator factor which needs geometric protection. -/
def denominator (k s : ℝ) (v : ℝ × ℝ × ℝ) : ℝ :=
  1 + s * (k + (coordinates.symm v).1)

/-- The exact nonzero quadratic forcing at the prescribed initial value. -/
theorem forcing_zero (k : ℝ) :
    forcing k 0 0 = (45 * k ^ 2 / 2, 3 * k ^ 2, -5 * k ^ 2 / 2) := by
  ext <;> simp [forcing, nonlinear, coordinates, initial] <;> ring

/-- Smoothness holds on the actual nonzero-denominator domain. -/
theorem contDiffAt_forcing (k : ℝ) {p : ℝ × (ℝ × ℝ × ℝ)}
    (hp : denominator k p.1 p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × (ℝ × ℝ × ℝ) => forcing k q.1 q.2) p := by
  unfold forcing nonlinear
  apply coordinates.contDiff.contDiffAt.comp
  apply ContDiffAt.prodMk contDiffAt_const
  apply ContDiffAt.prodMk
  all_goals apply ContDiffAt.div <;> first | fun_prop | skip
  all_goals exact mul_ne_zero (by norm_num) hp

/-- The open protected domain is an honest smoothness domain. -/
theorem contDiffOn_forcing (k : ℝ) :
    ContDiffOn ℝ ∞ (fun q : ℝ × (ℝ × ℝ × ℝ) => forcing k q.1 q.2)
      {q | denominator k q.1 q.2 ≠ 0} :=
  fun _ hp => (contDiffAt_forcing k hp).contDiffWithinAt

/-- The actual derivative in the state variable depends continuously on time
and state wherever the rational denominator is nonzero. -/
theorem continuousAt_state_fderiv (k : ℝ) {p : ℝ × (ℝ × ℝ × ℝ)}
    (hp : denominator k p.1 p.2 ≠ 0) :
    ContinuousAt (fun q : ℝ × (ℝ × ℝ × ℝ) => fderiv ℝ (forcing k q.1) q.2) p := by
  have h : ContDiffAt ℝ ∞
      (fun q : (ℝ × (ℝ × ℝ × ℝ)) × (ℝ × ℝ × ℝ) => forcing k q.1.1 q.2) (p, p.2) :=
    (contDiffAt_forcing k hp).comp (f := fun q : (ℝ × (ℝ × ℝ × ℝ)) ×
      (ℝ × ℝ × ℝ) => (q.1.1, q.2)) (p, p.2) (by fun_prop)
  exact (h.fderiv (m := 0) (f := fun q : ℝ × (ℝ × ℝ × ℝ) => forcing k q.1)
    (g := Prod.snd) (by fun_prop) (by simp)).continuousAt

/-- The sharper inverse row gives a single denominator lower bound throughout
an entire time/state box. -/
theorem denominator_ge_half {k s d e : ℝ} {v : ℝ × ℝ × ℝ}
    (hs : |s| ≤ d) (hv : ‖v‖ ≤ e) (hbox : d * (|k| + 10 * e / 9) ≤ 1 / 2) :
    1 / 2 ≤ denominator k s v := by
  have ha : |k + (coordinates.symm v).1| ≤ |k| + 10 * e / 9 := by
    have hrow := abs_coordinates_symm_fst_le v
    have hsum := abs_add_le k (coordinates.symm v).1
    linarith
  have hb : |s * (k + (coordinates.symm v).1)| ≤ 1 / 2 := by
    rw [abs_mul]
    exact (mul_le_mul hs ha (abs_nonneg _) ((abs_nonneg s).trans hs)).trans hbox
  unfold denominator
  linarith [neg_abs_le (s * (k + (coordinates.symm v).1))]

/-- A protected positive time radius is constructed for every positive state
radius and every real initial parameter. -/
theorem exists_protected_radius (k : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ d * (|k| + 10 * e / 9) ≤ 1 / 2 := by
  have hpos : 0 < |k| + 10 * e / 9 := by positivity
  refine ⟨1 / (2 * (|k| + 10 * e / 9)), by positivity, ?_⟩
  apply le_of_eq
  field_simp

/-- Actual smoothness and compactness supply one uniform forcing bound and one
uniform state Lipschitz constant on a genuinely protected box. No bounds or
solution are assumed as inputs. -/
theorem exists_uniform_forcing_bounds (k : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ d M L : ℝ, 0 < d ∧ 0 ≤ M ∧ 0 ≤ L ∧
      (∀ s : ℝ, |s| ≤ d → ∀ v : ℝ × ℝ × ℝ, ‖v‖ ≤ e →
        1 / 2 ≤ denominator k s v ∧ ‖forcing k s v‖ ≤ M ∧
          ‖fderiv ℝ (forcing k s) v‖ ≤ L) ∧
      (∀ s : ℝ, |s| ≤ d → ∀ v w : ℝ × ℝ × ℝ, ‖v‖ ≤ e → ‖w‖ ≤ e →
        ‖forcing k s v - forcing k s w‖ ≤ L * ‖v - w‖) := by
  obtain ⟨d, hd, hbox⟩ := exists_protected_radius k he
  let K : Set (ℝ × (ℝ × ℝ × ℝ)) := Icc (-d) d ×ˢ Metric.closedBall 0 e
  have hcompact : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hconvex : Convex ℝ K := (convex_Icc _ _).prod (convex_closedBall _ _)
  have hmem {s : ℝ} {v : ℝ × ℝ × ℝ} (hs : |s| ≤ d) (hv : ‖v‖ ≤ e) :
      (s, v) ∈ K := ⟨abs_le.mp hs, by simpa [Metric.mem_closedBall] using hv⟩
  have hsmooth : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × ℝ × ℝ) => forcing k p.1 p.2) K := by
    intro p hp
    have hb := denominator_ge_half (abs_le.mpr hp.1)
      (by simpa [Metric.mem_closedBall] using hp.2) hbox
    exact (contDiffAt_forcing k (by linarith)).contDiffWithinAt
  have hstate : ContinuousOn
      (fun p : ℝ × (ℝ × ℝ × ℝ) => fderiv ℝ (forcing k p.1) p.2) K := by
    intro p hp
    have hb := denominator_ge_half (abs_le.mpr hp.1)
      (by simpa [Metric.mem_closedBall] using hp.2) hbox
    exact (continuousAt_state_fderiv k (by linarith)).continuousWithinAt
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hsmooth.continuousOn
  obtain ⟨L₀, hL₀⟩ := hcompact.exists_bound_of_continuousOn hstate
  obtain ⟨L, hL⟩ := hsmooth.exists_lipschitzOnWith (by simp) hconvex hcompact
  refine ⟨d, max M 0, max (L : ℝ) L₀, hd, le_max_right _ _,
    L.coe_nonneg.trans (le_max_left _ _), ?_, ?_⟩
  · intro s hs v hv
    exact ⟨denominator_ge_half hs hv hbox,
      (hM _ (hmem hs hv)).trans (le_max_left _ _),
      (hL₀ _ (hmem hs hv)).trans (le_max_right _ _)⟩
  · intro s hs v w hv hw
    have h := hL.dist_le_mul (s, v) (hmem hs hv) (s, w) (hmem hs hw)
    change ‖forcing k s v - forcing k s w‖ ≤ (L : ℝ) * max ‖s - s‖ ‖v - w‖ at h
    have hh : ‖forcing k s v - forcing k s w‖ ≤ (L : ℝ) * ‖v - w‖ := by
      simpa only [sub_self, norm_zero, max_eq_right (norm_nonneg _)] using h
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

end BryantProfile
