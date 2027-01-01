/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Exterior
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Comparison
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.MatchedComparison

/-! # Matched scalar comparison on an orbifold with smooth spherical end -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace BryantOrbifold.SmoothExterior

variable {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {A : Atlas X}
  {g : RiemannianMetric A} {f : SmoothFunction A}
  {N : Type*} [TopologicalSpace N] [ChartedSpace V N] [IsManifold model ∞ N]
  [T3Space N]
  (E : SmoothExterior g f N) {B b : ℝ → ℝ} {c : ℝ}

/-- The asymptotic scalar lower comparison extends through every finite quotient chart. -/
theorem slide (hm : HasMatchedEnd E.metric E.potential B b c) (hs : SolitonEquations g f)
    (hproper : IsProperMap (f : X → ℝ)) (hmin : ∃ p, f p = 0)
    (href : ReferenceScalar B) (hB : ContDiff ℝ ∞ B) (hB₀ : B 0 = 1) :
    ∀ p, B (f p + max 0 c) ≤ g.scalar p := by
  have hmono : AntitoneOn B (Ici 0) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hxy
    · rfl
    rcases eq_or_lt_of_le (show 0 ≤ x from hx) with rfl | hx
    · rw [hB₀]
      exact (href.range_pos hxy).2.le
    · exact (href.strictAnti hx (hx.trans hxy) hxy).le
  obtain ⟨p, hp⟩ := hmin
  have hz : f.lift p (A.chart p).origin = 0 := (congrArg f (A.center p)).trans hp
  have hpR : g.scalar p = 1 := BryantComparison.Local.scalar_eq_one_of_critical (hs p) _
    (BryantComparison.Local.gradient_zero_at_tip (hs p) _ hz)
  refine slide_profiles_of_open_contact (le_max_left ..) hproper hs.potential_nonneg
    g.continuous_scalar hs.scalar_pos hB.continuous hmono
    (tendsto_zero_of_mul_argument href.leading)
    ?_ ⟨p, hp, fun d hd => ((href.range_pos ((le_max_left ..).trans_lt hd)).2).trans_eq hpR.symm⟩ ?_
  · intro d hd
    obtain ⟨S, hS⟩ := hm.eventually_gt_shift href ((le_max_right ..).trans_lt hd)
    refine ⟨max E.threshold S, fun x hx => ?_⟩
    have ht : x ∈ E.project.target := E.target_eq ▸ (le_max_left ..).trans_lt hx
    have h := hS (E.project.symm x) (by
      rw [E.potential_symm ht]
      exact (le_max_right ..).trans_lt hx)
    rwa [← E.scalar_project, E.project.right_inv ht, E.potential_symm ht] at h
  · intro d hd hw
    let φ := fun z => B (z + d)
    have hφ : ContDiff ℝ ∞ φ := hB.comp (contDiff_id.add contDiff_const)
    have hd' : 0 < d := (le_max_left ..).trans_lt hd
    have h₁ : deriv φ = fun z => deriv B (z + d) := funext (deriv_comp_add_const B d)
    have hODE (y : X) : BryantComparison.ProfileEquationAt φ (f y) := by
      unfold BryantComparison.ProfileEquationAt
      rw [h₁, deriv_comp_add_const]
      exact href.equation _ (add_pos_of_nonneg_of_pos (hs.potential_nonneg y) hd')
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    have hR : g.scalar y < 1 := hy ▸
      (href.range_pos (add_pos_of_nonneg_of_pos (hs.potential_nonneg y) hd')).2
    exact (regular_contact hs hφ y hR (Eq.symm hy) hw (.of_forall hODE)).mono fun _ h => h.symm

/-- The phase of the matched end is nonnegative even if the compact core has singularities. -/
theorem phase_nonneg (hm : HasMatchedEnd E.metric E.potential B b c) (hs : SolitonEquations g f)
    (hproper : IsProperMap (f : X → ℝ)) (hmin : ∃ p, f p = 0)
    (href : ReferenceScalar B) (hB : ContDiff ℝ ∞ B) (hB₀ : B 0 = 1)
    (hB' : deriv B 0 = -(1 / 2)) : 0 ≤ c := by
  by_contra! hc
  have hw := E.slide hm hs hproper hmin href hB hB₀
  rw [max_eq_left hc.le] at hw
  have heq := zero_shift_scalar hs hB hB₀ hB' (fun _ hz => (href.range_pos hz).2)
    (fun z hz => href.equation z hz) hmin (by simpa only [add_zero] using hw)
  exact hc.ne (hm.phase_eq_of_scalar_eq href (d := 0) fun y => by
    rw [← E.scalar_project, heq, E.potential_project, add_zero])

end BryantOrbifold.SmoothExterior
