/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.OrbifoldCutoff

/-! # Compact extension of an invariant test at an orbifold center -/
noncomputable section
open Set Filter Manifold
open scoped Topology Manifold ContDiff
namespace BryantOrbifold
variable {X : Type*} [TopologicalSpace X] [T2Space X] (A : Atlas X)

/-- A nonnegative invariant smooth test on a centered uniformizer agrees near the
center with a globally defined nonnegative compactly supported smooth orbifold test. -/
theorem Atlas.exists_compact_test_of_chart_germ (p : X) (u : C^∞⟮model, (A.chart p).Domain; ℝ⟯)
    (hu : ∀ z, 0 ≤ u z)
    (hinv : ∀ z w, (A.chart p).project z = (A.chart p).project w → u z = u w) :
    ∃ φ : SmoothFunction A, HasCompactSupport (φ : X → ℝ) ∧ (∀ x, 0 ≤ φ x) ∧
      (φ.lift p : (A.chart p).Domain → ℝ) =ᶠ[𝓝 (A.chart p).origin] u := by
  classical
  let c := A.chart p
  obtain ⟨χ, hχ, hone, hK, hsub⟩ := A.exists_smooth_bump c.open_project.isOpen_range
    (p := p) ⟨c.origin, A.center p⟩
  let v (x : X) := if h : x ∈ range c.project then u h.choose else 0
  have hpull (z : c.Domain) : v (c.project z) = u z := by
    have hz : c.project z ∈ range c.project := mem_range_self _
    exact (dite_eq_left hz).trans (hinv hz.choose z hz.choose_spec)
  let w (x : X) := χ x * v x
  have hs : ∀ q, ContMDiff model 𝓘(ℝ) ∞ (w ∘ (A.chart q).project) := by
    intro q z
    by_cases hx : (A.chart q).project z ∈ range c.project
    · obtain ⟨y, hy⟩ := hx
      obtain ⟨T⟩ := A.compatible q p z y hy.symm
      have hT := T.lift.contMDiffOn.contMDiffAt (T.lift.open_source.mem_nhds T.source)
      have hloc := ((χ.smooth_lift q z).mul (u.contMDiff.contMDiffAt.comp z hT))
      apply hloc.congr_of_eventuallyEq
      filter_upwards [T.lift.open_source.mem_nhds T.source] with b hb
      change χ ((A.chart q).project b) * v ((A.chart q).project b) =
        χ ((A.chart q).project b) * u (T.lift b)
      exact congrArg (χ ((A.chart q).project b) * ·)
        ((congrArg v (T.over_base b hb).symm).trans (hpull _))
    · have hz : (A.chart q).project z ∉ tsupport χ := fun h => hx (hsub h)
      apply (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(A.chart q).continuous_project.continuousAt.eventually
        (notMem_tsupport_iff_eventuallyEq.mp hz)] with b hb
      change χ ((A.chart q).project b) * v ((A.chart q).project b) = 0
      rw [show χ ((A.chart q).project b) = 0 from hb, zero_mul]
  refine ⟨⟨w, hs⟩, hK.mul_right, ?_, ?_⟩
  · intro x
    exact mul_nonneg (hχ x).1 (show 0 ≤ v x by
      dsimp only [v]
      split
      · exact hu _
      · exact le_rfl)
  · have hh : ∀ᶠ z in 𝓝 c.origin, χ (c.project z) = 1 :=
      (c.eventually_project_iff c.origin (fun y => χ y = 1)).mp
        (by rw [show c.project c.origin = p from A.center p]; exact hone)
    filter_upwards [hh] with z hz
    change χ (c.project z) * v (c.project z) = u z
    rw [hz, one_mul, hpull]

end BryantOrbifold
