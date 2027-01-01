/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.RadialOrigin
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype

/-! # Independence of radial geometry from auxiliary profile extensions

Only the nonnegative squared radii attained by the domain matter. At the origin
the rank-one term vanishes, so negative-radius extension jets need not agree.
-/

noncomputable section
open Set
open scoped Manifold ContDiff InnerProductSpace
namespace DifferentialGeometry.Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual Gram value depends only on the profile value at the squared
radius, including the origin, where the two normalized Gram forms agree. -/
theorem radialOriginBilinearField_congr {A C : ℝ → ℝ}
    (hA : A 0 = 1) (hC : C 0 = 1) (x : E) (hx : A (‖x‖ ^ 2) = C (‖x‖ ^ 2)) :
    radialOriginBilinearField A x = radialOriginBilinearField C x := by
  by_cases hz : x = 0
  · subst x
    rw [radialOriginBilinearField_zero hA, radialOriginBilinearField_zero hC]
  · have hs : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
    have hQ : radialOriginQuotient A (‖x‖ ^ 2) = radialOriginQuotient C (‖x‖ ^ 2) := by
      apply mul_left_cancel₀ hs
      rw [mul_radialOriginQuotient hA, mul_radialOriginQuotient hC, hx]
    ext u v
    simp only [radialOriginBilinearField_apply, hx, hQ]

variable [FiniteDimensional ℝ E]

/-- Two globally admissible extensions give the same actual metric on a ball
when their original values agree only at its nonnegative squared radii. -/
theorem radialOriginMetric_restrictOpen_eq_of_eqOn
    (A C : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (hC : ContDiff ℝ ∞ C)
    (hA0 : A 0 = 1) (hC0 : C 0 = 1)
    (hneA : ∀ s : ℝ, 0 ≤ s → A s ≠ 0) (hneC : ∀ s : ℝ, 0 ≤ s → C s ≠ 0)
    (R : ℝ) (hR : 0 < R) (hAC : EqOn A C (Ico 0 (R ^ 2))) :
    let U : TopologicalSpace.Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    (radialOriginMetric A hA hA0 hneA).restrictOpen U =
      (radialOriginMetric C hC hC0 hneC).restrictOpen U := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  change E at v w
  have hx : ‖(x : E)‖ < R := by
    have hp := x.property
    change dist (x : E) 0 < R at hp
    simpa only [dist_zero_right] using hp
  have hs : ‖(x : E)‖ ^ 2 < R ^ 2 := (sq_lt_sq₀ (norm_nonneg _) hR.le).mpr hx
  have heq := radialOriginBilinearField_congr hA0 hC0 (x : E)
    (hAC ⟨sq_nonneg _, hs⟩)
  erw [SmoothRiemannianMetric.restrictOpen_inner, SmoothRiemannianMetric.restrictOpen_inner,
    radialOriginMetric_inner, radialOriginMetric_inner, heq]

end DifferentialGeometry.Geometry.Riemannian
namespace DifferentialGeometry.Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual restricted potential is also independent of all unused values
of its global extension. Equality includes its unrestricted additive constant. -/
theorem radialOriginPotential_restrictOpen_eq_of_eqOn
    (B D : ℝ → ℝ) (hB : ContDiff ℝ ∞ B) (hD : ContDiff ℝ ∞ D)
    (R : ℝ) (hR : 0 < R) (hBD : EqOn B D (Ico 0 (R ^ 2))) :
    let U : TopologicalSpace.Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    (radialOriginPotential B hB : C^∞⟮𝓘(ℝ, E), E; ℝ⟯).comp
        ⟨Subtype.val, contMDiff_subtype_val (I := 𝓘(ℝ, E)) (U := U)⟩ =
      (radialOriginPotential D hD).comp
        ⟨Subtype.val, contMDiff_subtype_val (I := 𝓘(ℝ, E)) (U := U)⟩ := by
  ext x
  have hx : ‖(x : E)‖ < R := by
    have hp := x.property
    change dist (x : E) 0 < R at hp
    simpa only [dist_zero_right] using hp
  have hs : ‖(x : E)‖ ^ 2 < R ^ 2 := (sq_lt_sq₀ (norm_nonneg _) hR.le).mpr hx
  exact hBD ⟨sq_nonneg _, hs⟩

end DifferentialGeometry.Geometry
