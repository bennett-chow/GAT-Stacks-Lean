/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Neck.AxialSubmersion
import DifferentialGeometry.Geometry.Neck.BufferedPatch
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Blending arclength labels on neck sections

The manifold derivative keeps the error due to the varying weight. In a
worked product-cylinder model every level crosses each axial line exactly once.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace RicciFlow.NeckHeightOverlap

section Patch

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- The directional derivative of the actual weighted height is positive under
the indicated derivative and mismatch bounds. -/
theorem blended_height_differential (p q χ : M → ℝ) (x : M) (X : TangentSpace I x)
    (hp : MDifferentiableAt I 𝓘(ℝ) p x) (hq : MDifferentiableAt I 𝓘(ℝ) q x)
    (hχ : MDifferentiableAt I 𝓘(ℝ) χ x) (hweight : χ x ∈ Icc (0 : ℝ) 1)
    {m B δ : ℝ} (hpX : m ≤ mvfderiv I p x X) (hqX : m ≤ mvfderiv I q x X)
    (hcut : |mvfderiv I χ x X| ≤ B) (hclose : |q x - p x| ≤ δ)
    (hsmall : B * δ < m) :
    let f := fun y ↦ (1 - χ y) * p y + χ y * q y
    mvfderiv I f x X =
      (1 - χ x) * mvfderiv I p x X + χ x * mvfderiv I q x X +
        (q x - p x) * mvfderiv I χ x X ∧ 0 < mvfderiv I f x X := by
  have hleft : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ 1 - χ y) x :=
    mdifferentiableAt_const.sub hχ
  have hcalc : mvfderiv I (fun y ↦ (1 - χ y) * p y + χ y * q y) x X =
      (1 - χ x) * mvfderiv I p x X + χ x * mvfderiv I q x X +
        (q x - p x) * mvfderiv I χ x X := by
    have hL : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ (1 - χ y) * p y) x := hleft.mul hp
    have hR : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ χ y * q y) x := hχ.mul hq
    rw [mvfderiv_fun_add hL hR, mvfderiv_fun_mul hleft hp,
      mvfderiv_fun_mul hχ hq, mvfderiv_fun_sub mdifferentiableAt_const hχ, mvfderiv_const]
    simp only [add_apply, smul_apply,
      sub_apply, zero_apply, smul_eq_mul]
    ring
  refine ⟨hcalc, ?_⟩
  rw [hcalc]
  have herr : |(q x - p x) * mvfderiv I χ x X| ≤ B * δ := by
    rw [abs_mul, mul_comm B]
    exact mul_le_mul hclose hcut (abs_nonneg _) ((abs_nonneg _).trans hclose)
  have hfirst := mul_le_mul_of_nonneg_left hpX (sub_nonneg.mpr hweight.2)
  have hsecond := mul_le_mul_of_nonneg_left hqX hweight.1
  linarith [neg_le_of_abs_le herr]

end Patch

/-- The smooth transition used in the drawn, globally defined model. -/
def chartWeight (z : ℝ) : ℝ := 1 / 2 + Real.arctan z / Real.pi

/-- The three-dimensional product height restricted to the axial line through
a spherical point with first Cartesian coordinate u. -/
def exampleHeight (u z : ℝ) : ℝ := z + (u / 2) * chartWeight z

private theorem chartWeight_mem (z : ℝ) : chartWeight z ∈ Icc (0 : ℝ) 1 := by
  unfold chartWeight
  have hlo : -(1 / 2 : ℝ) < Real.arctan z / Real.pi :=
    (lt_div_iff₀ Real.pi_pos).mpr (by linarith [Real.neg_pi_div_two_lt_arctan z])
  have hhi : Real.arctan z / Real.pi < 1 / 2 :=
    (div_lt_iff₀ Real.pi_pos).mpr (by linarith [Real.arctan_lt_pi_div_two z])
  constructor <;> linarith

/-- The model derivative is the stated arctangent expression and is greater
than three quarters at every physical sphere coordinate. -/
theorem example_height_derivative {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) (z : ℝ) :
    HasDerivAt (exampleHeight u) (1 + u / (2 * Real.pi * (1 + z ^ 2))) z ∧
      3 / 4 < 1 + u / (2 * Real.pi * (1 + z ^ 2)) := by
  have hden : 0 < 1 + z ^ 2 := by positivity
  have hd : HasDerivAt chartWeight ((1 / (1 + z ^ 2)) / Real.pi) z := by
    unfold chartWeight
    simpa only [zero_add] using
      (hasDerivAt_const z (1 / 2 : ℝ)).fun_add ((Real.hasDerivAt_arctan z).div_const Real.pi)
  constructor
  · unfold exampleHeight
    have hsum := (hasDerivAt_id z).fun_add (hd.const_mul (u / 2))
    convert hsum using 1
    · rfl
    · field_simp
  · have hπ := Real.pi_gt_three
    have hb : 4 < 2 * Real.pi * (1 + z ^ 2) := by
      nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg z)]
    have hl : -(1 / 4 : ℝ) < u / (2 * Real.pi * (1 + z ^ 2)) :=
      (lt_div_iff₀ (by positivity)).mpr (by linarith [hu.1])
    linarith

/-- Every level in the diagram meets every axial line over the sphere once.
The real input u is the first coordinate of the sphere point. -/
theorem example_level_unique {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) (s : ℝ) :
    ∃! z : ℝ, exampleHeight u z = s := by
  have hd := fun z ↦ (example_height_derivative hu z).1
  have hmono : StrictMono (exampleHeight u) := strictMono_of_deriv_pos fun z ↦ by
    rw [(hd z).deriv]
    linarith [(example_height_derivative hu z).2]
  have hband (z : ℝ) : |exampleHeight u z - z| ≤ 1 / 2 := by
    have hw := chartWeight_mem z
    have hu' : |u| ≤ 1 := abs_le.mpr hu
    unfold exampleHeight
    rw [add_sub_cancel_left, abs_mul, abs_div, abs_of_nonneg hw.1,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [mul_le_mul_of_nonneg_left hw.2 (div_nonneg (abs_nonneg u) (by norm_num : (0:ℝ) ≤ 2))]
  have hl := (abs_le.mp (hband (s - 1))).2
  have hr := (abs_le.mp (hband (s + 1))).1
  have hcont : Continuous (exampleHeight u) := continuous_iff_continuousAt.mpr fun z ↦
    (hd z).continuousAt
  obtain ⟨z, _, hz⟩ := intermediate_value_Icc (a := s - 1) (b := s + 1) (by linarith)
    hcont.continuousOn (show s ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
  exact ⟨z, hz, fun w hw ↦ hmono.injective (hw.trans hz.symm)⟩

end RicciFlow.NeckHeightOverlap

end
