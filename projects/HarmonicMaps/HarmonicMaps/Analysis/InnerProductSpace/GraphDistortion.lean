/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Length distortion from horizontal and normal estimates

A quadratic horizontal error together with small input/output normal components
gives quadratic relative length distortion. The statement applies to actual
secants or tangent vectors and uses the orthogonal norm, not a maximum product norm.
-/
namespace Submodule
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] (P : Submodule 𝕜 E) [P.HasOrthogonalProjection]

/-- Horizontal error `c` and normal slopes `ε, η` imply relative length error
at most `2c+c²+ε²+η²`. Thus a quadratic horizontal estimate yields a square gain. -/
theorem abs_norm_sub_norm_le_of_projection_bounds {u v : E} {c ε η : ℝ}
    (hc : 0 ≤ c)
    (hh : ‖P.starProjection (v - u)‖ ≤ c * ‖P.starProjection u‖)
    (hu : ‖Pᗮ.starProjection u‖ ≤ ε * ‖P.starProjection u‖)
    (hv : ‖Pᗮ.starProjection v‖ ≤ η * ‖P.starProjection u‖) :
    |‖v‖ - ‖u‖| ≤ (2 * c + c ^ 2 + ε ^ 2 + η ^ 2) * ‖u‖ := by
  let a := ‖P.starProjection u‖
  let b := ‖P.starProjection v‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hba : |b - a| ≤ c * a := by
    apply (abs_norm_sub_norm_le _ _).trans
    simpa only [map_sub] using hh
  have hbupper : b ≤ (1 + c) * a := by
    have h := (abs_le.mp hba).2
    dsimp only [a, b] at h ⊢
    nlinarith
  have habsq : |b ^ 2 - a ^ 2| ≤ (2 * c + c ^ 2) * a ^ 2 := by
    calc
      _ = |b - a| * (b + a) := by
        rw [show b ^ 2 - a ^ 2 = (b - a) * (b + a) by ring, abs_mul,
          abs_of_nonneg (add_nonneg hb ha)]
      _ ≤ (c * a) * ((1 + c) * a + a) := by gcongr
      _ = _ := by ring
  have hu2 : ‖Pᗮ.starProjection u‖ ^ 2 ≤ ε ^ 2 * a ^ 2 := by
    calc
      _ ≤ (ε * a) ^ 2 := by gcongr
      _ = _ := mul_pow _ _ _
  have hv2 : ‖Pᗮ.starProjection v‖ ^ 2 ≤ η ^ 2 * a ^ 2 := by
    calc
      _ ≤ (η * a) ^ 2 := by gcongr
      _ = _ := mul_pow _ _ _
  have hsq : |‖v‖ ^ 2 - ‖u‖ ^ 2| ≤
      (2 * c + c ^ 2 + ε ^ 2 + η ^ 2) * ‖u‖ ^ 2 := by
    calc
      _ = |(b ^ 2 - a ^ 2) + (‖Pᗮ.starProjection v‖ ^ 2 - ‖Pᗮ.starProjection u‖ ^ 2)| := by
        rw [norm_sq_eq_add_norm_sq_starProjection v P, norm_sq_eq_add_norm_sq_starProjection u P]
        congr 1
        dsimp only [a, b]
        ring
      _ ≤ |b ^ 2 - a ^ 2| + (‖Pᗮ.starProjection v‖ ^ 2 + ‖Pᗮ.starProjection u‖ ^ 2) := by
        apply (abs_add_le _ _).trans
        exact add_le_add le_rfl ((abs_sub _ _).trans_eq (by simp only [abs_sq]))
      _ ≤ (2 * c + c ^ 2) * a ^ 2 + (η ^ 2 * a ^ 2 + ε ^ 2 * a ^ 2) :=
        add_le_add habsq (add_le_add hv2 hu2)
      _ = (2 * c + c ^ 2 + ε ^ 2 + η ^ 2) * a ^ 2 := by ring
      _ ≤ _ := by
        gcongr
        exact P.norm_starProjection_apply_le u
  by_cases hu0 : ‖u‖ = 0
  · have hv0 : ‖v‖ = 0 := by
      rw [hu0] at hsq
      norm_num at hsq
      simp [hsq]
    simp [hu0, hv0]
  · have hpos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
    have he : |‖v‖ ^ 2 - ‖u‖ ^ 2| = |‖v‖ - ‖u‖| * (‖v‖ + ‖u‖) := by
      rw [show ‖v‖ ^ 2 - ‖u‖ ^ 2 = (‖v‖ - ‖u‖) * (‖v‖ + ‖u‖) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hmul : |‖v‖ - ‖u‖| * ‖u‖ ≤
        ((2 * c + c ^ 2 + ε ^ 2 + η ^ 2) * ‖u‖) * ‖u‖ := by
      calc
        _ ≤ |‖v‖ - ‖u‖| * (‖v‖ + ‖u‖) := by gcongr; linarith [norm_nonneg v]
        _ ≤ _ := by
          rw [← he]
          convert hsq using 1
          ring
    exact (mul_le_mul_iff_left₀ hpos).mp hmul

end Submodule

noncomputable section
namespace Submodule
variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  (P : Submodule 𝕜 E) [P.HasOrthogonalProjection]

/-- An operator perturbation contributes additively to the quadratic length
error on the same input tangent vector. -/
theorem abs_norm_apply_sub_norm_le_of_projection_bounds
    (D D₀ : E →L[𝕜] E) {u : E} {c ε η e : ℝ}
    (hc : 0 ≤ c) (hD : ‖D - D₀‖ ≤ e)
    (hh : ‖P.starProjection (D₀ u - u)‖ ≤ c * ‖P.starProjection u‖)
    (hu : ‖Pᗮ.starProjection u‖ ≤ ε * ‖P.starProjection u‖)
    (hv : ‖Pᗮ.starProjection (D₀ u)‖ ≤ η * ‖P.starProjection u‖) :
    |‖D u‖ - ‖u‖| ≤ (2 * c + c ^ 2 + ε ^ 2 + η ^ 2 + e) * ‖u‖ := by
  have h₀ := P.abs_norm_sub_norm_le_of_projection_bounds hc hh hu hv
  have h₁ : |‖D u‖ - ‖D₀ u‖| ≤ e * ‖u‖ := by
    apply (abs_norm_sub_norm_le _ _).trans
    exact ((D - D₀).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hD (norm_nonneg u))
  calc
    _ ≤ |‖D u‖ - ‖D₀ u‖| + |‖D₀ u‖ - ‖u‖| := abs_sub_le _ _ _
    _ ≤ e * ‖u‖ + (2 * c + c ^ 2 + ε ^ 2 + η ^ 2) * ‖u‖ := add_le_add h₁ h₀
    _ = _ := by ring

end Submodule
end
