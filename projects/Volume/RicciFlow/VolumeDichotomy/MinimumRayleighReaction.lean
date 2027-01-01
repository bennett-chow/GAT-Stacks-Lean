import RicciFlow.VolumeDichotomy.CurvatureReaction
import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureReactionAlgebra

/-! Reaction signs for a normalized minimum Rayleigh value.
The pinned three-dimensional endomorphism is trace-normalized (twice sectional
curvature). Its reaction is `A² + adj(A)`; sectional normalization contributes
an additional positive factor two. Both give the same strict sign below. -/
noncomputable section
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open scoped InnerProductSpace BigOperators
namespace RicciFlow.VolumeDichotomy

/-- The scale-free reaction remains strictly positive before normalizing its
positive trace to one. Repeated lowest eigenvalues are allowed. -/
theorem minimumRayleigh_reaction_pos {a b c : ℝ}
    (hs : 0 < a + b + c) (hab : a ≤ b) (hac : a ≤ c) (ha : a < 0) :
    0 < a^2 + b*c - (a/(a+b+c))*((a^2+b*c)+(b^2+a*c)+(c^2+a*b)) := by
  let s := a+b+c
  have hs0 : s ≠ 0 := hs.ne'
  have hsum : a/s+b/s+c/s = 1 := by dsimp [s]; field_simp
  have hp := normalized_sectional_reaction_pos hsum
    ((div_le_div_iff_of_pos_right hs).mpr hab)
    ((div_le_div_iff_of_pos_right hs).mpr hac) (div_neg_of_neg_of_pos ha hs)
  have heq : a^2 + b*c - (a/s)*((a^2+b*c)+(b^2+a*c)+(c^2+a*b)) =
      s^2 * ((a/s)^2+(b/s)*(c/s) -
        (a/s)*(((a/s)^2+(b/s)*(c/s))+((b/s)^2+(a/s)*(c/s))+
          ((c/s)^2+(a/s)*(b/s)))) := by
    field_simp
  rw [heq]
  exact mul_pos (sq_pos_of_pos hs) hp

/-- The same strict sign in the actual intrinsic three-dimensional reaction
endomorphism. Eigenvalues use Mathlib's descending order. -/
theorem minimumRayleigh_intrinsic_reaction_pos
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = 3) (A : V →ₗ[ℝ] V) (hA : A.IsSymmetric)
    (hs : 0 < LinearMap.trace ℝ V A) (ha : hA.eigenvalues hdim 2 < 0)
    {v : V} (hv : A v = hA.eigenvalues hdim 2 • v) (hunit : ‖v‖ = 1) :
    0 < inner ℝ (curvatureOperatorReactionEndomorphism3 A v) v -
      (hA.eigenvalues hdim 2 / LinearMap.trace ℝ V A) *
        LinearMap.trace ℝ V (curvatureOperatorReactionEndomorphism3 A) := by
  have htrace := hA.trace_eq_sum_eigenvalues hdim
  simp only [Fin.sum_univ_three, RCLike.ofReal_real_eq_id, id_eq] at htrace
  have hp := minimumRayleigh_reaction_pos
    (a := hA.eigenvalues hdim 2) (b := hA.eigenvalues hdim 1)
    (c := hA.eigenvalues hdim 0) (by linarith)
    (hA.eigenvalues_antitone hdim (by decide : (1 : Fin 3) ≤ 2))
    (hA.eigenvalues_antitone hdim (by decide : (0 : Fin 3) ≤ 2)) ha
  rw [curvatureOperatorReactionEndomorphism3_apply_of_eigenvalues_last hdim A hA hv,
    real_inner_smul_left, real_inner_self_eq_norm_sq, hunit,
    trace_curvatureOperatorReactionEndomorphism3_eq_eigenvalues hdim A hA]
  rw [htrace]
  have hreverse : hA.eigenvalues hdim 0 + hA.eigenvalues hdim 1 + hA.eigenvalues hdim 2 =
      hA.eigenvalues hdim 2 + hA.eigenvalues hdim 1 + hA.eigenvalues hdim 0 := by ring
  rw [hreverse]
  convert hp using 1
  ring

end RicciFlow.VolumeDichotomy
