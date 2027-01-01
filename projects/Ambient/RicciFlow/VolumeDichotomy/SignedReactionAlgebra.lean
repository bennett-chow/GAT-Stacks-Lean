import RicciFlow.VolumeDichotomy.Proposed
import Mathlib.Tactic

/-! # The finite-dimensional reaction calculations in §4

The formulas concern the algebraic parts of (signed-eigen) and (signed-core).
The geometric differential inequalities and their radial errors are separate inputs. -/
noncomputable section
namespace RicciFlow.VolumeDichotomy

/-- The four scalar reactions after substituting b = u+z and c = z-u, at scalar 2(w+b). -/
theorem signed_eigen_reactions (u z w : ℝ) :
    let b := u + z
    let c := z - u
    let reaction := fun a v t : ℝ => 2 * (a^2 + v*t) - 2*(w+b)*a
    reaction w u z = (b^2-c^2)/2-2*w*b ∧
      reaction u z w + reaction z u w = -b^2+c^2 ∧
      reaction z u w - reaction u z w = -4*w*c ∧
      reaction w u z + reaction u z w + reaction z u w = -2*w*b-(b^2-c^2)/2 := by
  dsimp
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Smoothing the lower eigenvalue gap introduces at most ε in the linear reaction.
The estimate includes a repeated lower eigenvalue. -/
theorem regularized_gap_reaction_error (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let r := Real.sqrt (c^2 + ε^2)
    0 ≤ r - c^2 / r ∧ r - c^2 / r ≤ ε := by
  intro r
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr₂ : r ^ 2 = c^2 + ε^2 := Real.sq_sqrt (by positivity)
  have he : ε ≤ r := by nlinarith [sq_nonneg c]
  have hid : r - c^2/r = ε^2/r := by
    field_simp
    nlinarith
  rw [hid]
  exact ⟨by positivity, (div_le_iff₀ hr).mpr (by nlinarith [mul_le_mul_of_nonneg_left he hε.le])⟩

/-- Substitution of the three eigenvalue reaction rows into the homogeneous chain rule
for φ = w − (N+2w)b + A b²/w + αc, including the negative gradient square. -/
theorem signed_core_reaction (w b c K N A α mixed Y₂ : ℝ) (hw : w ≠ 0) :
    let qW := (b^2-c^2)/2-2*w*b-2*K
    let qB := -b^2+c^2+2*K
    let qC := -4*w*c+2*K
    qW-N*qB-2*(w*qB+b*qW-(1-2*(w+b))*w*b-2*mixed) +
      A*(2*(b/w)*qB-(b/w)^2*qW-2/w*Y₂)+α*qC =
      -4*w^2*b+(N+1/2+2*w-b)*(b^2-c^2)-4*α*w*c +
      A*(2*(b/w)*c^2-(b/w)^2*(b^2-c^2)/2) +
      (-2-4*w+4*b-2*N+2*α+A*(4*b/w+2*(b/w)^2))*K + 4*mixed-(2*A/w)*Y₂ := by
  dsimp
  field_simp
  ring

/-- The part left after the axial weight is removed is exactly the negative b² term. -/
theorem axial_weight_reaction_split (w b k : ℝ) :
    -4*w^2*b = -(4*w^2-k*b/w)*b-k*b^2/w := by ring

/-- The horizontal derivative terms cancel up to a coefficient controlled by |b|/w. -/
theorem horizontal_mixed_residual_bound {w b : ℝ} (hw : 0 < w) (hb : |b| ≤ w) :
    |4-4*w/(w-b/2)| ≤ 4*|b|/w := by
  have hden : 0 < w-b/2 := by linarith [(abs_le.mp hb).2]
  have h : 4-4*w/(w-b/2) = -(2*b)/(w-b/2) := by
    rw [sub_div' hden.ne']
    congr 1
    ring
  rw [h, abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2), abs_of_pos hden]
  apply (div_le_div_iff₀ hden hw).2
  nlinarith [mul_nonneg (abs_nonneg b) (sub_nonneg.mpr (abs_le.mp hb).2)]

/-- The b²/w term controls precisely the squared norm of db − (b/w)dw. -/
theorem quotient_second_differential {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (db dw : E) {w : ℝ} (hw : w ≠ 0) (b : ℝ) :
    2/w * ‖db‖^2 - 4*b/w^2 * inner ℝ db dw + 2*b^2/w^3 * ‖dw‖^2 =
      2/w * ‖db-(b/w) • dw‖^2 := by
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

end RicciFlow.VolumeDichotomy
