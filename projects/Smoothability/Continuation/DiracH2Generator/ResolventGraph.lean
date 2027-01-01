import Continuation.DiracHeat.Analysis.HilbertDiagonal
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic

/-! The original resolvent coefficient law characterizes its shifted graph. -/
noncomputable section
namespace HilbertBasis
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A symmetric resolvent with these actual basis vectors has these coefficients on every input. -/
theorem shiftedResolvent_repr (b : HilbertBasis ι ℂ H) (rate : ι → ℝ)
    (R : H →L[ℂ] H) (hR : R.IsSymmetric)
    (hb : ∀ j, R (b j) = ((rate j + 1 : ℝ) : ℂ)⁻¹ • b j) (u : H) (j : ι) :
    b.repr (R u) j = ((rate j + 1 : ℝ) : ℂ)⁻¹ * b.repr u j := by
  simp only [b.repr_apply_apply]
  calc
    _ = inner ℂ (R (b j)) u := (hR (b j) u).symm
    _ = _ := by rw [hb, inner_smul_left]; simp

/-- The unchanged resolvent's shifted inverse equation is exactly the original spectral graph. -/
theorem shiftedResolvent_eq_iff_repr_graph (b : HilbertBasis ι ℂ H) (rate : ι → ℝ)
    (hr : ∀ j, 0 ≤ rate j) (R : H →L[ℂ] H) (hR : R.IsSymmetric)
    (hb : ∀ j, R (b j) = ((rate j + 1 : ℝ) : ℂ)⁻¹ • b j) (u w : H) :
    R (u + w) = u ↔ ∀ j, b.repr w j = (rate j : ℂ) * b.repr u j := by
  have hc (j : ι) : ((rate j + 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith [hr j]))
  constructor
  · intro he j
    have h := congrArg (fun z : H => b.repr z j) he
    rw [shiftedResolvent_repr b rate R hR hb, map_add] at h
    change ((rate j + 1 : ℝ) : ℂ)⁻¹ * (b.repr u j + b.repr w j) = b.repr u j at h
    have h' := (inv_mul_eq_iff_eq_mul₀ (hc j)).mp h
    push_cast at h'
    linear_combination h'
  · intro he
    apply b.repr.injective
    ext j
    rw [shiftedResolvent_repr b rate R hR hb, map_add]
    change ((rate j + 1 : ℝ) : ℂ)⁻¹ * (b.repr u j + b.repr w j) = b.repr u j
    apply (inv_mul_eq_iff_eq_mul₀ (hc j)).mpr
    rw [he j]
    push_cast
    ring
end HilbertBasis
