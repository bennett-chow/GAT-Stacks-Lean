import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Scalar and integral steps in the surface proofs. Geometric hypotheses are explicit. -/
noncomputable section
open Real Set
open scoped Real
namespace SurfaceTurns

/-- The positive quarter-turn component of the covariant derivative of a unit tangent.
The connection coefficient along the curve is w. -/
theorem tangentTurn {θ : ℝ → ℝ} {s v : ℝ} (h : HasDerivAt θ v s) (w : ℝ) :
    -sin (θ s) * (deriv (fun t => cos (θ t)) s - w * sin (θ s)) +
      cos (θ s) * (deriv (fun t => sin (θ t)) s + w * cos (θ s)) = v + w := by
  rw [h.cos.deriv, h.sin.deriv]
  linear_combination (v + w) * Real.sin_sq_add_cos_sq (θ s)

/-- Changing the frame by a smooth angle changes both summands. -/
theorem rotateFrame {θ φ : ℝ → ℝ} {s v a : ℝ} (ht : HasDerivAt θ v s)
    (hp : HasDerivAt φ a s) (w : ℝ) :
    deriv (θ - φ) s + (w + deriv φ s) = deriv θ s + w := by
  rw [(ht.sub hp).deriv, hp.deriv, ht.deriv]
  ring

/-- Add back the disks around isolated zeros. The local change of angle is measured in turns.
Stokes on the complement and the winding number identities on the disks are inputs. -/
theorem fillDisks {ι : Type*} (s : Finset ι) (flux mass : ι → ℝ) (index : ι → ℤ)
    (χ : ℤ) (outside boundary : ℝ)
    (stokes : outside + boundary = ∑ i ∈ s, flux i)
    (localFrame : ∀ i ∈ s, flux i = 2 * Real.pi * (index i : ℝ) - mass i)
    (hopf : ∑ i ∈ s, index i = χ) :
    (outside + ∑ i ∈ s, mass i) + boundary = 2 * Real.pi * (χ : ℝ) := by
  rw [Finset.sum_congr rfl localFrame, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Int.cast_sum, hopf] at stokes
  linarith

/-- The rounded arcs have vanishing connection error. -/
theorem corners {ι : Type*} (s : Finset ι) (β : ι → ℝ) (mass sides χ : ℝ)
    (rounding : ∀ ε : ℝ, 0 < ε →
      ∃ k l : ℝ, ∃ a : ι → ℝ, k + l + ∑ i ∈ s, a i = 2 * Real.pi * χ ∧
        |k - mass| ≤ ε ∧ |l - sides| ≤ ε ∧ ∀ i ∈ s, |a i - (Real.pi - β i)| ≤ ε) :
    mass + sides + ∑ i ∈ s, (Real.pi - β i) = 2 * Real.pi * χ := by
  let d := mass + sides + ∑ i ∈ s, (Real.pi - β i) - 2 * Real.pi * χ
  by_contra bad
  have hd : 0 < |d| := abs_pos.mpr (sub_ne_zero.mpr bad)
  let ε := |d| / (3 + (s.card : ℝ))
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨k,l,a,h,hk,hl,ha⟩ := rounding ε he
  have hu := Finset.sum_le_sum fun i hi => (abs_le.mp (ha i hi)).2
  have hv := Finset.sum_le_sum fun i hi => (abs_le.mp (ha i hi)).1
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_neg] at hu hv
  have heq : |d| = ε * (3 + (s.card : ℝ)) := (div_mul_cancel₀ _ (by positivity)).symm
  have hlt : |d| < ε * (3 + (s.card : ℝ)) := by
    apply abs_lt.mpr
    unfold d
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    obtain ⟨h₁,h₂⟩ := abs_le.mp hk
    obtain ⟨h₃,h₄⟩ := abs_le.mp hl
    constructor <;> linarith
  exact (lt_irrefl _ (hlt.trans_eq heq.symm))

/-- The error in the convex exhaustion can tend to zero with the enclosed disk fixed. -/
theorem convexExhaustion {m C : ℝ} (hc : 0 ≤ C)
    (barrier : ∀ ε : ℝ, 0 < ε → ∃ k b : ℝ, m ≤ k ∧
      k + b = 2 * Real.pi ∧ -(C * ε) ≤ b) : m ≤ 2 * Real.pi := by
  by_contra! bad
  let ε := (m - 2 * Real.pi) / (C + 1)
  have hp : 0 < ε := div_pos (sub_pos.mpr bad) (by positivity)
  obtain ⟨k,b,hk,h,hb⟩ := barrier ε hp
  have e : ε * (C + 1) = m - 2 * Real.pi := div_mul_cancel₀ _ (by positivity)
  nlinarith

end SurfaceTurns
