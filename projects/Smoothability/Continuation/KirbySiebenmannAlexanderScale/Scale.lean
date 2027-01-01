import Smoothability.Topology.HomeomorphismFamilyCompactOpen
import Mathlib.Analysis.Normed.Module.Basic

/-! Uniform displacement controls radial rescaling of original parameter families at scale zero. -/
noncomputable section
open Filter Topology
namespace Smoothability.AlexanderScale
universe u v
variable {P : Type u} {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Continuous extension of t g(p,x/t) at t = 0 by the identity fiber map. -/
def scaled (g : P → F → F) (p : P) (t : ℝ) (x : F) : F :=
  x + t • (g p (t⁻¹ • x) - t⁻¹ • x)

theorem scaled_zero (g : P → F → F) (p : P) (x : F) : scaled g p 0 x = x := by simp [scaled]

theorem scaled_one (g : P → F → F) (p : P) (x : F) : scaled g p 1 x = g p x := by
  simp [scaled]

theorem scaled_of_ne {t : ℝ} (ht : t ≠ 0) (g : P → F → F) (p : P) (x : F) :
    scaled g p t x = t • g p (t⁻¹ • x) := by
  rw [scaled, smul_sub, smul_inv_smul₀ ht]
  abel

/-- The scaled displacement is at most |t| times the original uniform bound. -/
theorem scaled_displacement (g : P → F → F) {C : ℝ} (hg : ∀ p x, ‖g p x - x‖ ≤ C)
    (p : P) (t : ℝ) (x : F) : ‖scaled g p t x - x‖ ≤ ‖t‖ * C := by
  rw [scaled, add_sub_cancel_left, norm_smul]
  exact mul_le_mul_of_nonneg_left (hg _ _) (norm_nonneg t)

variable [TopologicalSpace P]

/-- Joint continuity through collapsing scale. The parameter p may vary arbitrarily. -/
theorem continuous_scaled (g : P → F → F) (hc : Continuous (Function.uncurry g)) {C : ℝ}
    (hg : ∀ p x, ‖g p x - x‖ ≤ C) :
    Continuous fun z : (P × ℝ) × F => scaled g z.1.1 z.1.2 z.2 := by
  rw [continuous_iff_continuousAt]
  intro a
  have ht : ContinuousAt (fun z : (P × ℝ) × F => z.1.2) a := by fun_prop
  have hx : ContinuousAt (fun z : (P × ℝ) × F => z.2) a := by fun_prop
  by_cases hz : a.1.2 = 0
  · have hc' : Tendsto (fun z : (P × ℝ) × F => ‖z.1.2‖ * C) (𝓝 a) (𝓝 0) := by
      simpa only [hz, norm_zero, zero_mul] using (ht.norm.mul_const C).tendsto
    have h := squeeze_zero_norm
      (fun z : (P × ℝ) × F => scaled_displacement g hg z.1.1 z.1.2 z.2) hc'
    have h' := h.add hx.tendsto
    simpa only [ContinuousAt, hz, scaled_zero, sub_add_cancel, zero_add] using h'
  · have hin : ContinuousAt (fun z : (P × ℝ) × F => z.1.2⁻¹ • z.2) a :=
      (ht.inv₀ hz).smul hx
    have hp : ContinuousAt (fun z : (P × ℝ) × F => z.1.1) a := by fun_prop
    exact hx.add (ht.smul ((hc.continuousAt.comp (hp.prodMk hin)).sub hin))

end Smoothability.AlexanderScale
