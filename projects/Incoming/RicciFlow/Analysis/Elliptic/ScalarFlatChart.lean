/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.NormalDiskNode
import RicciFlow.Analysis.Elliptic.NormalTrace

/-! # A flat trace estimate from the scalar equation on normal charts

Take the first axis in the direction of the dual. In normal coordinates
the squared length of the constant extension equals S times a diagonal
entry throughout the chart. All directions of the pole bound use the
same ambient comparison as the metric lower bound.
-/

open Filter InnerProductSpace Laplacian
open scoped InnerProductSpace Topology ContDiff

namespace Real

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Ambient domination of the flat form and the new metric lower bound
give a preliminary bound on the dual without using a maximum principle. -/
theorem flat_dual_bddAbove {w : X → H} {T : X → H → ℝ} {K c : ℝ}
    (hw : ∀ x, w x ≠ 0) (hc : 0 < c) (hk : 0 ≤ K)
    (bound : ∀ x e, ‖⟪w x, e⟫_ℂ‖ ^ 2 ≤ K * T x e)
    (lower : ∀ x e, c * T x e ≤ ‖e‖ ^ 2) :
    BddAbove (Set.range fun x => ‖w x‖ ^ 2) := by
  refine ⟨K / c, ?_⟩
  rintro _ ⟨x, rfl⟩
  have h := bound x (w x)
  rw [Complex.norm_inner_self_sq] at h
  apply (le_div_iff₀ hc).mpr
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr (hw x)) 2)
  linarith [mul_le_mul_of_nonneg_left h hc.le, mul_le_mul_of_nonneg_left (lower x (w x)) hk]

omit [InnerProductSpace ℂ H] in
/-- The traced pole error is controlled by the dimension, a lower
bound on the pole Hessian, and the comparison of the two metrics. -/
theorem flat_pole_trace {n : ℕ} {T : H → ℝ} {c D : ℝ} {p : Fin n → ℝ}
    (hc : 0 < c) (hd : 0 ≤ D) (lower : ∀ e, c * T e ≤ ‖e‖ ^ 2)
    (bound : ∀ i, ∃ e, ‖e‖ ^ 2 = 1 ∧ -(4 * D) * T e ≤ p i) :
    -(2 * (2 * n * D / c)) ≤ ∑ i, p i := by
  have le (i : Fin n) : -(4 * D) / c ≤ p i := by
    obtain ⟨e, he, he'⟩ := bound i
    refine le_trans ((div_le_iff₀ hc).mpr ?_) he'
    have h := mul_le_mul_of_nonneg_left ((lower e).trans_eq he) hd
    linarith
  calc
    _ = ∑ _ : Fin n, -(4 * D) / c := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => le i

/-- Scalar normal coordinate data at each center. The two axis vectors
u and v represent the real and imaginary directions of each coordinate.
The same matrix occurs in the potential, determinant and length equations.
The function A is a quarter of the old local potential. -/
def HasScalarFlatCharts (n : ℕ) (h D : ℝ) (w : X → H) (ψ Q : X → ℝ)
    (T : X → H → ℝ) : Prop :=
  ∀ y, ∃ (k : Fin n) (γ : Fin n → ℂ → X) (V : Fin n → ℂ → H)
      (u v : Fin n → Fin n → ℂ) (G : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
      (F A : (Fin n → ℂ) → ℝ),
    Matrix.IsNormalPotential G F u v ∧ ContDiff ℝ ∞ A ∧
    Q y = ‖w y‖ ^ 2 * planeLaplacian (u k) (v k) A 0 ∧
    ((fun x => log (G x).det.re) =ᶠ[𝓝 0] fun x => (2 / h) * (F x - A x)) ∧
    (∀ i, γ i 0 = y ∧ V i 0 = w y ∧ AnalyticAt ℂ (fun z => ⟪w (γ i z), V i z⟫_ℂ) 0 ∧
      ContDiffAt ℝ 2 (fun z => ‖V i z‖ ^ 2) 0 ∧ ContDiffAt ℝ 2 (ψ ∘ γ i) 0) ∧
    (∀ i, ∃ e, ‖e‖ ^ 2 = 1 ∧ -(4 * D) * T y e ≤ Δ (ψ ∘ γ i) 0) ∧
    (∀ i, (fun t : ℝ => ‖V i (t • (1 : ℂ))‖ ^ 2) =ᶠ[𝓝 0]
      fun t => ‖w y‖ ^ 2 * (G (t • u i) k k).re) ∧
    (∀ i, (fun t : ℝ => ‖V i (t • Complex.I)‖ ^ 2) =ᶠ[𝓝 0]
      fun t => ‖w y‖ ^ 2 * (G (t • v i) k k).re)

/-- Supply the normal disk hypotheses by differentiating a scalar
equation and testing the reference bound on the unit axes. -/
theorem HasScalarFlatCharts.normal_lines {n : ℕ} {h D c : ℝ} {w : X → H} {ψ Q : X → ℝ}
    {T : X → H → ℝ} (data : HasScalarFlatCharts n h D w ψ Q T)
    (hw : ∀ x, w x ≠ 0) (hc : 0 < c) (hd : 0 ≤ D) (lower : ∀ x e, c * T x e ≤ ‖e‖ ^ 2) :
    HasNormalFlatLines h (2 * n * D / c) w ψ Q := by
  intro y
  obtain ⟨k, γ, V, u, v, G, F, A, normal, ha, old, eq, lines, bound, h₁, h₂⟩ := data y
  refine ⟨n, γ, V, lines, flat_pole_trace hc hd (lower y) bound, ?_⟩
  exact normal.directional_ricci (d := fun i z => ‖V i z‖ ^ 2) k
    (pow_pos (norm_pos_iff.mpr (hw y)) _) ha old eq (fun i => (lines i).2.2.2.1) h₁ h₂

end Real
