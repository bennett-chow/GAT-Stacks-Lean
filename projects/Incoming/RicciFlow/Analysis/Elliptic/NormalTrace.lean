/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.FlatDual
import RicciFlow.Analysis.Elliptic.PoleContact
import RicciFlow.Analysis.Elliptic.FlatTrace

/-! # The rank-one trace from normal complex lines

The Ricci equation is used only in the direction dual to the flat
covector. At contact we sum the line tests before estimating the pole.
-/

open Filter InnerProductSpace Laplacian
open scoped InnerProductSpace

namespace Real

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Values in a pointwise isometric trivialization. The entries are the
restrictions of a holomorphic field to the coordinate lines in normal
coordinates. The final two conditions specify the traced pole bound
and the directional Ricci equation for the log squared metric lengths.
The Euclidean Laplacian on a disk is four times its Levi operator. -/
def HasNormalFlatLines (h B : ℝ) (w : X → H) (ψ : X → ℝ) (Q : X → ℝ) : Prop :=
  ∀ y, ∃ (n : ℕ) (γ : Fin n → ℂ → X) (v : Fin n → ℂ → H),
    (∀ i, γ i 0 = y ∧ v i 0 = w y ∧
      AnalyticAt ℂ (fun z => ⟪w (γ i z), v i z⟫_ℂ) 0 ∧
      ContDiffAt ℝ 2 (fun z => ‖v i z‖ ^ 2) 0 ∧ ContDiffAt ℝ 2 (ψ ∘ γ i) 0) ∧
    -(2 * B) ≤ ∑ i, Δ (ψ ∘ γ i) 0 ∧
    (∑ i, -(Δ (fun z => log (‖v i z‖ ^ 2)) 0)) = 2 * ((Q y / ‖w y‖ ^ 2 - 1) / h)

/-- An upper bound at the penalized contact point follows by adding the
inequalities on the complex lines. The pole controls the sum. -/
theorem HasNormalFlatLines.contact {h B δ : ℝ} {w : X → H} {ψ Q : X → ℝ} {y : X}
    (lines : HasNormalFlatLines h B w ψ Q) (hd : 0 < δ) (hw : w y ≠ 0)
    (hm : ∀ x, log (‖w x‖ ^ 2) + δ * ψ x ≤ log (‖w y‖ ^ 2) + δ * ψ y) :
    (Q y / ‖w y‖ ^ 2 - 1) / h ≤ δ * B := by
  obtain ⟨n, γ, v, data, pole, ric⟩ := lines y
  have key : 2 * ((Q y / ‖w y‖ ^ 2 - 1) / h) ≤ -(δ * ∑ i, Δ (ψ ∘ γ i) 0) := by
    rw [← ric, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hγ, hv, ha, hg, hp⟩ := data i
    exact Complex.laplacian_le_at_dual hw hγ hv ha hg hp hm
  linarith [mul_le_mul_of_nonneg_left pole hd.le]

variable [TopologicalSpace X]

/-- The two lower form bounds only need to be tested as inequalities of
quadratic values. The reference form and the old form can vary. -/
def HasFlatNodeData (h A ε c : ℝ) (w : X → H) : Prop :=
  (∀ y, w y ≠ 0) ∧ Continuous (fun y => ‖w y‖ ^ 2) ∧
  BddAbove (Set.range fun y => ‖w y‖ ^ 2) ∧
  ∃ (G H₀ : X → H → ℝ) (ψ : X → ℝ) (B : ℝ),
    (∀ y v, A * ‖⟪w y, v⟫_ℂ‖ ^ 2 - ε * H₀ y v ≤ G y v) ∧
    (∀ y v, c * H₀ y v ≤ ‖v‖ ^ 2) ∧ (∀ y, ψ y ≤ 0) ∧
    Continuous ψ ∧ Tendsto ψ (cocompact X) atBot ∧
    HasNormalFlatLines h B w ψ (fun y => G y (w y))

/-- Test both inequalities on the new metric dual. This supplies the
scalar trace hypotheses, including existence and the estimate at contact. -/
theorem HasFlatNodeData.trace_comparison [Nonempty X] {h A ε c : ℝ} {w : X → H}
    (data : HasFlatNodeData h A ε c w) :
    FlatTraceComparison h A ε c (fun y => ‖w y‖ ^ 2) := by
  obtain ⟨hw, hs, bd, G, H₀, ψ, B, old, ref, neg, hp, pole, lines⟩ := data
  have pos (x : X) : 0 < ‖w x‖ ^ 2 := pow_pos (norm_pos_iff.mpr (hw x)) _
  refine ⟨pos, fun y => G y (w y), fun y => H₀ y (w y),
    fun y => (G y (w y) / ‖w y‖ ^ 2 - 1) / h, ψ, B, neg, ?_,
    fun y => ref y (w y), fun _ => le_rfl, ?_⟩
  · intro y
    simpa only [Complex.norm_inner_self_sq] using old y (w y)
  · intro δ hd
    obtain ⟨y, hm⟩ := exists_log_pole_max hs pos bd hp pole hd
    exact ⟨y, lines.contact hd (hw y) hm, hm⟩

end Real
