/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashSupportRowPrimeChart
import RicciFlow.Bamler.Structure.NoncollapsedPoleParabolicMass
import RicciFlow.Bamler.MetricFlow.RicciFlowParabolicMass

/-! # Row estimates for `Lem_nu_Pstar_bound` on restriction-branch rows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_nu_Pstar_bound` (l.4668–4673), the
row step: on a restriction-branch row `NashSupportRow'` the distinguished measures are the
conjugate heat kernels `ν_{p, top; τ}` of the pole, so the proved pole estimate
`support_probability_parabolicNeighborhood_le_of_ricciFlowOn` (Bamler I, `HKPstarVolBound` with
the Gaussian upper bound) bounds the `P*`-mass by `C r^n`.

* `poleNashLoss_le`: the loss of `pointedNashEntropy_ge_of_noncollapsed_on` is bounded uniformly
  over pole times `top ≤ T`.
* `NashSupportRow'.probability_parabolicNeighborhood_le_of_eq`: the row `P*`-mass bound, for any
  pair equal to the restricted support pair of the row.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open scoped Topology ENNReal NNReal Manifold
universe u uE
namespace RicciFlow.Bamler.Structure

/-- The uniform Nash loss bound for pole times `top ≤ T`. -/
def poleNashLossBound (n : ℕ) (α t T τ₀ : ℝ) : ℝ :=
  (n : ℝ) / 2 * Real.log (max 1 ((T - t) / τ₀ * (1 + (T - t) / (t - α))))

/-- **The pole Nash loss is bounded uniformly in the pole time** `top ∈ [t, T]`. -/
theorem poleNashLoss_le {n : ℕ} (hn : 0 < n) {α t top T τ₀ : ℝ} (hαt : α < t) (htop : t ≤ top)
    (hT : top ≤ T) (hτ₀ : 0 < τ₀) :
    poleNashLoss n α t top τ₀ ≤ poleNashLossBound n α t T τ₀ := by
  have hta : 0 < t - α := by linarith
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc : 2 * (-(n : ℝ) / (2 * (t - α))) / (n : ℝ) = -1 / (t - α) := by
    field_simp
  have hf : 1 - 2 * (-(n : ℝ) / (2 * (t - α))) / (n : ℝ) * (top - t - τ₀) ≤
      1 + (T - t) / (t - α) := by
    rw [hc]
    have : (top - t - τ₀) / (t - α) ≤ (T - t) / (t - α) :=
      div_le_div_of_nonneg_right (by linarith) hta.le
    have h2 : -1 / (t - α) * (top - t - τ₀) = -((top - t - τ₀) / (t - α)) := by ring
    linarith
  have hp0 : 0 ≤ (top - t) / τ₀ := div_nonneg (by linarith) hτ₀.le
  have hp : (top - t) / τ₀ ≤ (T - t) / τ₀ := div_le_div_of_nonneg_right (by linarith) hτ₀.le
  have hF : 0 ≤ 1 + (T - t) / (t - α) := by
    have : 0 ≤ (T - t) / (t - α) := div_nonneg (by linarith) hta.le
    linarith
  have hprod : (top - t) / τ₀ * (1 - 2 * (-(n : ℝ) / (2 * (t - α))) / (n : ℝ) *
      (top - t - τ₀)) ≤ (T - t) / τ₀ * (1 + (T - t) / (t - α)) := by
    rcases le_or_gt (1 - 2 * (-(n : ℝ) / (2 * (t - α))) / (n : ℝ) * (top - t - τ₀)) 0 with
      h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos hp0 h).trans (mul_nonneg (hp0.trans hp) hF)
    · exact mul_le_mul hp hf h.le (hp0.trans hp)
  unfold poleNashLoss poleNashLossBound
  have hlog := Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
    (max_le_max (le_refl (1 : ℝ)) hprod)
  exact mul_le_mul_of_nonneg_left hlog (by positivity)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

namespace NashSupportRow'

variable {τ₀ Y₀ : ℝ} {I : Set ℝ} {P : MetricFlowPair.{u} I}

/-- **The row form of `Lem_nu_Pstar_bound` on a restriction-branch row.** For a pair `P'` equal
to the restricted support pair of the row, a past time `a` of the row, a band `[u, v]` with
`top - u ≤ L`, `m ≤ top - v`, and a Nash lower bound `𝒩_{p, top}(top - u) ≥ -Y` at the pole,
the distinguished measure at every `τ ∈ [u, v]` gives every `P*(q; A r, T₋ r², T₊ r²)` with
`a ≤ t(q) - (T₋ + α) r²` mass at most `C r^n`, `C` depending only on the constants. -/
theorem probability_parabolicNeighborhood_le_of_eq (ρ : NashSupportRow'.{u} E τ₀ Y₀ P)
    {P' : MetricFlowPair.{u} I} (hP' : P' = ρ.supportPair)
    {a u v Y L δ m α : ℝ} (A Tm Tp : ℝ≥0)
    (ha : a ∈ ρ.D) (huv : u ≤ v) (hδ : 0 < δ) (hbuffer : δ ≤ u - a) (hspan : ρ.top - u ≤ L)
    (hm : 0 < m) (hgap : m ≤ ρ.top - v) (hα : 0 < α)
    (hN : -Y ≤ pointedNashEntropy ρ.metric ρ.kernel u ρ.top ρ.pole)
    (q : P'.flow.SpaceTime) (r : ℝ≥0) (hr : 0 < r)
    (hpast : a ≤ (q.time : ℝ) - ((Tm : ℝ) + α) * (r : ℝ) ^ 2)
    (hb : (q.time : ℝ) - (Tm * r ^ 2 : ℝ≥0) ∈ P'.times)
    (τ : P'.times) (hτ : (τ : ℝ) ∈ Icc u v) :
    (P'.conjugate.probability τ : Measure (P'.flow.Slice τ))
      {y | (⟨τ, y⟩ : P'.flow.SpaceTime) ∈ P'.flow.parabolicNeighborhood q (A * r) (Tm * r ^ 2)
        (Tp * r ^ 2) hb} ≤
      ENNReal.ofReal (transportSliceKernelMassConstant (Module.finrank ℝ E)
        Y L δ m A Tm Tp α * (r : ℝ) ^ Module.finrank ℝ E) := by
  subst hP'
  have hslab : Icc a ρ.top ⊆ ρ.D := ρ.ordConnected.out ha ρ.isGreatest.1
  exact support_probability_parabolicNeighborhood_le_of_ricciFlowOn
    ρ.toNashSupportRow.solution ρ.ordConnected (fun _ h => h) ρ.isRicciFlowOn ρ.isKernel
    A Tm Tp ρ.isGreatest hslab huv hδ hbuffer hspan hm hgap hα ρ.pole hN
    ⟨⟨q.time, q.time.2.2⟩, q.point⟩ r hr hpast ⟨τ, τ.2.2⟩ hτ

end NashSupportRow'

end RicciFlow.Bamler.Structure
