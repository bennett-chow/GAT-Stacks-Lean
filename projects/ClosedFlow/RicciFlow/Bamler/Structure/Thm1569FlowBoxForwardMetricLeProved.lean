/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569FlowSymmetryLemmaProof

/-! # (E1-b) the forward flow map contracts the metric (Theorem 15.69), proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.69 (TeX l.5722–5724)
with (15.70) (TeX l.5585). (E1-b) `Thm1569FlowBoxForwardMetricLeStatement'`
(`Thm1569FlowBoxForwardContractionProof.lean`) holds unconditionally
(`thm1569FlowBoxForwardMetricLe'_proved`): a `C¹` map `Ψ` on an open set whose points `c'(q, t)`
flow forward along `∂_𝔱 - ∇f` to `c(Ψ q, t₂)` satisfies `g_{t₂}(dΨ w, dΨ w) ≤ g_t(w, w)`.

The children of the split chain are all proved:

* J297 `thm1569FlowBoxForwardMetricLe'_of_children` (continuity method along `[t, t₂]` and the
  comparison `Ψ^* g_{t₂} = (t₂/t) g_t ≤ g_t`) over (E1-a-i) `thm1569FlowC1Local` (J291) and
  (E1-b-i) `Thm1569FlowMetricLocalStatement`;
* J307 `thm1569FlowBoxForwardMetricLe'_of_oneChart`: (E1-b-i) over the one-chart scaling
  (E1-b-i-1) `Thm1569FlowMetricOneChartStatement`;
* J312/J322 `thm1569FlowMetricOneChart_of_lie`: the scalar ODE `u' = u/(s + r)` from the
  soliton identity `Ric + ∇²f = g/(2τ)`, `τ = -(s + r)`, over (A-i-1)
  `Thm1569FlowMetricLieStatement`;
* J333 `thm1569FlowMetricLie_of_children` over (A-i-1a) `thm1569FlowMetricJointDiff` (J338) and
  (A-i-1b) `Thm1569FrozenMetricLieStatement`;
* J346 `thm1569FrozenMetricLie_of_symmetry` over the symmetry lemma `thm1569FlowSymmetryLemma`
  (J354).

## Sign conventions (truth check)

`Thm1569FlowsTo F f t t₂ x x'` is a flow line `β` of `∂_𝔱 - ∇f` with `β t₂ = x`, `β t = x'`, so
`c'(q, t)` flows *forward* in time to `c(Ψ q, t₂)`; the chart lift solves `β' = -∇_{g_σ} f`
(`Thm1569IsFlowLine`). With `∂_σ g = -2 Ric` (`RegularChart.isRicciFlowOn`), (15.70)
`Ric + ∇²f = g/(2τ)`, `τ = 𝔱(x₀) - σ = -σ` (`Thm1569SolitonEq`, read through `hessTensorAt_apply`
as the Levi-Civita Hessian `hessFun`), and `𝓛_{-∇f} g = -2∇²f`, the pull-backs solve
`∂_σ (Ψ_σ^* g_σ) = Ψ_σ^* g_σ / σ`, so `Ψ^* g_{t₂} = (t₂/t) g_t` and `0 < t₂/t ≤ 1` for
`t ≤ t₂ < 0`.
-/

set_option autoImplicit false
noncomputable section
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **(E1-b) is proved**: a `C¹` forward flow map of `∂_𝔱 - ∇f` from `t` to `t₂` contracts the
metric, `Ψ^* g_{t₂} ≤ g_t` (TeX l.5722–5724 with (15.70), TeX l.5585). The split chain of J297,
J307, J312, J322, J333, J346 with its proved leaves `thm1569FlowC1Local`,
`thm1569FlowMetricJointDiff` and `thm1569FlowSymmetryLemma`. -/
theorem thm1569FlowBoxForwardMetricLe'_proved {n Δ : ℕ} :
    Thm1569FlowBoxForwardMetricLeStatement'.{u} E n Δ :=
  thm1569FlowBoxForwardMetricLe'_of_oneChart E
    (thm1569FlowMetricOneChart_of_lie
      (thm1569FlowMetricLie_of_children thm1569FlowMetricJointDiff
        (thm1569FrozenMetricLie_of_symmetry thm1569FlowSymmetryLemma)))

end RicciFlow.Bamler.Structure
