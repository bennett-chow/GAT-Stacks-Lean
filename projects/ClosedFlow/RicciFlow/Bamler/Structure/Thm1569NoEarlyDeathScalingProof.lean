/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569NoEarlyDeathDecayProof
import RicciFlow.Bamler.Structure.Thm1569SurvivorKernelScalingProof
import RicciFlow.Bamler.Structure.Thm1569PrimeNoAntecedents
import RicciFlow.Bamler.Structure.Thm1560RegularSliceNonCircular

/-! # Theorem 15.69, step (nd-C1): the kernel scaling along two flow lines

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, (15.71) (TeX l.5589), integrated as in
l.5512–5519. This file proves `Thm1569NoEarlyDeathScalingStatement'`
(`Thm1569NoEarlyDeathDecayProof.lean`) outright, so (nd-C) `Thm1569NoEarlyDeathKernelStatement'`
is proved (`thm1569NoEarlyDeathKernel'`).

## Proof

* A regular point `x''` at a time `t'' ∈ (t_d, 0)`: `thm1560RegularTimesDense`.
* A flow line `γ''` of `∂_𝔱 - ∇f` through `x''` on an open interval `J ∋ t''` of negative times:
  `thm1569LocalFlowLine'` (Picard–Lindelöf, `chartGradientFlow`).
* `λ = 1 + μ`, `μ > 0` so small that `λ t'' ∈ J` and `λ t_d > σ - ε`; `x̂ = γ''(λ t'')`.
* For `t ∈ (t_d - δ₀, t_d)` put `a = t/t'' - 1 > 0`. The proved linear form of (15.71),
  `thm1569SurvivorKernelScaling'`, along the first-argument line `γ''` (at `σ₁ = t''`,
  `σ₂ = λ t''`) and the second-argument line `γ` gives, since `t'' - a(-t'') = t` and
  `λt'' - a(-λt'') = λt`,
  `(λ a(-t''))^{n/2} K(x̂; γ(λ t)) = (a(-t''))^{n/2} K(x''; γ(t))`, i.e. `c = λ^{-n/2}`.

The binder `Thm1569KernelIdentity` of the statement is the only use of (15.71); no cycle.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Step (nd-C1) of Theorem 15.69, proved**: the kernel scaling
`K(x̂; γ(λ t)) = λ^{-n/2} K(x''; γ(t))` near `t_d` (Bamler III, (15.71), TeX l.5589,
integrated as in l.5512–5519). See the module docstring. -/
theorem thm1569NoEarlyDeathScaling' {n Δ : ℕ} :
    Thm1569NoEarlyDeathScalingStatement'.{u} E n Δ := by
  intro _ hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc hK σ td ε γ hε hσ htd hγ
  -- a regular point `x''` at a time `t'' ∈ (t_d, 0)`, and a flow line `γ''` through it
  obtain ⟨x'', hx''R, hx''1, hx''2⟩ :=
    thm1560RegularTimesDense (E := E) Y Z hlim φ R C hZ td 0 htd le_rfl
  obtain ⟨J, hJo, hJc, ht''J, hJneg, γ'', hγ''x, hγ''⟩ :=
    thm1569LocalFlowLine' E hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W hCB hsol hsc hK x'' hx''R
      hx''2
  set t'' : ℝ := (x''.time : ℝ)
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hJo t'' ht''J
  -- the factor `λ = 1 + μ`
  obtain ⟨μ₁, hμ₁, hμ₁'⟩ := exists_pos_mul_lt (show 0 < td - (σ - ε) by linarith) (-td)
  obtain ⟨μ₂, hμ₂, hμ₂'⟩ := exists_pos_mul_lt hη (-t'')
  obtain ⟨μ, hμ, hμa, hμb⟩ : ∃ μ : ℝ, 0 < μ ∧ -td * μ < td - (σ - ε) ∧ -t'' * μ < η :=
    ⟨min μ₁ μ₂, lt_min hμ₁ hμ₂,
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)) hμ₁',
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)) hμ₂'⟩
  have hl0 : 0 < 1 + μ := by linarith
  have hltd : σ - ε < (1 + μ) * td := by linarith
  have hlt'' : (1 + μ) * td < (1 + μ) * t'' := mul_lt_mul_of_pos_left hx''1 hl0
  have hμt : 0 < μ * -t'' := mul_pos hμ (by linarith)
  have hlJ : (1 + μ) * t'' ∈ J := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith)
  obtain ⟨hxht, hxhR, -⟩ := hγ'' ((1 + μ) * t'') hlJ
  obtain ⟨ht''t, -, -⟩ := hγ'' t'' ht''J
  obtain ⟨δ₀, hδ₀, hδ₀'⟩ :=
    exists_pos_mul_lt (show 0 < (1 + μ) * td - (σ - ε) by linarith) (1 + μ)
  refine ⟨x'', hx''1, hx''2, γ'' ((1 + μ) * t''), hxhR, 1 + μ, by linarith, hltd,
    by rw [hxht]; exact hlt'', ((1 + μ) ^ ((n : ℝ) / 2))⁻¹,
    inv_pos.2 (Real.rpow_pos_of_pos hl0 _), δ₀, hδ₀, ?_⟩
  intro t ht
  have ht''0 : t'' ≠ 0 := (show t'' < 0 from hx''2).ne
  -- the dilation parameter `a = (t - t'')/t''`
  set a : ℝ := (t - t'') / t''
  have hat : a * t'' = t - t'' := div_mul_cancel₀ _ ht''0
  have ha : 0 < a := div_pos_of_neg_of_neg (by linarith [ht.2]) hx''2
  have e1 : t'' - a * -t'' = t := by linear_combination hat
  have e2 : (1 + μ) * t'' - a * -((1 + μ) * t'') = (1 + μ) * t := by
    linear_combination (1 + μ) * hat
  have hlo : (1 + μ) * (td - δ₀) < (1 + μ) * t := mul_lt_mul_of_pos_left ht.1 hl0
  have hsub : uIcc (((γ'' t'').time : ℝ) - a * -t'')
      (((γ'' ((1 + μ) * t'')).time : ℝ) - a * -((1 + μ) * t'')) ⊆ Ioo (σ - ε) td := by
    have hμt' : 0 < μ * -t := mul_pos hμ (by linarith [ht.2])
    rw [ht''t, hxht, e1, e2, uIcc_of_ge (by linarith)]
    intro y hy
    exact ⟨by linarith [hy.1], by linarith [hy.2, ht.2]⟩
  have hscal := thm1569SurvivorKernelScaling' (E := E) hn hCS h3 Y Z hlim φ R C hZ hWS x₀ hx₀ W
    hCB hsol hsc hK J γ'' hJo hJc hJneg hγ'' a ha t'' ht''J ((1 + μ) * t'') hlJ
    (Ioo (σ - ε) td) γ isOpen_Ioo hsub (fun y hy => hy.2.trans htd) hγ
  rw [ht''t, hxht, e1, e2, hγ''x] at hscal
  have hP : 0 < a * -t'' := mul_pos ha (by linarith)
  have hsplit : (a * -((1 + μ) * t'')) ^ ((n : ℝ) / 2) =
      (1 + μ) ^ ((n : ℝ) / 2) * (a * -t'') ^ ((n : ℝ) / 2) := by
    rw [show a * -((1 + μ) * t'') = (1 + μ) * (a * -t'') by ring]
    exact Real.mul_rpow hl0.le hP.le
  rw [hsplit] at hscal
  have hL : 0 < (1 + μ) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hl0 _
  have hPn : 0 < (a * -t'') ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hP _
  rw [eq_inv_mul_iff_mul_eq₀ hL.ne']
  apply mul_left_cancel₀ hPn.ne'
  linear_combination hscal

/-- **(nd-C) proved**: `Thm1569NoEarlyDeathKernelStatement'` from the proved scaling step. -/
theorem thm1569NoEarlyDeathKernel' {n Δ : ℕ} :
    Thm1569NoEarlyDeathKernelStatement'.{u} E n Δ :=
  thm1569NoEarlyDeathKernel'_of_scaling thm1569NoEarlyDeathScaling'

end RicciFlow.Bamler.Structure
