/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box210IntrinsicTail

/-! # The measure-theoretic core of Theorem 15.45 (a), for any base measures

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (a),
l.5276–5302, and its reuse in `Thm_more_general_F_limit` (l.666–671) at the final point and for
the conjugate heat flows `μ_i`. The argument in `box210IntrinsicConvergence_of_children` uses
nothing about the kernels `ν_{x'_k}`, `ν_{x'_∞}` beyond the bounds, a good set and a good row set.
This file states that core for arbitrary finite measures `ν` on `X`, `μ` on `Y` and integrands
`f`, `φ`, so that the kernel case, the final point `ν_{x_∞} = μ_∞` and the `μ_i` case share it.

* `EntropyBounds μ φ B`: `φ ≥ -B` a.e., `e^{φ/2}` integrable with `∫ e^{φ/2} dμ ≤ B` (the shape
  of `NashBaseBounds`).
* `abs_integral_sub_integral_le_of_good`: one row, one good set `G` and one row set `G_k`.
* `tendsto_of_subseq_approx`: convergence of the whole sequence from the subsequence form.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace RicciFlow.Bamler.Structure

/-- **The two source bounds** against a measure `μ` with one constant `B`: `φ ≥ -B` a.e., and
`e^{φ/2}` is integrable with `∫ e^{φ/2} dμ ≤ B`. A hypothesis shape, not a conclusion. -/
def EntropyBounds {X : Type*} [MeasurableSpace X] (μ : Measure X) (φ : X → ℝ) (B : ℝ) : Prop :=
  (∀ᵐ y ∂μ, -B ≤ φ y) ∧ Integrable (fun y => Real.exp (φ y / 2)) μ ∧
    ∫ y, Real.exp (φ y / 2) ∂μ ≤ B

/-- `EntropyBounds` is monotone in the constant. -/
theorem EntropyBounds.mono {X : Type*} [MeasurableSpace X] {μ : Measure X} {φ : X → ℝ}
    {B B' : ℝ} (h : EntropyBounds μ φ B) (hB : B ≤ B') : EntropyBounds μ φ B' :=
  ⟨h.1.mono fun _ hy => (neg_le_neg hB).trans hy, h.2.1, h.2.2.trans hB⟩

/-- **One step of Theorem 15.45 (a)**: with the bounds for `(ν, f)` and `(μ, φ)`, a measurable
good set `G` with `μ(Gᶜ) ≤ ε` and a measurable row set `G_k` with `ν(G_kᶜ) ≤ μ(Gᶜ) + ε` and
`|∫_{G_k} f dν - ∫_G φ dμ| ≤ ε`, the full integrals differ by at most
`2((B + η⁻¹)(2ε) + 4ηB) + ε`. -/
theorem abs_integral_sub_integral_le_of_good {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {ν : Measure X} {μ : Measure Y} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    {f : X → ℝ} {φ : Y → ℝ} {B η ε : ℝ} (hB : 0 ≤ B) (hη : 0 < η) (hε : 0 < ε)
    (hν : EntropyBounds ν f B) (hμ : EntropyBounds μ φ B) {G : Set Y} {Gk : Set X}
    (hG : MeasurableSet G) (hGk : MeasurableSet Gk) (hGμ : μ Gᶜ ≤ ENNReal.ofReal ε)
    (hGkν : ν Gkᶜ ≤ μ Gᶜ + ENNReal.ofReal ε)
    (hI : |(∫ x in Gk, f x ∂ν) - ∫ y in G, φ y ∂μ| ≤ ε) :
    |(∫ x, f x ∂ν) - ∫ y, φ y ∂μ| ≤ 2 * ((B + η⁻¹) * (2 * ε) + 4 * η * B) + ε := by
  obtain ⟨hr1, hr2, hr3⟩ := hν
  obtain ⟨hl1, hl2, hl3⟩ := hμ
  have e1 := abs_integral_sub_setIntegral_le_of_exp_half hB hη hr1 hr2 hr3 hGk
  have e2 := abs_integral_sub_setIntegral_le_of_exp_half hB hη hl1 hl2 hl3 hG
  have m1 : μ.real Gᶜ ≤ ε := ENNReal.toReal_le_of_le_ofReal hε.le hGμ
  have m2 : ν.real Gkᶜ ≤ 2 * ε := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hGkν.trans ?_)
    rw [two_mul, ENNReal.ofReal_add hε.le hε.le]
    gcongr
  have hBη : 0 ≤ B + η⁻¹ := by positivity
  have p1 := mul_le_mul_of_nonneg_left m1 hBη
  have p2 := mul_le_mul_of_nonneg_left m2 hBη
  rw [abs_le] at e1 e2 hI ⊢
  constructor <;> nlinarith [e1.1, e1.2, e2.1, e2.2, hI.1, hI.2]

/-- **Convergence from the subsequence form**: if along a further subsequence `σ ∘ ns` of every
subsequence `σ` the approximation of `tendsto_of_forall_approx` holds, then `a_k → b`. -/
theorem tendsto_of_subseq_approx {a : ℕ → ℝ} {b C : ℝ} (hC : 0 ≤ C)
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ η : ℝ, 0 < η → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ k in atTop, |a (σ (ns k)) - b| ≤ 2 * ((C + η⁻¹) * (2 * ε) + 4 * η * C) + ε) :
    Tendsto a atTop (𝓝 b) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, -, hnsφ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨ms, -, hG⟩ := h (ns ∘ φ) hnsφ
  exact ⟨φ ∘ ms, tendsto_of_forall_approx hC hG⟩

end RicciFlow.Bamler.Structure
