/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Distribution.PositiveBlock
import RicciFlow.Analysis.Convex.TentSlope

/-! # The last entry of a tent-averaged block

The pointwise bound is transported by an order-preserving concave step.
Only the values at three parameters enter the diagonal. The mixed entry
uses the actual integral of the values between them.
-/

open Set Filter
open scoped ContDiff Topology

namespace Real

/-- Last diagonal entry after triangular averaging with a positive width. -/
noncomputable def tentDiagonal (u : ℝ → ℝ) (d : ℝ) : ℝ :=
  (u d + u (-d) - 2 * u 0) / (4 * d ^ 2)

/-- Preserve the diagonal at any finite number of steps. Order is required
only on the admissible input set. It contains the relevant midpoints and
constant translates. No differential of the step operator is assumed. -/
theorem tentDiagonal_le_of_steps {X : Type*} {N : ℕ} {d B : ℝ} (hd : 0 < d)
    (u : ℕ → X → ℝ → ℝ) (J : ℕ → (X → ℝ) → X → ℝ) (P : ℕ → Set (X → ℝ))
    (start : ∀ x, u 0 x d + u 0 x (-d) - 2 * u 0 x 0 ≤ B * d ^ 2 / 2)
    (step : ∀ k < N, ∀ r ∈ Icc (-d) d, ∀ x, u (k + 1) x r = J k (fun y => u k y r) x)
    (adm : ∀ k < N, ∀ r ∈ Icc (-d) d, (fun y => u k y r) ∈ P k)
    (order : ∀ k < N, MonotoneOn (J k) (P k))
    (mid : ∀ k < N, ∀ f ∈ P k, ∀ g ∈ P k, (fun x => (f x + g x) / 2) ∈ P k ∧
      ∀ x, (J k f x + J k g x) / 2 ≤ J k (fun y => (f y + g y) / 2) x)
    (shift : ∀ k < N, ∀ f ∈ P k, ∀ c : ℝ, (fun x => f x + c) ∈ P k ∧
      ∀ x, J k (fun y => f y + c) x = J k f x + c) :
    ∀ x, tentDiagonal (u N x) d ≤ B / 8 := by
  have hp : d ∈ Icc (-d) d := ⟨by linarith, le_rfl⟩
  have hm : -d ∈ Icc (-d) d := ⟨le_rfl, by linarith⟩
  have hz : (0 : ℝ) ∈ Icc (-d) d := ⟨by linarith, hd.le⟩
  have bound (k : ℕ) (hk : k ≤ N) (x : X) :
      (u k x d + u k x (-d)) / 2 ≤ u k x 0 + B * d ^ 2 / 4 := by
    induction k generalizing x with
    | zero => linarith [start x]
    | succ k ih =>
      have lt : k < N := hk
      obtain ⟨ma, mc⟩ := mid k lt _ (adm k lt _ hp) _ (adm k lt _ hm)
      obtain ⟨sa, sc⟩ := shift k lt _ (adm k lt _ hz) (B * d ^ 2 / 4)
      have compare := order k lt ma sa (fun y => ih (Nat.le_of_lt lt) y)
      rw [step k lt _ hp, step k lt _ hm, step k lt _ hz, ← sc]
      exact (mc x).trans (compare x)
  intro x
  unfold tentDiagonal
  rw [div_le_iff₀ (by positivity : 0 < 4 * d ^ 2)]
  linarith [bound N le_rfl x]

end Real

namespace MeasureTheory

/-- Convert the actual three-value diagonal to a tested upper bound without
assuming convergence of this entry. Positivity is required for the original
averaged blocks. The mixed derivative acts by integration by parts. -/
theorem HasPositiveBlockLimit.of_tent {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsLocallyFiniteMeasure μ] {U : Set E} {B : ℝ}
    {u : ℕ → E → ℝ → ℝ} {d : ℕ → ℝ} {f : E → ℝ} {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    (diag : ∀ᶠ i in atTop, ∀ y ∈ U, Real.tentDiagonal (u i y) (d i) ≤ B / 8)
    (tests : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∀ y, 0 ≤ φ y) → (∫ y, φ y ∂μ) = 1 → ∀ v : E, ∃ A : ℕ → ℝ,
        Tendsto A atTop (𝓝 (∫ y, φ y * g y v v ∂μ)) ∧
        Tendsto (fun i => ∫ y, fderiv ℝ φ y v * Real.tentSlope (u i y) (d i) ∂μ)
          atTop (𝓝 (∫ y, fderiv ℝ φ y v * f y ∂μ)) ∧
        (∀ᶠ i in atTop, Integrable (fun y => φ y * Real.tentDiagonal (u i y) (d i)) μ) ∧
        ∀ s : ℝ, ∀ᶠ i in atTop,
          0 ≤ A i / 2 + s * (∫ y, fderiv ℝ φ y v * Real.tentSlope (u i y) (d i) ∂μ) +
            4 * s ^ 2 * ∫ y, φ y * Real.tentDiagonal (u i y) (d i) ∂μ) :
    HasPositiveBlockLimit μ U (fun i y => Real.tentSlope (u i y) (d i)) f g B := by
  intro φ hφ hc hs hp hi v
  obtain ⟨A, hA, mix, integrable, block⟩ := tests φ hφ hc hs hp hi v
  refine ⟨A, fun i => ∫ y, φ y * Real.tentDiagonal (u i y) (d i) ∂μ,
    fun _ => 0, hA, mix, tendsto_const_nhds, ?_, block⟩
  filter_upwards [diag, integrable] with i hb hi'
  calc
    _ ≤ ∫ y, φ y * (B / 8) ∂μ := by
      apply integral_mono hi' ((hφ.continuous.integrable_of_hasCompactSupport hc).mul_const _)
      intro y
      by_cases hy : φ y = 0
      · simp [hy]
      exact mul_le_mul_of_nonneg_left (hb y (hs (subset_tsupport φ hy))) (hp y)
    _ = _ := by rw [integral_mul_const, hi, one_mul, add_zero]

end MeasureTheory
