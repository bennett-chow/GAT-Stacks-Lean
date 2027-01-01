/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscWeight
import OriginalDiscClockSources

/-! # The heat operator and the frozen row at contact -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- All inequalities use the original real quadratic form.
The time exponent remains independent of the frame size. -/
def nativeDiscRowBoundContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (U : Set E) (f u : ℝ → E → ℝ) (D : ℝ → ℂ → ℝ) (G : ℂ → E →L[ℝ] E →L[ℝ] ℝ)
    (x v : E) (t du ε K n A : ℝ),
    IsOpen U → ContDiffOn ℝ 2 (f t) U → ContDiffAt ℝ 2 (u t) x →
    (∀ z ∈ closedBall (0 : ℂ) 1, x + z • v ∈ U) →
    ContinuousOn G (closedBall 0 1) →
    (∀ z ∈ closedBall (0 : ℂ) 1, (∀ a b, G z a b = G z b a) ∧
      (∀ a, a ≠ 0 → 0 < G z a a) ∧ ∀ w, G z w w = nativeDiscLevi (f t) (x + z • v) w) →
    let H := fun z => Matrix.of (fun i j => G z (e i) (e j))
    H 0 = 1 →
    nativeDiscEvolution (fun s z => f s (x + z • v)) D t (fun z => Real.log (H z).det) →
    HasDerivAt (fun s => u s x) du t →
    0 < t → 0 < A → 1 ≤ u t x → 0 ≤ ε → v ≠ 0 →
    let P := du - ∑ i, nativeDiscLevi (u t) x (e i)
    0 ≤ P →
    let l := nativeDiscLogWeight u K n A
    let Q := fun s (p : E × E) => nativeDiscMean (fun z : ℂ => f s (p.1 + z • p.2)) - f s p.1 -
      Real.exp (l s p.1) * ‖p.2‖ ^ 2 - ε * u s p.1
    IsLocalMax (Q t) (x, v) → IsLocalMaxOn (fun s => Q s (x, v)) (Iic t) t →
    A * P ≤ n / t ∧ ∀ w, ‖nativeDiscRow (l t) x w‖ ^ 2 ≤
      G 0 w w * (2 * A * (u t x) ^ 2 * (n / t))

open private normalized_bound from RicciFlow.Geometry.Flow.RicciFlow.NativeCoerciveTrace

private theorem row_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} (e : Module.Basis (Fin m) ℝ E) (g : E →L[ℝ] E →L[ℝ] ℝ)
    (he : Matrix.of (fun i j => g (e i) (e j)) = 1) (α : E →L[ℂ] ℂ) (w : E) :
    ‖α w‖ ^ 2 ≤ g w w * ∑ i, ‖α (e i)‖ ^ 2 := by
  have hr := normalized_bound g e he (Complex.reCLM.comp (α.restrictScalars ℝ)) w
  have hi := normalized_bound g e he (Complex.imCLM.comp (α.restrictScalars ℝ)) w
  simp only [Complex.sq_norm, Complex.normSq_apply, Finset.sum_add_distrib, mul_add, ← sq]
  exact add_le_add hr hi

private theorem loss_sum {m : ℕ} (r q : Fin m → ℝ) (A y b : ℝ)
    (hy : 1 ≤ y) (ha : 0 < A) (hq : ∀ i, 0 ≤ q i)
    (he : ∀ i, 2 * r i = A * (y + 1) ^ 2 * q i) (hs : ∑ i, q i ≤ b) :
    ∑ i, r i ≤ 2 * A * y ^ 2 * b := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i)
  rw [← Finset.mul_sum, ← Finset.mul_sum] at h
  have hl : (y + 1) ^ 2 ≤ 4 * y ^ 2 := by nlinarith
  have hp := mul_le_mul (mul_le_mul_of_nonneg_left hl ha.le) hs
    (Finset.sum_nonneg (fun i _ => hq i)) (by positivity)
  linarith only [hp, h]

private theorem parabolic_loss {m : ℕ} (a b : Fin m → ℝ) (Z ε c A du k : ℝ)
    (hz : 0 < Z) (he : 0 ≤ ε) (ha : 0 < A) (hc : A ≤ c) (hu : 0 ≤ du - ∑ i, a i)
    (hq : ∀ i, 0 ≤ c * a i - b i)
    (h : Z * (c * du - k - ∑ i, b i) + ε * (du - ∑ i, a i) ≤ 0) :
    A * (du - ∑ i, a i) ≤ k ∧ ∑ i, (c * a i - b i) ≤ k := by
  have hz' := le_trans (le_add_of_nonneg_right (mul_nonneg he hu)) h
  have ht := nonpos_of_mul_nonpos_right hz' hz
  have hp := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hq i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hp ⊢
  constructor
  · exact (mul_le_mul_of_nonneg_right hc hu).trans (by linarith only [hp, ht])
  · linarith only [ht, mul_nonneg (ha.le.trans hc) hu]

/-- The estimate uses positivity of the penalty at this maximum only.
Cauchy–Schwarz is taken in the very same real frame. -/
theorem native_disc_row_bound : nativeDiscRowBoundContract := by
  intro E _ _ _ e U f u D G x v t du ε K n A ho hf hu hh hc hp H h0 he hd ht ha hx hε hv
    P hP l Q hm hm'
  let c := A * (1 + (u t x)⁻¹)
  let a := fun i => nativeDiscLevi (u t) x (e i)
  let b := fun i => nativeDiscLevi (l t) x (e i)
  let Z := Real.exp (l t x) * ‖v‖ ^ 2
  have hz : 0 < Z := mul_pos (Real.exp_pos _) (sq_pos_of_pos (norm_pos_iff.mpr hv))
  obtain ⟨hca, _, hl, hdl, hq⟩ := native_disc_weight u K n A t du x ht ha hx hu hd
  have h := native_disc_parabolic e U f l u D G x v t (c * du - n / t) du ε
    ho hf hl hu hh hc hp h0 he hdl hd hm hm'
  have hi (i) : 0 ≤ c * a i - b i := (hq (e i)).1
  obtain ⟨h₁, h₂⟩ := parabolic_loss a b Z ε c A du (n / t) hz hε ha hca hP hi h
  refine ⟨h₁, fun w => ?_⟩
  let α := nativeDiscRow (l t) x
  have hs := loss_sum (fun i => ‖α (e i)‖ ^ 2) (fun i => c * a i - b i) A (u t x)
    (n / t) hx ha hi (fun i => (hq (e i)).2) h₂
  have hw : 0 ≤ G 0 w w := by
    by_cases h : w = 0
    · simp [h]
    · exact ((hp 0 (mem_closedBall_self zero_le_one)).2.1 w h).le
  exact (row_bound e (G 0) h0 α w).trans (mul_le_mul_of_nonneg_left hs hw)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_row_bound))

end DifferentialGeometry.PDE.RicciFlow
end
