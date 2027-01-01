/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import DifferentialGeometry.Analysis.Calculus.Inverse.ContinuousLinearMapNeumann

/-! Quantitative inverse branches constructed by contraction on a closed ball. -/
noncomputable section
open Set Metric Filter Topology
open scoped NNReal
namespace QuantitativeInverse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The canonical set-theoretic inverse on the specified closed source ball. -/
def inverse (f : E → E) (a : E) (r : ℝ) : E → E :=
  Function.invFunOn f (closedBall a r)

private def step (f : E → E) (A : E ≃L[ℝ] E) (y : E) (x : E) : E :=
  x - A.symm (f x - y)

private theorem step_lipschitz (f : E → E) (A : E ≃L[ℝ] E) (a : E) (r : ℝ)
    (θ : ℝ≥0) (hf : ∀ x ∈ closedBall a r, DifferentiableAt ℝ f x)
    (hD : ∀ x ∈ closedBall a r,
      ‖ContinuousLinearMap.id ℝ E - A.symm.toContinuousLinearMap.comp (fderiv ℝ f x)‖ ≤ θ)
    (y : E) : LipschitzOnWith θ (step f A y) (closedBall a r) := by
  apply (convex_closedBall a r).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
    (f' := fun x => ContinuousLinearMap.id ℝ E -
      A.symm.toContinuousLinearMap.comp (fderiv ℝ f x))
  · intro x hx
    exact ((hasFDerivAt_id x).sub
      (A.symm.hasFDerivAt.comp x ((hf x hx).hasFDerivAt.sub_const y))).hasFDerivWithinAt
  · intro x hx
    exact hD x hx

private theorem residual_bound (f : E → E) (A : E ≃L[ℝ] E) (a : E) (r : ℝ)
    (θ : ℝ≥0) (hθ : θ < 1)
    {y : E} (hL : LipschitzOnWith θ (step f A y) (closedBall a r))
    {x z : E} (hx : x ∈ closedBall a r) (hz : z ∈ closedBall a r)
    (hzf : f z = y) : ‖z - x‖ ≤ ‖A.symm (f x - y)‖ / (1 - θ) := by
  have hzstep : step f A y z = z := by simp [step, hzf]
  have hdist := hL.norm_sub_le hz hx
  rw [hzstep] at hdist
  have htri := norm_sub_le_norm_sub_add_norm_sub z (step f A y x) x
  have he : step f A y x - x = -A.symm (f x - y) := by
    simp [step]
  rw [he, norm_neg] at htri
  apply (le_div_iff₀ (sub_pos.mpr (show (θ : ℝ) < 1 from hθ))).mpr
  nlinarith

variable [CompleteSpace E]

/-- A strict Newton residual bound produces an actual preimage by Banach contraction. -/
theorem exists_preimage (f : E → E) (A : E ≃L[ℝ] E) (a : E) {r : ℝ} (hr : 0 < r)
    (θ : ℝ≥0) (hθ : θ < 1)
    (hf : ∀ x ∈ closedBall a r, DifferentiableAt ℝ f x)
    (hD : ∀ x ∈ closedBall a r,
      ‖ContinuousLinearMap.id ℝ E - A.symm.toContinuousLinearMap.comp (fderiv ℝ f x)‖ ≤ θ)
    (y : E) (hy : ‖A.symm (f a - y)‖ < (1 - θ) * r) :
    ∃ z ∈ closedBall a r, f z = y := by
  have hL := step_lipschitz f A a r θ hf hD y
  have ha : a ∈ closedBall a r := mem_closedBall_self hr.le
  have hmaps : MapsTo (step f A y) (closedBall a r) (closedBall a r) := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm]
    have h1 := hL.norm_sub_le hx ha
    have h2 := norm_sub_le_norm_sub_add_norm_sub (step f A y x) (step f A y a) a
    have he : step f A y a - a = -A.symm (f a - y) := by simp [step]
    rw [he, norm_neg] at h2
    have hxr : ‖x - a‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hx
    have hmul := mul_le_mul_of_nonneg_left hxr θ.coe_nonneg
    nlinarith
  have hcontract : ContractingWith θ (hmaps.restrict (step f A y) _ _) := by
    refine ⟨hθ, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x z
    exact hL.dist_le_mul x x.property z z.property
  obtain ⟨z, hz, hfixed, _, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hmaps hcontract ha (edist_ne_top _ _)
  refine ⟨z, hz, ?_⟩
  have hn : A.symm (f z - y) = 0 := by
    have hfix : z - A.symm (f z - y) = z := hfixed
    exact sub_eq_self.mp hfix
  exact sub_eq_zero.mp (A.symm.injective (by simpa using hn))

/-- The actual ball inverse has a preimage identity and a quantitative residual estimate. -/
theorem inverse_spec (f : E → E) (A : E ≃L[ℝ] E) (a : E) {r : ℝ} (hr : 0 < r)
    (θ : ℝ≥0) (hθ : θ < 1)
    (hf : ∀ x ∈ closedBall a r, DifferentiableAt ℝ f x)
    (hD : ∀ x ∈ closedBall a r,
      ‖ContinuousLinearMap.id ℝ E - A.symm.toContinuousLinearMap.comp (fderiv ℝ f x)‖ ≤ θ)
    (y : E) (hy : ‖A.symm (f a - y)‖ < (1 - θ) * r) :
    inverse f a r y ∈ closedBall a r ∧ f (inverse f a r y) = y ∧
      ∀ x ∈ closedBall a r,
        ‖inverse f a r y - x‖ ≤ ‖A.symm (f x - y)‖ / (1 - θ) := by
  have he := exists_preimage f A a hr θ hθ hf hD y hy
  have hm := Function.invFunOn_mem he
  have hf' := Function.invFunOn_eq he
  exact ⟨hm, hf', fun x hx => residual_bound f A a r θ hθ
    (step_lipschitz f A a r θ hf hD y) hx hm hf'⟩

/-- The ball inverse is the only preimage in its actual closed source ball. -/
theorem inverse_unique (f : E → E) (A : E ≃L[ℝ] E) (a : E) {r : ℝ} (hr : 0 < r)
    (θ : ℝ≥0) (hθ : θ < 1)
    (hf : ∀ x ∈ closedBall a r, DifferentiableAt ℝ f x)
    (hD : ∀ x ∈ closedBall a r,
      ‖ContinuousLinearMap.id ℝ E - A.symm.toContinuousLinearMap.comp (fderiv ℝ f x)‖ ≤ θ)
    {y x : E} (hy : ‖A.symm (f a - y)‖ < (1 - θ) * r)
    (hx : x ∈ closedBall a r) (hxy : f x = y) : inverse f a r y = x := by
  have h := (inverse_spec f A a hr θ hθ hf hD y hy).2.2 x hx
  rw [hxy, sub_self, map_zero, norm_zero, zero_div] at h
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h)

/-- A near-identity normalized derivative is invertible with the stated inverse norm. -/
theorem inverse_derivative_bound (A : E ≃L[ℝ] E) (D : E →L[ℝ] E)
    (θ : ℝ≥0) (hθ : θ < 1)
    (hD : ‖ContinuousLinearMap.id ℝ E - A.symm.toContinuousLinearMap.comp D‖ ≤ θ) :
    D.IsInvertible ∧ ‖D.inverse‖ ≤ ‖A.symm.toContinuousLinearMap‖ / (1 - θ) := by
  have hInv : D.IsInvertible := by
    have h := ContinuousLinearMap.invertible_of_id_sub
      (hD.trans_lt (show (θ : ℝ) < 1 from hθ))
    exact ContinuousLinearMap.isInvertible_equiv_comp.mp h
  refine ⟨hInv, ?_⟩
  obtain ⟨B, rfl⟩ := hInv
  rw [ContinuousLinearMap.inverse_equiv]
  apply ContinuousLinearMap.opNorm_le_bound
  · exact div_nonneg (norm_nonneg _) (sub_pos.mpr (show (θ : ℝ) < 1 from hθ)).le
  · intro v
    have h := (ContinuousLinearMap.id ℝ E - A.symm.toContinuousLinearMap.comp
      B.toContinuousLinearMap).le_opNorm (B.symm v)
    have hm := mul_le_mul_of_nonneg_right hD (norm_nonneg (B.symm v))
    have hc : ‖B.symm v - A.symm v‖ ≤ (θ : ℝ) * ‖B.symm v‖ := by
      simpa using h.trans hm
    have ht := norm_le_norm_add_norm_sub (A.symm v) (B.symm v)
    rw [norm_sub_rev (A.symm v)] at ht
    have ha : ‖A.symm v‖ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖v‖ :=
      A.symm.toContinuousLinearMap.le_opNorm v
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sub_pos.mpr (show (θ : ℝ) < 1 from hθ))).mpr
    have : ‖B.symm v‖ * (1 - (θ : ℝ)) ≤ ‖A.symm.toContinuousLinearMap‖ * ‖v‖ := by
      nlinarith
    exact this

end QuantitativeInverse
