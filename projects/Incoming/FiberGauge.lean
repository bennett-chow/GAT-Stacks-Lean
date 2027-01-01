/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted change of the Hermitian metric on the Cartier fibers.
-/
import MetricWeights
import GaugeWeights

/-! # The affine change of gauge on the Cartier line

Multiplying the squared norm by exp(−ℓb/2) multiplies the adapted
density by exp(b/2). The same change applies in every local frame.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AffineComplexCoordinates
open Filter
open scoped ContDiff Topology

namespace MMPCheck.Projective

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]

/-- Change the squared norm on the whole complex fiber. -/
def gaugeNorm (ℓ : ℕ) (b : ℝ) {v : X → ℤ} {q : Sℂ ⟶ X} (h : CartierNorm v q) :
    CartierNorm v q :=
  ⟨fun u => Real.exp (-(ℓ : ℝ) * b / 2) * h.val u,
    fun u hu => mul_pos (Real.exp_pos _) (h.property.1 u hu),
    fun a u => (congrArg (Real.exp (-(ℓ : ℝ) * b / 2) * ·) (h.property.2 a u)).trans
      (mul_left_comm _ _ _)⟩

/-- Evaluation in any frame gives the same multiplier. The identity
also holds for the zero extension outside the evaluation domain. -/
theorem gauge_norm_value (ℓ : ℕ) (b : ℝ) {v : X → ℤ} {q : Sℂ ⟶ X}
    (h : CartierNorm v q) (d : X.functionField) :
    cartierNormValue (gaugeNorm ℓ b h) d =
      Real.exp (-(ℓ : ℝ) * b / 2) * cartierNormValue h d := by
  unfold cartierNormValue
  dsimp only
  by_cases hd : d⁻¹ ∈ cartierStalk v (q (IsLocalRing.closedPoint ℂ))
  · simp only [dite_eq_left hd, gaugeNorm]
  · simp only [dite_eq_right hd, mul_zero]

/-- Express the two smooth germs in a common ambient embedding before
multiplying. This applies also at singular complex points. -/
theorem gauge_norm_smooth {s : X ⟶ Sℂ} [TopologicalSpace (OverPoint s)]
    {β : Type*} [Fintype β] [DecidableEq β] {w : OverPoint s → β → ℂ} {v : X → ℤ}
    (ℓ : ℕ) (b₀ : (Sℂ ⟶ X) → ℝ) (h : ∀ q : OverPoint s, CartierNorm v q.val)
    (d : X.functionField) (y : OverPoint s)
    (hb : AmbientSmoothGerm w y (b₀ ∘ Subtype.val))
    (hH : AmbientSmoothGerm w y (fun a => cartierNormValue (h a) d)) :
    AmbientSmoothGerm w y (fun a => cartierNormValue (gaugeNorm ℓ (b₀ a.val) (h a)) d) := by
  obtain ⟨m, C, P, hc, hp, he⟩ := hb
  obtain ⟨n, D, Q, hd, hq, hf⟩ := hH
  obtain ⟨F, hF, hr⟩ := ambient_lift_pi (y := y) C D fun i => hc.2 _ (hd.1 i)
  rw [hr.self_of_nhds] at hq
  refine ⟨m, C, fun z => Real.exp (-(ℓ : ℝ) * P z / 2) * Q (F z), hc, ?_, ?_⟩
  · filter_upwards [hp, hF.eventually (by simp), hF.continuousAt.eventually hq] with z hz ha hQ
    have h' : ContDiffAt ℝ ∞ (fun _ : Fin m → ℂ => -(ℓ : ℝ)) z := contDiffAt_const
    exact ((h'.mul hz).div_const 2).exp.mul (hQ.comp z ((ha.of_le le_top).restrict_scalars ℝ))
  filter_upwards [he, hf, hr] with t ht hu hv
  rw [← hv, hu, ht]
  exact (gauge_norm_value ℓ (b₀ t.val) (h t) d).symm

end MMPCheck.Projective
end
