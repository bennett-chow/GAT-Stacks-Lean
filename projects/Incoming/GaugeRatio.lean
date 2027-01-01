/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the affine reference gauge.
-/
import IncomingVolumeEquation

/-! # Changing the Cartier metric in the affine gauge

Keep the rational coefficient and the basis fixed. The squared weight
is multiplied by exp(-ℓ b/2), so taking the positive root in the
denominator multiplies the actual volume by exp(b/2).
-/

noncomputable section
open Set Filter Manifold ComplexManifold CategoryTheory AlgebraicGeometry
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} [IsIntegral X] [Algebra ℂ X.functionField]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]

local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)

variable {r : V → (Sℂ ⟶ X)}
    {Q : Module.Basis (Fin (Module.finrank ℂ F)) X.functionField
      (KaehlerDifferential ℂ X.functionField)}
    {E : Module.Basis (Fin (Module.finrank ℂ F)) ℂ F} {ℓ : ℕ}
    {U : X → X.Opens} {d : X → X.functionField}
    {S : X → (Sℂ ⟶ X) → ℝ} {C : ℝ} {h : SmoothRiemannianMetric 𝓘(ℝ, F) V} {R : V → ℝ}

/-- The sign comes from the occurrence of the metric weight in the denominator. -/
theorem gauge_root (b a s C : ℝ) (hℓ : 0 < ℓ) (ha : 0 ≤ a) (hs : 0 < s) :
    C * (a / (Real.exp (-(ℓ : ℝ) * b / 2) * s)) ^ (1 / (ℓ : ℝ)) =
      Real.exp (b / 2) * (C * (a / s) ^ (1 / (ℓ : ℝ))) := by
  have hn : (ℓ : ℝ) ≠ 0 := (Nat.cast_pos.mpr hℓ).ne'
  have he : a / (Real.exp (-(ℓ : ℝ) * b / 2) * s) =
      Real.exp ((ℓ : ℝ) * b / 2) * (a / s) := by
    rw [neg_mul, neg_div, Real.exp_neg, div_mul_eq_div_div, div_inv_eq_mul]
    ring
  rw [he, Real.mul_rpow (Real.exp_pos _).le (div_nonneg ha hs.le), ← Real.exp_mul,
    show (ℓ : ℝ) * b / 2 * (1 / (ℓ : ℝ)) = b / 2 by field_simp, mul_left_comm]

/-- The same local units test the new ratio in all the selected frames. -/
theorem gauge_ratio (hr : IsKltRatio r Q E ℓ U d S C h R)
    (hℓ : 0 < ℓ) (hp : ∀ j v, r v (IsLocalRing.closedPoint ℂ) ∈ U j → 0 < S j (r v))
    (b : V → ℝ) (S' : X → (Sℂ ⟶ X) → ℝ)
    (hs : ∀ j v, r v (IsLocalRing.closedPoint ℂ) ∈ U j →
      S' j (r v) = Real.exp (-(ℓ : ℝ) * b v / 2) * S j (r v)) :
    IsKltRatio r Q E ℓ U d S' C h (fun v => Real.exp (b v / 2) * R v) := by
  intro v
  refine ⟨mul_pos (Real.exp_pos _) (hr v).1, (hr v).2.1, ?_⟩
  intro c j hj x A t Δ J
  obtain ⟨hex, ht⟩ := (hr v).2.2 c j hj
  refine ⟨hex, ?_⟩
  intro u hu
  rw [hs j v hj, gauge_root _ _ _ _ hℓ (sq_nonneg _) (hp j v hj), ht u hu, mul_assoc]

open MeasureTheory
variable [FiniteDimensional ℂ F] [T2Space V] [SigmaCompactSpace V]
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

/-- Rescale the given measure on the regular locus. -/
def gaugeVolume (μ : Measure V) (b : V → ℝ) : Measure V :=
  μ.withDensity (fun v => ENNReal.ofReal (Real.exp (b v / 2)))

/-- The rescaling of the ratio represents the rescaling of the Borel measure. -/
theorem gauge_volume (h : SmoothRiemannianMetric II V) {R b : V → ℝ}
    (hc : Continuous R) (hb : Continuous b) :
    gaugeVolume (adaptedVolume h R) b =
      adaptedVolume h (fun v => Real.exp (b v / 2) * R v) := by
  have hm : Measurable (fun v => ENNReal.ofReal (((Module.finrank ℂ F).factorial : ℝ) * R v)) :=
    ENNReal.measurable_ofReal.comp (continuous_const.mul hc).measurable
  have hp : Measurable (fun v => ENNReal.ofReal (Real.exp (b v / 2))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp (hb.div_const 2)).measurable
  unfold gaugeVolume adaptedVolume
  rw [← withDensity_mul _ hm hp]
  congr 1
  funext v
  rw [Pi.mul_apply, mul_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm]

/-- The new measure is characterized by the new frame weights, on
exactly the same regular locus and with the same normalization. -/
theorem gauge_canonical
    (hs : nativeDiscPointSections F (fun y => r y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (r y)))
    (hr : IsKltRatio r Q E ℓ U d S C h R) (hc : Continuous R) (hℓ : 0 < ℓ)
    (hU : ∀ x, x ∈ U x)
    (hp : ∀ j v, r v (IsLocalRing.closedPoint ℂ) ∈ U j → 0 < S j (r v))
    {b : V → ℝ} (hb : Continuous b) (S' : X → (Sℂ ⟶ X) → ℝ)
    (hw : ∀ j v, r v (IsLocalRing.closedPoint ℂ) ∈ U j →
      S' j (r v) = Real.exp (-(ℓ : ℝ) * b v / 2) * S j (r v))
    {μ : Measure V} (hm : IsCanonicalVolume r Q E ℓ U d S C μ) :
    IsCanonicalVolume r Q E ℓ U d S' C (gaugeVolume μ b) := by
  have ht := gauge_ratio hr hℓ hp b S' hw
  have hc' := (Real.continuous_exp.comp (hb.div_const 2)).mul hc
  have hp' (j v) (hx : r v (IsLocalRing.closedPoint ℂ) ∈ U j) : 0 < S' j (r v) := by
    rw [hw j v hx]
    exact mul_pos (Real.exp_pos _) (hp j v hx)
  apply (canonical_measure_iff hs ht hc' hℓ hU hp' _).mpr
  rw [(canonical_measure_iff hs hr hc hℓ hU hp μ).mp hm]
  exact gauge_volume h hc hb

end MMPCheck
end
