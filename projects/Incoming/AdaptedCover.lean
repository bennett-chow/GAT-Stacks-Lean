/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted transfer of the prescribed density across a Cartier cover.
-/
import AdaptedRatio

/-! # One density measurement on an arbitrary Cartier cover

The local equation used to measure the volume need not be the one
selected at the center in the incoming proof. Change the representing
unit in the stalk before evaluating it at the complex point.
-/

noncomputable section
open Set Filter Manifold ComplexManifold CategoryTheory AlgebraicGeometry
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

namespace MMPCheck

attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} [IsIntegral X] [Algebra ℂ X.functionField]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V]

local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)

variable {κ : Type*}

/-- The prescribed density in one local trivialization at each point.
The frame, chart and stalk unit may differ from point to point. -/
def HasCoverCoefficient (r : V → (Sℂ ⟶ X))
    (Q : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField))
    (E : Module.Basis Iₙ ℂ F) (ℓ : ℕ) (U : κ → X.Opens) (d : κ → X.functionField)
    (S : κ → (Sℂ ⟶ X) → ℝ) (C : ℝ) (D : V → ℝ) : Prop :=
  ∀ v, ∃ (c : KltChart r E v) (j : κ), r v (IsLocalRing.closedPoint ℂ) ∈ U j ∧
    let x := r v (IsLocalRing.closedPoint ℂ)
    let A := X.presheaf.stalk x
    let t := fun l => algebraMap A X.functionField
      (X.presheaf.germ c.patch x c.mem (c.sections l))
    let Δ := Q.det fun l => KaehlerDifferential.D ℂ X.functionField (t l)
    let Jd := ((Pi.basisFun ℂ Iₙ).det.compLinearMap
      (mfderiv IC 𝓘(ℂ, Iₙ → ℂ) c.ψ v : F →L[ℂ] (Iₙ → ℂ)).toLinearMap) E
    ∃ u : A, IsUnit u ∧ algebraMap A X.functionField u = Δ⁻¹ ^ ℓ / d j ∧
      D v = C * (‖nativeDiscPointEvaluation (r v) u * Jd ^ ℓ‖ ^ 2 /
        S j (r v)) ^ (1 / (ℓ : ℝ))

/-- It suffices to give one transition unit on each overlap at a regular
point, with the corresponding change of squared norm. -/
def WeightTransitions (r : V → (Sℂ ⟶ X)) (U : κ → X.Opens) (d : κ → X.functionField)
    (S : κ → (Sℂ ⟶ X) → ℝ) : Prop :=
  ∀ j k v, let x := r v (IsLocalRing.closedPoint ℂ)
    x ∈ U j → x ∈ U k →
      ∃ a : X.presheaf.stalk x, IsUnit a ∧
        d j = algebraMap (X.presheaf.stalk x) X.functionField a * d k ∧
        S k (r v) = ‖nativeDiscPointEvaluation (r v) a‖ ^ 2 * S j (r v)

variable {r : V → (Sℂ ⟶ X)} {U : κ → X.Opens} {d : κ → X.functionField}
    {S : κ → (Sℂ ⟶ X) → ℝ}

omit [Algebra ℂ X.functionField] [TopologicalSpace V] in
/-- The weight identity holds for the actual unit in the Cartier data. -/
theorem weight_transition_value (ht : WeightTransitions r U d S) (hd : ∀ j, d j ≠ 0)
    (j k : κ) (v : V) :
    let x := r v (IsLocalRing.closedPoint ℂ)
    x ∈ U j → x ∈ U k →
      ∀ b : X.presheaf.stalk x, d j = algebraMap (X.presheaf.stalk x) X.functionField b * d k →
        S k (r v) = ‖nativeDiscPointEvaluation (r v) b‖ ^ 2 * S j (r v) := by
  intro x hj hk b hb
  obtain ⟨a, _, ha, hv⟩ := ht j k v hj hk
  have h : a = b := IsFractionRing.injective (X.presheaf.stalk x) X.functionField
    (mul_right_cancel₀ (hd k) (ha.symm.trans hb))
  exact h ▸ hv

/-- Any choice of a chart at each scheme point followed by any shrinking
that retains its center gives the same measurement of the prescribed volume. -/
theorem adapted_coefficient_on_subcover
    {Q : Module.Basis Iₙ X.functionField (KaehlerDifferential ℂ X.functionField)}
    {E : Module.Basis Iₙ ℂ F} {ℓ : ℕ} {C : ℝ} {D : V → ℝ}
    (ht : WeightTransitions r U d S) (hD : HasCoverCoefficient r Q E ℓ U d S C D)
    (c : X → κ) (W : X → X.Opens) (hW : ∀ x, x ∈ W x ∧ W x ≤ U (c x)) :
    HasAdaptedCoefficient r Q E ℓ W (fun x => d (c x)) (fun x => S (c x)) C D := by
  intro v
  obtain ⟨b, j, hj, u, _, hu, hvalue⟩ := hD v
  let x := r v (IsLocalRing.closedPoint ℂ)
  obtain ⟨a, ha, he, hs⟩ := ht j (c x) v hj ((hW x).2 (hW x).1)
  refine ⟨b, x, (hW x).1, a * u, ?_, ?_⟩
  · have ha' := (ha.map (algebraMap (X.presheaf.stalk x) X.functionField)).ne_zero
    rw [map_mul, hu, he, mul_comm (algebraMap (X.presheaf.stalk x) X.functionField a) (d (c x)),
      div_mul_eq_div_div, mul_div_cancel₀ _ ha']
  · have hn := (ha.map (nativeDiscPointEvaluation (r v))).ne_zero
    dsimp only
    rw [map_mul, mul_assoc (nativeDiscPointEvaluation (r v) a), norm_mul, mul_pow, hs,
      mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)), hvalue]

end MMPCheck
end
