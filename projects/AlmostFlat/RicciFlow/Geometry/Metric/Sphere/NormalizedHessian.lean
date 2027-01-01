/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Sphere.Hessian
import RicciFlow.Geometry.Metric.Sphere.Lorentz

/-!
# Normalized Hessian solutions and the actual Lorentz denominator

The finite evaluation coefficient determines the unique Lorentz parameter on
normalized affine Hessian solutions. All formulas use the actual scalar functions
and the literal existing positive Lorentz denominator on the round sphere.
-/

noncomputable section
open scoped Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry RoundThreeSphere Topology Filter
open DifferentialGeometry.Geometry.Operator

namespace SphereHessian

private local instance : Fact (Module.finrank ℝ Ambient = 3 + 1) := ⟨by simp [Ambient]⟩

/-- The actual Lorentz denominator is an affine height with coefficient `-c`. -/
theorem denominator_affine (c : Ambient) (x : Carrier) :
    (SphereLorentz.denominator c).val x = LorentzBoost.radius c + ⟪-c, x.val⟫ := by
  rw [SphereLorentz.denominator_apply, inner_neg_left, sub_eq_add_neg]

/-- Antisymmetric sphere evaluations recover the negative Lorentz parameter. -/
theorem coefficient_denominator (c : Ambient) :
    coefficient (SphereLorentz.denominator c).val = -c :=
  coefficient_affine (LorentzBoost.radius c) (-c) _ (denominator_affine c)

/-- The negative affine coefficient; on normalized solutions it is the Lorentz parameter. -/
def lorentzParameter (f : C^∞⟮𝓡 3, Carrier; ℝ⟯) : Ambient := -coefficient f

/-- Extraction recovers the literal parameter of every existing denominator. -/
theorem lorentzParameter_denominator (c : Ambient) :
    lorentzParameter (SphereLorentz.denominator c).val = c := by
  rw [lorentzParameter, coefficient_denominator, neg_neg]

/-- The actual denominator on the full sphere determines its parameter uniquely. -/
theorem denominator_injective :
    Function.Injective (fun c : Ambient => (SphereLorentz.denominator c).val) := by
  intro c d h
  have he := congrArg lorentzParameter h
  simpa only [lorentzParameter_denominator] using he

/-- Parameter extraction is continuous for all actual smooth functions. -/
theorem continuous_lorentzParameter : Continuous lorentzParameter :=
  continuous_coefficient.neg

/-- Parameter extraction is continuous on every continuous smooth-function family. -/
theorem continuous_lorentzParameter_of_continuous {P : Type*} [TopologicalSpace P]
    {f : P → C^∞⟮𝓡 3, Carrier; ℝ⟯} (hf : Continuous f) :
    Continuous (fun p => lorentzParameter (f p)) := continuous_lorentzParameter.comp hf

/-- Parameter extraction preserves arbitrary filter limits in the smooth topology. -/
theorem tendsto_lorentzParameter {P : Type*} {l : Filter P}
    {f : P → C^∞⟮𝓡 3, Carrier; ℝ⟯} {f₀ : C^∞⟮𝓡 3, Carrier; ℝ⟯}
    (hf : Tendsto f l (𝓝 f₀)) :
    Tendsto (fun p => lorentzParameter (f p)) l (𝓝 (lorentzParameter f₀)) :=
  (continuous_lorentzParameter.tendsto f₀).comp hf

/-- Every actual Lorentz denominator satisfies the intrinsic affine Hessian equation. -/
theorem hessFun_denominator (c : Ambient) (x : Carrier)
    (v w : TangentSpace (𝓡 3) x) :
    hessFun (roundMetric (n := 3)) (SphereLorentz.denominator c).val x v w =
      (LorentzBoost.radius c - (SphereLorentz.denominator c).val x) *
        (roundMetric (n := 3)).inner x v w :=
  hessFun_affine _ _ _ (denominator_affine c) x v w

/-- The genuine gradient normalization energy of every Lorentz denominator is one. -/
theorem normalization_energy_denominator (c : Ambient) (x : Carrier) :
    2 * LorentzBoost.radius c * (SphereLorentz.denominator c).val x -
      ((SphereLorentz.denominator c).val x) ^ 2 -
      normGradSqFun (roundMetric (n := 3)) (SphereLorentz.denominator c).val x = 1 := by
  rw [affine_energy _ _ _ (denominator_affine c) x, norm_neg, LorentzBoost.radius_sq]
  ring

/-- A positive affine Hessian solution normalized at one point is the actual extracted factor. -/
theorem normalized_hessian_realization (a : ℝ) (L : C^∞⟮𝓡 3, Carrier; ℝ⟯)
    (hpos : ∀ x, 0 < L x)
    (hH : ∀ x v w, hessFun (roundMetric (n := 3)) L x v w =
      (a - L x) * (roundMetric (n := 3)).inner x v w)
    (x₀ : Carrier)
    (hE : 2 * a * L x₀ - (L x₀) ^ 2 - normGradSqFun (roundMetric (n := 3)) L x₀ = 1) :
    L = (SphereLorentz.denominator (lorentzParameter L)).val ∧
      a = LorentzBoost.radius (lorentzParameter L) ∧
      ∀ x, 2 * a * L x - (L x) ^ 2 - normGradSqFun (roundMetric (n := 3)) L x = 1 := by
  obtain ⟨b, hb, _⟩ := (hessian_eq_affine_iff a L).mp hH
  have hparam : lorentzParameter L = -b := by
    rw [lorentzParameter, coefficient_affine a b L hb]
  have ha : ‖b‖ < a := (affine_pos_iff a b).mp (fun x => by rw [← hb x]; exact hpos x)
  have ha0 : 0 < a := lt_of_le_of_lt (norm_nonneg b) ha
  have henergy : a ^ 2 - ‖b‖ ^ 2 = 1 := by
    rw [affine_energy a b L hb x₀] at hE
    exact hE
  have hr0 : 0 < LorentzBoost.radius (-b) :=
    lt_of_le_of_lt (norm_nonneg (-b)) (LorentzBoost.norm_lt_radius (-b))
  have hr : a = LorentzBoost.radius (-b) := by
    have hs := LorentzBoost.radius_sq (-b)
    rw [norm_neg] at hs
    nlinarith
  refine ⟨?_, by rw [hparam]; exact hr, ?_⟩
  · rw [hparam]
    ext x
    rw [hb x, SphereLorentz.denominator_apply, ← hr, inner_neg_left]
    ring
  · intro x
    rw [affine_energy a b L hb x]
    exact henergy

/-- Positive constant-coefficient Hessian solutions normalized at one point are exactly factors. -/
theorem normalized_hessian_iff_existsUnique_denominator
    (L : C^∞⟮𝓡 3, Carrier; ℝ⟯) (x₀ : Carrier) :
    ((∀ x, 0 < L x) ∧ ∃ a : ℝ,
      (∀ x v w, hessFun (roundMetric (n := 3)) L x v w =
        (a - L x) * (roundMetric (n := 3)).inner x v w) ∧
      2 * a * L x₀ - (L x₀) ^ 2 - normGradSqFun (roundMetric (n := 3)) L x₀ = 1) ↔
      ∃! c : Ambient, L = (SphereLorentz.denominator c).val := by
  constructor
  · rintro ⟨hpos, a, hH, hE⟩
    have h := normalized_hessian_realization a L hpos hH x₀ hE
    refine ⟨lorentzParameter L, h.1, ?_⟩
    intro c hc
    exact denominator_injective (hc.symm.trans h.1)
  · rintro ⟨c, rfl, _⟩
    exact ⟨(SphereLorentz.denominator c).property, LorentzBoost.radius c,
      hessFun_denominator c, normalization_energy_denominator c x₀⟩

/-- The normalized differential condition is independent of the point used to test its energy. -/
theorem normalized_hessian_at_iff (L : C^∞⟮𝓡 3, Carrier; ℝ⟯) (x y : Carrier) :
    ((∀ z, 0 < L z) ∧ ∃ a : ℝ,
      (∀ z v w, hessFun (roundMetric (n := 3)) L z v w =
        (a - L z) * (roundMetric (n := 3)).inner z v w) ∧
      2 * a * L x - (L x) ^ 2 - normGradSqFun (roundMetric (n := 3)) L x = 1) ↔
    ((∀ z, 0 < L z) ∧ ∃ a : ℝ,
      (∀ z v w, hessFun (roundMetric (n := 3)) L z v w =
        (a - L z) * (roundMetric (n := 3)).inner z v w) ∧
      2 * a * L y - (L y) ^ 2 - normGradSqFun (roundMetric (n := 3)) L y = 1) :=
  (normalized_hessian_iff_existsUnique_denominator L x).trans
    (normalized_hessian_iff_existsUnique_denominator L y).symm

end SphereHessian
