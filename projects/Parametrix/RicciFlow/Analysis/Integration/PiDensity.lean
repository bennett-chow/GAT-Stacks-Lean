/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Finite product measures with actual coordinate densities

The density of a finite product is the product of its original coordinate
densities. This retains the changing spatial volumes in spacetime products.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped ENNReal NNReal BigOperators
namespace MeasureTheory

/-- Tonelli for a finite product of separate measurable nonnegative factors. -/
theorem lintegral_fin_prod {X : Type*} [MeasurableSpace X] (n : ℕ)
    (μ : Fin n → Measure X) [∀ i, SigmaFinite (μ i)]
    (f : Fin n → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ v : Fin n → X, ∏ i, f i (v i) ∂Measure.pi μ) =
      ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let Ψ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0
    have hp := measurePreserving_piFinSuccAbove μ 0
    rw [← hp.symm.lintegral_comp_emb Ψ.symm.measurableEmbedding]
    change (∫⁻ p : X × (Fin n → X), ∏ i, f i (Ψ.symm p i)
      ∂(μ 0).prod (Measure.pi (fun i => μ i.succ))) = _
    have heq (p : X × (Fin n → X)) :
        (∏ i, f i (Ψ.symm p i)) = f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) := by
      simp only [Ψ, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.insertNth_zero]
      change (∏ i, f i ((Fin.cons p.1 p.2 : Fin (n + 1) → X) i)) = _
      rw [Fin.prod_univ_succ]
      rfl
    simp_rw [heq]
    have hm : Measurable (fun v : Fin n → X => ∏ i, f i.succ (v i)) :=
      Finset.measurable_prod _ (fun i _ => (hf i.succ).comp (measurable_pi_apply i))
    rw [lintegral_prod_mul (hf 0).aemeasurable hm.aemeasurable]
    rw [ih (fun i => μ i.succ) (fun i => f i.succ) (fun i => hf i.succ),
      Fin.prod_univ_succ]

/-- A finite product of original measures with finite coordinate densities is
exactly the original product measure with the product density. -/
theorem pi_withDensity_nnreal {X : Type*} [MeasurableSpace X] (n : ℕ)
    (μ : Fin n → Measure X) [∀ i, SigmaFinite (μ i)]
    (ρ : Fin n → X → ℝ≥0) (hρ : ∀ i, Measurable (ρ i)) :
    Measure.pi (fun i => (μ i).withDensity (fun x => (ρ i x : ℝ≥0∞))) =
      (Measure.pi μ).withDensity (fun v => ∏ i, (ρ i (v i) : ℝ≥0∞)) := by
  apply Measure.pi_eq
  intro S hS
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS), Measure.restrict_pi_pi]
  rw [lintegral_fin_prod n (fun i => (μ i).restrict (S i))
    (fun i x => (ρ i x : ℝ≥0∞)) (fun i => (hρ i).coe_nnreal_ennreal)]
  apply Finset.prod_congr rfl
  intro i _
  exact (withDensity_apply _ (hS i)).symm

/-- Separating actual spacetime vertices into time and spatial tuples retains
every original changing slice density. Both the outer integrability and the
Fubini identity follow from genuine integrability on spacetime product measure. -/
theorem integral_pi_spacetime_withDensity
    {T X V : Type*} [MeasurableSpace T] [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ)
    (τ : Fin n → Measure T) (μ : Fin n → Measure X)
    [∀ i, SigmaFinite (τ i)] [∀ i, SigmaFinite (μ i)]
    (ρ : Fin n → T × X → ℝ≥0) (hρ : ∀ i, Measurable (ρ i))
    (f : (Fin n → T × X) → V)
    (hf : Integrable f (Measure.pi (fun i =>
      ((τ i).prod (μ i)).withDensity (fun p => (ρ i p : ℝ≥0∞))))) :
    Integrable (fun t : Fin n → T =>
      ∫ x : Fin n → X, f (fun i => (t i, x i))
        ∂Measure.pi (fun i => (μ i).withDensity (fun x => (ρ i (t i, x) : ℝ≥0∞))))
      (Measure.pi τ) ∧
    (∫ v : Fin n → T × X, f v ∂Measure.pi (fun i =>
      ((τ i).prod (μ i)).withDensity (fun p => (ρ i p : ℝ≥0∞)))) =
      ∫ t : Fin n → T, ∫ x : Fin n → X, f (fun i => (t i, x i))
        ∂Measure.pi (fun i => (μ i).withDensity (fun x => (ρ i (t i, x) : ℝ≥0∞)))
          ∂Measure.pi τ := by
  let R (v : Fin n → T × X) : ℝ≥0∞ := ∏ i, (ρ i (v i) : ℝ≥0∞)
  have hR : Measurable R := Finset.measurable_prod _
    (fun i _ => (hρ i).coe_nnreal_ennreal.comp (measurable_pi_apply i))
  have hRtop (v : Fin n → T × X) : R v < ⊤ :=
    ENNReal.prod_lt_top (fun _ _ => ENNReal.coe_lt_top)
  have hmeasure := pi_withDensity_nnreal n (fun i => (τ i).prod (μ i)) ρ hρ
  have hfw : Integrable (fun v => (R v).toReal • f v)
      (Measure.pi (fun i => (τ i).prod (μ i))) := by
    apply (integrable_withDensity_iff_integrable_smul' hR
      (Filter.Eventually.of_forall hRtop)).mp
    rwa [← hmeasure]
  let Ψ := MeasurableEquiv.arrowProdEquivProdArrow T X (Fin n)
  have hp := measurePreserving_arrowProdEquivProdArrow T X (Fin n) τ μ
  have hsplit := (hp.symm.integrable_comp_emb Ψ.symm.measurableEmbedding).mpr hfw
  have heq : (fun t : Fin n → T => ∫ x : Fin n → X,
      (R (Ψ.symm (t, x))).toReal • f (Ψ.symm (t, x)) ∂Measure.pi μ) =
      (fun t : Fin n → T => ∫ x : Fin n → X, f (fun i => (t i, x i))
        ∂Measure.pi (fun i => (μ i).withDensity (fun x => (ρ i (t i, x) : ℝ≥0∞)))) := by
    funext t
    have hrt (i : Fin n) : Measurable (fun x => ρ i (t i, x)) :=
      (hρ i).comp (measurable_const.prodMk measurable_id)
    rw [pi_withDensity_nnreal n μ (fun i x => ρ i (t i, x)) hrt]
    have hm : Measurable (fun v : Fin n → X => ∏ i, (ρ i (t i, v i) : ℝ≥0∞)) :=
      Finset.measurable_prod _ (fun i _ =>
        (hrt i).coe_nnreal_ennreal.comp (measurable_pi_apply i))
    rw [integral_withDensity_eq_integral_toReal_smul hm
      (Filter.Eventually.of_forall (fun _ =>
        ENNReal.prod_lt_top (fun _ _ => ENNReal.coe_lt_top)))]
    rfl
  refine ⟨heq ▸ hsplit.integral_prod_left, ?_⟩
  rw [hmeasure, integral_withDensity_eq_integral_toReal_smul hR
    (Filter.Eventually.of_forall hRtop)]
  rw [← hp.symm.integral_comp Ψ.symm.measurableEmbedding
    (fun v => (R v).toReal • f v)]
  change (∫ p : (Fin n → T) × (Fin n → X),
    ((fun v => (R v).toReal • f v) ∘ Ψ.symm) p
      ∂(Measure.pi τ).prod (Measure.pi μ)) = _
  rw [integral_prod _ hsplit]
  exact congrArg (fun k : (Fin n → T) → V => ∫ t, k t ∂Measure.pi τ) heq

end MeasureTheory
