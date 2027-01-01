/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.AffineWithinJets
import RicciFlow.Analysis.Parabolic.LocalCylinder.OperatorLimit

/-! # Coordinate cylinder operators as evaluations of actual full joint jets -/
noncomputable section
open Set
open scoped ContDiff BigOperators
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
variable {E W ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι]

/-- The actual first and second within-jets evaluated by a time direction,
principal directions and coefficients, and a drift vector. -/
def fullJetOperator (S : Set W) (f : W → ℝ) (w τ : W)
    (e : ι → W) (A : Matrix ι ι ℝ) (drift : W) : ℝ :=
  iteratedFDerivWithin ℝ 1 f S w (fun _ => τ) -
    ∑ i, ∑ j, A i j * iteratedFDerivWithin ℝ 2 f S w ![e i, e j] -
    iteratedFDerivWithin ℝ 1 f S w (fun _ => drift)

/-- A coordinate parabolic operator along an affine cylinder is a fixed finite
linear combination of actual first and second full within-jets. This retains the
original derivative domain and its time faces. -/
theorem cylinderOperator_affine_eq_full_jets_at
    {S : Set W} (hS : UniqueDiffOn ℝ S) {f : W → ℝ}
    (φ : (ℝ × E) →ᴬ[ℝ] W) {a b : ℝ} (hab : a < b) {U : Set E} (hU : IsOpen U)
    (hmap : MapsTo φ (Icc a b ×ˢ U) S) (e : ι → E)
    (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    {t : ℝ} {x : E} (ht : t ∈ Icc a b) (hx : x ∈ U)
    (hf : ContDiffWithinAt ℝ ∞ f S (φ (t, x))) :
    cylinderOperator a b e A drift (fun r y => f (φ (r, y))) t x =
      fullJetOperator S f (φ (t, x)) (φ.contLinear (1, 0))
        (fun i => φ.contLinear (0, e i)) (A t x) (φ.contLinear (0, drift t x)) := by
  let τ : ℝ →ᴬ[ℝ] (ℝ × E) :=
    (ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap.prod (ContinuousAffineMap.const ℝ ℝ x)
  let σ : E →ᴬ[ℝ] (ℝ × E) :=
    (ContinuousAffineMap.const ℝ E t).prod (ContinuousLinearMap.id ℝ E).toContinuousAffineMap
  have hτ : MapsTo (φ.comp τ) (Icc a b) S := fun r hr => hmap ⟨hr, hx⟩
  have hσ : MapsTo (φ.comp σ) U S := fun y hy => hmap ⟨ht, hy⟩
  have htime := congrArg (fun L => L (fun _ : Fin 1 => (1 : ℝ)))
    (RicciFlow.Analysis.Calculus.iteratedFDerivWithin_comp_affine_at
      hS (uniqueDiffOn_Icc hab) (φ.comp τ) hτ ht hf 1)
  rw [iteratedFDerivWithin_one_apply (uniqueDiffOn_Icc hab t ht)] at htime
  change derivWithin (fun r => f (φ (r, x))) (Icc a b) t =
    iteratedFDerivWithin ℝ 1 f S (φ (t, x)) (fun _ => φ.contLinear (1, 0)) at htime
  have hspace (k : ℕ) := RicciFlow.Analysis.Calculus.iteratedFDerivWithin_comp_affine_at
    hS hU.uniqueDiffOn (φ.comp σ) hσ hx hf k
  have hfirst (v : E) : fderiv ℝ (fun y => f (φ (t, y))) x v =
      iteratedFDerivWithin ℝ 1 f S (φ (t, x)) (fun _ => φ.contLinear (0, v)) := by
    have hh := congrArg (fun L => L (fun _ : Fin 1 => v)) (hspace 1)
    rw [iteratedFDerivWithin_of_isOpen 1 hU hx, iteratedFDeriv_one_apply] at hh
    exact hh
  have hsecond (v z : E) : fderiv ℝ (fderiv ℝ (fun y => f (φ (t, y)))) x v z =
      iteratedFDerivWithin ℝ 2 f S (φ (t, x)) ![φ.contLinear (0, v), φ.contLinear (0, z)] := by
    have hh := congrArg (fun L => L ![v, z]) (hspace 2)
    rw [iteratedFDerivWithin_of_isOpen 2 hU hx, iteratedFDeriv_two_apply] at hh
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply] at hh
    have hvectors : (fun i : Fin 2 => (φ.comp σ).contLinear (![v, z] i)) =
        ![φ.contLinear (0, v), φ.contLinear (0, z)] := by
      funext i
      fin_cases i <;> rfl
    rw [hvectors] at hh
    exact hh
  simp only [cylinderOperator, fullJetOperator, htime, hfirst, hsecond]

/-- The full-domain smooth version of the affine operator identity. -/
theorem cylinderOperator_affine_eq_full_jets
    {S : Set W} (hS : UniqueDiffOn ℝ S) {f : W → ℝ} (hf : ContDiffOn ℝ ∞ f S)
    (φ : (ℝ × E) →ᴬ[ℝ] W) {a b : ℝ} (hab : a < b) {U : Set E} (hU : IsOpen U)
    (hmap : MapsTo φ (Icc a b ×ˢ U) S) (e : ι → E)
    (A : ℝ → E → Matrix ι ι ℝ) (drift : ℝ → E → E)
    {t : ℝ} {x : E} (ht : t ∈ Icc a b) (hx : x ∈ U) :
    cylinderOperator a b e A drift (fun r y => f (φ (r, y))) t x =
      fullJetOperator S f (φ (t, x)) (φ.contLinear (1, 0))
        (fun i => φ.contLinear (0, e i)) (A t x) (φ.contLinear (0, drift t x)) :=
  cylinderOperator_affine_eq_full_jets_at hS φ hab hU hmap e A drift ht hx
    (hf _ (hmap ⟨ht, hx⟩))

end RicciFlow.Analysis.Parabolic.LocalCylinder
