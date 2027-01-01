/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.RotationEquation
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.PolynomialSize
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.SourceScalar

/-! # Polynomially bounded flux coefficients of the angular Euler equation

Only first derivatives of the inverse Gram form are used. The correction field
does not enter any of the polynomial estimates in this file.
-/

noncomputable section
open Filter Function Set
open scoped ContDiff Topology RealInnerProductSpace

namespace BryantBlueprint
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop

theorem eventually_nhds_of_exterior {P : Euc 4 → Prop} (h : ∀ᶠ x in L∞, P x) :
    ∀ᶠ x in L∞, ∀ᶠ y in 𝓝 x, P y := by
  obtain ⟨S, hS⟩ := eventually_on_exterior h
  filter_upwards [tendsto_comap.eventually_gt_atTop S] with x hx
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy using hS y hy

/-- Exterior smoothness with polynomial control of the value and each fixed first
directional derivative. Higher derivatives of these particular coefficients are
unnecessary in the integration by parts. -/
structure FluxCoefficient {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : Euc 4 → F) : Prop where
  smooth : ∀ᶠ x in L∞, ContDiffAt ℝ ∞ u x
  size : PolynomialSize u
  first : ∀ d : Euc 4, PolynomialSize (fun x => fderiv ℝ u x d)

namespace FluxCoefficient

variable {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
  [NormedSpace ℝ F] [NormedSpace ℝ G]

theorem of_jets {u : Euc 4 → F} (hs : ∀ᶠ x in L∞, ContDiffAt ℝ ∞ u x)
    (h : PolynomialJetGrowth u) : FluxCoefficient u :=
  ⟨hs, PolynomialSize.of_jets h, fun d =>
    (PolynomialSize.fderiv_of_jets h).clm_apply (PolynomialSize.const d)⟩

theorem const (a : F) : FluxCoefficient (fun _ : Euc 4 => a) := by
  refine ⟨.of_forall fun _ => contDiffAt_const, PolynomialSize.const a, fun d => ?_⟩
  apply (PolynomialSize.const (0 : F)).of_le
  filter_upwards with x
  rw [fderiv_const_apply]
  exact le_rfl

theorem sub {u v : Euc 4 → F} (hu : FluxCoefficient u) (hv : FluxCoefficient v) :
    FluxCoefficient (fun x => u x - v x) := by
  refine ⟨(hu.smooth.and hv.smooth).mono fun _ h => h.1.sub h.2,
    hu.size.of_sum hv.size (.of_forall fun _ => norm_sub_le ..), fun d => ?_⟩
  apply (hu.first d).of_sum (hv.first d)
  filter_upwards [hu.smooth, hv.smooth] with x hx hy
  rw [fderiv_fun_sub (hx.differentiableAt (by simp)) (hy.differentiableAt (by simp)), sub_apply]
  exact norm_sub_le ..

theorem smul {u : Euc 4 → ℝ} {v : Euc 4 → F} (hu : FluxCoefficient u) (hv : FluxCoefficient v) :
    FluxCoefficient (fun x => u x • v x) := by
  refine ⟨(hu.smooth.and hv.smooth).mono fun _ h => h.1.smul h.2, hu.size.smul hv.size, fun d => ?_⟩
  apply (hu.size.smul (hv.first d)).of_sum ((hu.first d).smul hv.size)
  filter_upwards [hu.smooth, hv.smooth] with x hx hy
  rw [fderiv_fun_smul (hx.differentiableAt (by simp)) (hy.differentiableAt (by simp))]
  exact norm_add_le ..

theorem clm_apply {u : Euc 4 → F →L[ℝ] G} {v : Euc 4 → F}
    (hu : FluxCoefficient u) (hv : FluxCoefficient v) : FluxCoefficient (fun x => u x (v x)) := by
  refine ⟨(hu.smooth.and hv.smooth).mono fun _ h => h.1.clm_apply h.2,
    hu.size.clm_apply hv.size, fun d => ?_⟩
  apply (hu.size.clm_apply (hv.first d)).of_sum ((hu.first d).clm_apply hv.size)
  filter_upwards [hu.smooth, hv.smooth] with x hx hy
  rw [fderiv_clm_apply (hx.differentiableAt (by simp)) (hy.differentiableAt (by simp))]
  exact norm_add_le ..

theorem inner {u v : Euc 4 → Euc 4} (hu : FluxCoefficient u) (hv : FluxCoefficient v) :
    FluxCoefficient (fun x => inner ℝ (u x) (v x)) :=
  ((const (innerSL ℝ (E := Euc 4))).clm_apply hu).clm_apply hv

theorem radial : FluxCoefficient radialDirection := by
  apply of_jets _ NormalEndChart.polynomialJetGrowth_radialDirection
  filter_upwards [tendsto_comap.eventually_gt_atTop (0 : ℝ)] with x hx
  exact ((contDiffAt_norm ℝ (n := ∞) (norm_pos_iff.mp hx)).inv hx.ne').smul contDiffAt_id

theorem inverse_covector {G : Euc 4 → CartesianBilinear} (hG : FluxCoefficient G) {m : ℕ}
    (hc : ∀ᶠ x in L∞, ∀ v : Euc 4, ‖v‖ ^ 2 ≤ ‖x‖ ^ m * G x v v)
    (ℓ : CartesianCovector) : FluxCoefficient (fun x => (G x).inverse ℓ) := by
  have hi := hc.mono fun x hx => gram_invertible_of_coercive (G x) hx
  have hw := (PolynomialSize.inverseGram hc).clm_apply (PolynomialSize.const ℓ)
  refine ⟨?_, hw, fun d => ?_⟩
  · filter_upwards [hG.smooth, hi] with x hx hy
    exact (hy.contDiffAt_map_inverse.comp x hx).clm_apply contDiffAt_const
  · apply ((PolynomialSize.inverseGram hc).clm_apply ((hG.first d).clm_apply hw)).neg.of_le
    filter_upwards [hG.smooth, eventually_nhds_of_exterior hi] with x hx hy
    exact le_of_eq (congrArg norm (fderiv_inverseGram_covector G hx hy ℓ d))

theorem angularDual {G : Euc 4 → CartesianBilinear} (hG : FluxCoefficient G) {m : ℕ}
    (hc : ∀ᶠ x in L∞, ∀ v : Euc 4, ‖v‖ ^ 2 ≤ ‖x‖ ^ m * G x v v)
    (e : Euc 4) : FluxCoefficient (fun x => BryantBlueprint.angularDual G x e) := by
  let Y := fun x => (G x).inverse (innerSL ℝ e)
  have hy : FluxCoefficient Y := inverse_covector hG hc (innerSL ℝ e)
  exact hy.sub ((radial.inner hy).smul radial)

end FluxCoefficient

/-- The fixed-basis coefficients of `-a d(Wf)` in the mixed transport equation. -/
def angularFluxCoeff (G : Euc 4 → CartesianBilinear) (e d : Euc 4) (x : Euc 4) : ℝ :=
  -(G x (radialDirection x) (radialDirection x)) * inner ℝ d (angularDual G x e)

/-- Each flux coefficient and its derivatives in fixed test directions grow only
polynomially. The coefficient is smooth on a full exterior. -/
theorem angularFluxCoeff_bound {G : Euc 4 → CartesianBilinear} (hG : FluxCoefficient G) {m : ℕ}
    (hc : ∀ᶠ x in L∞, ∀ v : Euc 4, ‖v‖ ^ 2 ≤ ‖x‖ ^ m * G x v v) (e d : Euc 4) :
    FluxCoefficient (angularFluxCoeff G e d) := by
  let a (x : Euc 4) := G x (radialDirection x) (radialDirection x)
  have ha : FluxCoefficient a := (hG.clm_apply .radial).clm_apply .radial
  have h := ((FluxCoefficient.const d).inner (hG.angularDual hc e))
  have h' := ((FluxCoefficient.const (0 : ℝ)).sub ha).smul h
  unfold angularFluxCoeff
  simpa only [a, zero_sub, smul_eq_mul] using h'

end BryantBlueprint
