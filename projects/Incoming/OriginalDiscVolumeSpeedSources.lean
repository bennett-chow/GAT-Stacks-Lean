/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscVolumeSpeed
import OriginalDiscAffineLeviSources

/-! # The unprojected affine gauge and scalar speed -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- The local potential in the affine gauge of the shifted
clock. The time-independent terms are original chart functions. -/
def nativeDiscGauge {E : Type*} (φ : ℝ → E → ℝ) (P A : E → ℝ) (t : ℝ) (z : E) : ℝ :=
  φ t z + (P z + t * A z)

/-- A single density R supplies the scalar equation and the
Levi form of the time slope. Derive the unprojected evolution
and the metric identity required for the full disc test. -/
def nativeDiscGaugeFlowContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (φ v : ℝ → E → ℝ) (P A R : E → ℝ) (I : Set ℝ) (U : Set E) (C t : ℝ)
    (a : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (G : E → E →L[ℝ] E →L[ℝ] ℝ),
    IsOpen I → t ∈ I → 0 < C →
    ContinuousOn (Function.uncurry φ) (I ×ˢ U) →
    ContinuousOn (Function.uncurry v) (I ×ˢ U) →
    (∀ r ∈ I, ∀ p ∈ U, HasDerivAt (fun l => φ l p) (v r p) r) →
    (∀ p ∈ U, ContDiffAt ℝ 2 P p ∧ ContDiffAt ℝ 2 A p ∧ ContDiffAt ℝ 2 (φ t) p) →
    let L := fun z => 2 * Real.log (R z)
    (∀ p ∈ U, 0 < R p ∧ ContDiffAt ℝ 2 L p ∧
      (∀ w, nativeDiscLevi A p w = nativeDiscLevi L p w) ∧
      (∀ x y, G p x y = G p y x) ∧ (∀ x, x ≠ 0 → 0 < G p x x) ∧
      (∀ w, G p w w = nativeDiscLevi (φ t) p w + nativeDiscLevi P p w +
        t * nativeDiscLevi A p w) ∧
      let H := Matrix.of (fun i j => G p (a i) (a j))
      v t p = 2 * Real.log (C * Real.sqrt H.det / R p)) →
    let f := nativeDiscGauge φ P A
    let D := fun r p => v r p + A p
    nativeDiscLocalFlow f D G a U t ∧
    ∀ p ∈ U, ContDiffAt ℝ 2 (f t) p ∧ ∀ w, G p w w = nativeDiscLevi (f t) p w

/-- The time derivative of the affine term adds A. The
remainder A minus twice the logarithm of the same density
has zero Levi form, including the constant normalization. -/
theorem native_disc_gauge_flow : nativeDiscGaugeFlowContract := by
  intro E _ _ _ φ v P A R I U C t a G ho ht hc hφ hv hd hs L h f D
  have hp : ContinuousOn P U := fun p hu =>
    (hs p hu).1.continuousAt.continuousWithinAt
  have ha : ContinuousOn A U := fun p hu =>
    (hs p hu).2.1.continuousAt.continuousWithinAt
  have hpa := hp.comp continuous_snd.continuousOn (mapsTo_snd_prod (s := I))
  have haa := ha.comp continuous_snd.continuousOn (mapsTo_snd_prod (s := I))
  refine ⟨⟨⟨I, ho, ht, hφ.add (hpa.add (continuous_fst.continuousOn.mul haa)),
    hv.add haa, ?_⟩, ?_⟩, ?_⟩
  · intro r hr p hu
    have hA : HasDerivAt (fun l => l * A p) (A p) r := by
      simpa using (hasDerivAt_id' r).mul_const (A p)
    exact (hd r hr p hu).add (hA.const_add (P p))
  · refine ⟨fun z => A z + (-1) * L z + 2 * Real.log C, ?_⟩
    intro p hu
    obtain ⟨hr, hl, he, hsym, hpos, _, hspeed⟩ := h p hu
    have hg := (native_disc_frame a (G p) hsym hpos 0 0 0).1.det_pos
    have hvol := (native_disc_volume_speed _ (R p) C _ hg hr hc hspeed).1
    obtain ⟨hreg, hlev⟩ :=
      native_disc_affine_levi A L p (-1) (2 * Real.log C) (hs p hu).2.1 hl
    refine ⟨hsym, hpos, hreg, ?_, ?_⟩
    · intro w
      rw [hlev w, he w]
      ring
    · unfold D L
      rw [hvol]
      ring
  · intro p hu
    obtain ⟨hP, hA, hφ'⟩ := hs p hu
    let W := fun z => P z + t * A z
    have hw : ContDiffAt ℝ 2 W p := hP.add (contDiffAt_const.mul hA)
    have h₁ := (native_disc_affine_levi P A p t 0 hP hA).2
    have h₂ := (native_disc_affine_levi (φ t) W p 1 0 hφ' hw).2
    refine ⟨hφ'.add hw, ?_⟩
    intro w
    have h₃ : nativeDiscLevi W p w = nativeDiscLevi P p w + t * nativeDiscLevi A p w := by
      simpa only [add_zero] using h₁ w
    have h₄ : nativeDiscLevi (f t) p w = nativeDiscLevi (φ t) p w + nativeDiscLevi W p w := by
      change nativeDiscLevi (fun z => φ t z + W z) p w = _
      simpa only [one_mul, add_zero] using h₂ w
    rw [h₄, h₃, ← add_assoc]
    exact (h p hu).2.2.2.2.2.1 w

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_gauge_flow))

end DifferentialGeometry.PDE.RicciFlow
end
