/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Actual density transport and finite products -/
set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace RicciFlow.Analysis.Integration.Measure

/-- Transport a measurable density through a measurable equivalence. -/
theorem map_withDensity_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (μ : Measure X) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map e = (μ.map e).withDensity (fun y => f (e.symm y)) := by
  ext s hs
  rw [e.map_apply, withDensity_apply _ (e.measurable hs), withDensity_apply _ hs,
    setLIntegral_map (f := fun y => f (e.symm y)) hs
      (hf.comp e.symm.measurable) e.measurable]
  simp only [e.symm_apply_apply]

/-- The finite product of real volume densities has the actual product density.
No sign condition is needed because each factor uses ENNReal.ofReal. -/
theorem pi_withDensity_ofReal {n : ℕ} (f : Fin n → ℝ → ℝ) (hf : ∀ i, Measurable (f i)) :
    Measure.pi (fun i => volume.withDensity (fun x => ENNReal.ofReal (f i x))) =
      (volume : Measure (Fin n → ℝ)).withDensity
        (fun x => ∏ i, ENNReal.ofReal (f i (x i))) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [Measure.pi_of_empty _ (0 : Fin 0 → ℝ), Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ)]
    change dirac (0 : Fin 0 → ℝ) = (dirac (0 : Fin 0 → ℝ)).withDensity 1
    rw [withDensity_one]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hm := measurePreserving_piFinSuccAbove
      (fun i => volume.withDensity (fun x => ENNReal.ofReal (f i x))) 0
    have hv := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    apply e.measurableEmbedding.map_injective
    rw [hm.map_eq, map_withDensity_equiv e volume (by fun_prop), hv.map_eq]
    simp only [Fin.zero_succAbove]
    rw [ih (fun i => f i.succ) (fun i => hf i.succ), prod_withDensity
      ((hf 0).ennreal_ofReal) (by fun_prop)]
    congr 1
    funext z
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ]

end RicciFlow.Analysis.Integration.Measure
