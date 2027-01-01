/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import RicciFlow.Geometry.Flow.RicciFlow.NativeCircleMixture

/-! # Reversing the order of regular segment tests -/
noncomputable section
open scoped Topology NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- Compactness of the unit interval allows the whole-chord
condition to be tested as a single measurable event. -/
def nativeSwapChordsContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (S : Set E), IsOpen S →
    ∀ {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
      (η : Measure (ℂ × ℂ)) [SFinite η] (p d : X → E), Measurable p → Measurable d →
      let R := fun (a : ℂ × ℂ) w => ∀ t ∈ Icc (0 : ℝ) 1,
        p w + (a.1 + (t : ℂ) * (a.2 - a.1)) • d w ∈ S
      (∀ᵐ w ∂μ, ∀ᵐ a ∂η, R a w) → ∀ᵐ a ∂η, ∀ᵐ w ∂μ, R a w

/-- Project the closed set of bad times away from the compact
unit interval before applying the measurable sample map. -/
theorem native_swap_chords : nativeSwapChordsContract := by
  intro E _ _ _ _ _ S hS X _ μ _ η _ p d hp hd R h
  let path := fun b : ((ℂ × ℂ) × E × E) × Icc (0 : ℝ) 1 =>
    b.1.2.1 + (b.1.1.1 + (b.2.val : ℂ) * (b.1.1.2 - b.1.1.1)) • b.1.2.2
  have hc := isClosedMap_fst_of_compactSpace _ (hS.isClosed_compl.preimage
    (show Continuous path by unfold path; fun_prop))
  let g := fun b : (ℂ × ℂ) × X => (b.1, p b.2, d b.2)
  have hg : Measurable g := measurable_fst.prodMk
    ((hp.comp measurable_snd).prodMk (hd.comp measurable_snd))
  have he : {b : (ℂ × ℂ) × X | R b.1 b.2} = g ⁻¹' (Prod.fst '' (path ⁻¹' Sᶜ))ᶜ := by
    ext b
    simp [R, g, path]
  exact (Measure.ae_ae_comm (p := R) (by
    rw [he]
    exact hc.isOpen_compl.measurableSet.preimage hg)).mpr h

end DifferentialGeometry.PDE.RicciFlow
end
