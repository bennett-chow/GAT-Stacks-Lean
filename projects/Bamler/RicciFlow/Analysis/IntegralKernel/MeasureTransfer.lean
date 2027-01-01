/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.IntegralKernel.SeededIterates

/-!
# Transfer of actual kernel iterates between measures

The actual seeded recursion commutes with measurable pushforward when the
input factors are jointly measurable and the measure is s-finite. Injectivity
is not required. For measurable embeddings, the same equality needs neither
input measurability nor s-finiteness, by the stronger existing integral-map law.

These are exact equality laws. Genuine integrability is a separate property;
the existing integrable-map equivalence supplies it in subtype consumers.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace MeasureTheory

private theorem seeded_measurable {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν] (E C : X → X → ℝ)
    (hE : Measurable (Function.uncurry E)) (hC : Measurable (Function.uncurry C)) (n : ℕ) :
    Measurable (Function.uncurry (leftKernelIterateWithSeed ν E C n)) := by
  induction n with
  | zero => exact hC
  | succ n ih =>
    have hm : Measurable (fun p : (X × X) × X =>
        E p.1.1 p.2 * leftKernelIterateWithSeed ν E C n p.2 p.1.2) :=
      (hE.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (ih.comp (measurable_snd.prodMk measurable_fst.snd))
    exact hm.stronglyMeasurable.integral_prod_right.measurable

/-- Pulling both factors back along any measurable map preserves the actual recursion. -/
theorem leftKernelIterateWithSeed_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] (ι : Y → X) (hι : Measurable ι)
    (E C : X → X → ℝ) (hE : Measurable (Function.uncurry E))
    (hC : Measurable (Function.uncurry C)) (n : ℕ) (p q : Y) :
    leftKernelIterateWithSeed (ν.map ι) E C n (ι p) (ι q) =
      leftKernelIterateWithSeed ν (fun p q => E (ι p) (ι q))
        (fun p q => C (ι p) (ι q)) n p q := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    change (∫ z, E (ι p) z * leftKernelIterateWithSeed (ν.map ι) E C n z (ι q) ∂ν.map ι) =
      ∫ z, E (ι p) (ι z) * leftKernelIterateWithSeed ν
        (fun p q => E (ι p) (ι q)) (fun p q => C (ι p) (ι q)) n z q ∂ν
    have hm : Measurable (fun z => E (ι p) z *
        leftKernelIterateWithSeed (ν.map ι) E C n z (ι q)) :=
      (hE.comp (measurable_const.prodMk measurable_id)).mul
        ((seeded_measurable (ν.map ι) E C hE hC n).comp
          (measurable_id.prodMk measurable_const))
    rw [integral_map hι.aemeasurable hm.aestronglyMeasurable]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      dsimp only
      rw [ih z q]

/-- An embedding needs no kernel measurability or s-finiteness for equality itself. -/
theorem leftKernelIterateWithSeed_map_of_measurableEmbedding
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) (ι : Y → X) (hι : MeasurableEmbedding ι)
    (E C : X → X → ℝ) (n : ℕ) (p q : Y) :
    leftKernelIterateWithSeed (ν.map ι) E C n (ι p) (ι q) =
      leftKernelIterateWithSeed ν (fun p q => E (ι p) (ι q))
        (fun p q => C (ι p) (ι q)) n p q := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    change (∫ z, E (ι p) z * leftKernelIterateWithSeed (ν.map ι) E C n z (ι q) ∂ν.map ι) =
      ∫ z, E (ι p) (ι z) * leftKernelIterateWithSeed ν
        (fun p q => E (ι p) (ι q)) (fun p q => C (ι p) (ι q)) n z q ∂ν
    rw [hι.integral_map]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      dsimp only
      rw [ih z q]

end MeasureTheory
