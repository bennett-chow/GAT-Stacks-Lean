/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod

/-! Probability couplings with their actual marginals. The joint measure
and marginal identities are retained as data for transport costs. -/

noncomputable section
open MeasureTheory
namespace MeasureTheory.ProbabilityMeasure

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A probability measure on the product with prescribed first and second
marginals. -/
structure Coupling (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) where
  joint : ProbabilityMeasure (X × Y)
  fst : Measure.map Prod.fst (joint : Measure (X × Y)) = (μ : Measure X)
  snd : Measure.map Prod.snd (joint : Measure (X × Y)) = (ν : Measure Y)

namespace Coupling

/-- Independent sampling always supplies a coupling. -/
def independent (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) : Coupling μ ν where
  joint := ⟨(μ : Measure X).prod (ν : Measure Y), inferInstance⟩
  fst := by simp
  snd := by simp

instance (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) : Nonempty (Coupling μ ν) :=
  ⟨independent μ ν⟩

/-- Swapping coordinates reverses the two marginals. -/
def symm {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y} (π : Coupling μ ν) :
    Coupling ν μ where
  joint := π.joint.map Prod.swap
  fst := by
    change Measure.map Prod.fst (Measure.map Prod.swap _) = _
    rw [Measure.map_map measurable_fst measurable_swap]
    exact π.snd
  snd := by
    change Measure.map Prod.snd (Measure.map Prod.swap _) = _
    rw [Measure.map_map measurable_snd measurable_swap]
    exact π.fst

/-- A measurable deterministic transport gives the graph coupling. -/
def ofMap (μ : ProbabilityMeasure X) (T : X → Y) (hT : Measurable T) :
    Coupling μ (μ.map T) where
  joint := μ.map (fun x => (x, T x))
  fst := by
    change Measure.map Prod.fst (Measure.map (fun x => (x, T x)) _) = _
    have hp : Measurable (fun x => (x, T x)) := measurable_id.prodMk hT
    rw [Measure.map_map measurable_fst hp]
    exact Measure.map_id
  snd := by
    change Measure.map Prod.snd (Measure.map (fun x => (x, T x)) _) = _
    have hp : Measurable (fun x => (x, T x)) := measurable_id.prodMk hT
    rw [Measure.map_map measurable_snd hp]
    rfl

/-- Integrating a function of the first coordinate recovers the first marginal. -/
theorem integral_fst {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    (π : Coupling μ ν) (f : X → ℝ) (hf : StronglyMeasurable f) :
    (∫ p, f p.1 ∂(π.joint : Measure (X × Y))) = ∫ x, f x ∂(μ : Measure X) := by
  rw [← π.fst]
  exact (integral_map_of_stronglyMeasurable measurable_fst hf).symm

/-- Integrating a function of the second coordinate recovers the second marginal. -/
theorem integral_snd {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    (π : Coupling μ ν) (f : Y → ℝ) (hf : StronglyMeasurable f) :
    (∫ p, f p.2 ∂(π.joint : Measure (X × Y))) = ∫ y, f y ∂(ν : Measure Y) := by
  rw [← π.snd]
  exact (integral_map_of_stronglyMeasurable measurable_snd hf).symm

end Coupling
end MeasureTheory.ProbabilityMeasure
