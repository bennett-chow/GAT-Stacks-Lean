/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.MeasureTheory.WassersteinOne.AmbientMap
import RicciFlow.MeasureTheory.MetricVariance.Isometry
import Mathlib.Topology.MetricSpace.Completion
/-! # A Polish envelope of countably many isometric images
Countably many separable metric spaces embedded isometrically in an arbitrary metric space have a
complete separable envelope: the completion of the closure of the union of their images. The
induced embeddings are isometric and preserve all mutual distances of the original images, so
the primal transport distance between pushforwards of probabilities is unchanged.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set TopologicalSpace
open scoped ENNReal
universe u v w
noncomputable section
namespace MeasureTheory.ProbabilityMeasure
variable {ι : Type w} {X : ι → Type u} [∀ i, MetricSpace (X i)] {Z : Type v} [MetricSpace Z]

/-- The closure of the union of the images, as a subset of the ambient. -/
def envelopeSet (φ : ∀ i, X i → Z) : Set Z := closure (⋃ i, range (φ i))

/-- The Polish envelope: the completion of the closure of the union of the images. -/
def PolishEnvelope (φ : ∀ i, X i → Z) : Type v := UniformSpace.Completion (envelopeSet φ)

variable (φ : ∀ i, X i → Z)

instance : MetricSpace (PolishEnvelope φ) :=
  inferInstanceAs (MetricSpace (UniformSpace.Completion (envelopeSet φ)))

instance : CompleteSpace (PolishEnvelope φ) :=
  inferInstanceAs (CompleteSpace (UniformSpace.Completion (envelopeSet φ)))

/-- The closure of the union of the images is separable when the maps are continuous. -/
theorem isSeparable_envelopeSet [Countable ι] [∀ i, SeparableSpace (X i)]
    (hφ : ∀ i, Continuous (φ i)) : IsSeparable (envelopeSet φ) :=
  (isSeparable_iUnion.mpr fun i => isSeparable_range (hφ i)).closure

/-- The envelope is separable when the maps are continuous. -/
theorem separableSpace_polishEnvelope [Countable ι] [∀ i, SeparableSpace (X i)]
    (hφ : ∀ i, Continuous (φ i)) :
    SeparableSpace (PolishEnvelope φ) := by
  have : SeparableSpace (envelopeSet φ) := (isSeparable_envelopeSet φ hφ).separableSpace
  exact inferInstanceAs (SeparableSpace (UniformSpace.Completion (envelopeSet φ)))

instance : MeasurableSpace (PolishEnvelope φ) := borel _

instance : BorelSpace (PolishEnvelope φ) := ⟨rfl⟩

/-- The induced map of an image into the envelope. -/
def envelopeMap (i : ι) (x : X i) : PolishEnvelope φ :=
  ((⟨φ i x, subset_closure (mem_iUnion.mpr ⟨i, mem_range_self x⟩)⟩ : envelopeSet φ) :
    UniformSpace.Completion (envelopeSet φ))

omit [∀ i, MetricSpace (X i)] in
/-- The induced maps preserve every mutual distance of the original images. -/
theorem dist_envelopeMap (i j : ι) (x : X i) (y : X j) :
    dist (envelopeMap φ i x) (envelopeMap φ j y) = dist (φ i x) (φ j y) :=
  (UniformSpace.Completion.dist_eq _ _).trans rfl

/-- The induced maps of isometries are isometries. -/
theorem isometry_envelopeMap (hφ : ∀ i, Isometry (φ i)) (i : ι) :
    Isometry (envelopeMap φ i) :=
  Isometry.of_dist_eq fun x y => (dist_envelopeMap φ i i x y).trans ((hφ i).dist_eq x y)

/-- Primal transport between pushforwards to the envelope equals primal transport between the
pushforwards to the ambient, for complete separable Borel sources. -/
theorem wassersteinOnePrimal_map_envelopeMap [MeasurableSpace Z] [BorelSpace Z]
    [∀ i, SeparableSpace (X i)] [∀ i, CompleteSpace (X i)] [∀ i, MeasurableSpace (X i)]
    [∀ i, BorelSpace (X i)]
    (hφ : ∀ i, Isometry (φ i)) {i j : ι} (α : ProbabilityMeasure (X i))
    (β : ProbabilityMeasure (X j)) :
    wassersteinOnePrimal (α.map (envelopeMap φ i)) (β.map (envelopeMap φ j)) =
      wassersteinOnePrimal (α.map (φ i)) (β.map (φ j)) := by
  let : MeasurableSpace (envelopeSet φ) := borel _
  have : BorelSpace (envelopeSet φ) := ⟨rfl⟩
  let ι' (k : ι) (x : X k) : envelopeSet φ :=
    ⟨φ k x, subset_closure (mem_iUnion.mpr ⟨k, mem_range_self x⟩)⟩
  have hι' (k : ι) : Isometry (ι' k) := fun x y => (hφ k) x y
  let k : envelopeSet φ → PolishEnvelope φ := fun s =>
    (s : UniformSpace.Completion (envelopeSet φ))
  have hcoe : Isometry k := UniformSpace.Completion.coe_isometry
  have hval : Isometry (fun s : envelopeSet φ => (s : Z)) := isometry_subtype_coe
  have h₁ := wassersteinOnePrimal_map_comp_isometry α β (hι' i) (hι' j) (k := k) hcoe
  have h₂ := wassersteinOnePrimal_map_comp_isometry α β (hι' i) (hι' j)
    (k := fun s : envelopeSet φ => (s : Z)) hval
  exact h₁.trans h₂.symm
end MeasureTheory.ProbabilityMeasure
