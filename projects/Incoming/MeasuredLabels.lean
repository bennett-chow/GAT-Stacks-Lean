/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming metric identification.
-/
import IncomingOnOpen
import WitnessVolume

/-! # The labels on the regular open are measurable coordinates -/

noncomputable section

open Metric GromovHausdorff CategoryTheory AlgebraicGeometry
open Set Filter MeasureTheory Manifold Bundle ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Riemannian
open scoped Manifold ContDiff Topology BoundedContinuousFunction

namespace MMPCheck

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V : Type} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    [T2Space V] [SigmaCompactSpace V] [ConnectedSpace V]

attribute [local instance] ComplexManifold.realIsManifold
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, F)
local notation "vol" => riemannianVolumeMeasure II V

variable {M M' : Scheme.{0}}
variable {Y N W : Type} [TopologicalSpace Y] [TopologicalSpace N]

open UniformSpace

/-- The target labeling on the full regular open is the restriction of
the homeomorphism from its metric completion. -/
theorem regular_label_embedding {T τ : ℝ} {hτ : τ ∈ Ioo 0 T}
    {g : ℝ → SmoothRiemannianMetric II V}
    {π₀ : M ⟶ M'} {rV : V → (Spec (CommRingCat.of ℂ) ⟶ M)}
    {p : V → Y} {πC : Y → N} {q : W → N} {j : W → V}
    {O : TopologicalSpace.Opens V} [PreconnectedSpace O] {k : SmoothRiemannianMetric II O}
    (ho : IncomingOnOpen hτ g π₀ rV p πC q j O k) :
    Topology.IsEmbedding (fun x : O => πC (p x.val)) := by
  let : LocallyCompactSpace O := Manifold.locallyCompact_of_finiteDimensional II
  let : PseudoMetricSpace O := k.toPseudoMetricSpace
  obtain ⟨_, _, _, e, he, _⟩ := ho
  have heq : (fun x : O => πC (p x.val)) = e ∘ (fun x : O => (x : Completion O)) :=
    funext fun x => (he x).symm
  rw [heq]
  exact e.isEmbedding.comp (Completion.isUniformEmbedding_coe O).isEmbedding

omit [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ, F) ∞ V] [T2Space V]
    [SigmaCompactSpace V] [ConnectedSpace V] in
/-- Restricting to the image of the resolution preserves the measurable
embedding. Here the completion labels and the scalar labels agree. -/
theorem measured_labels {S : Type*} [TopologicalSpace S] [ChartedSpace F S]
    {D : TopologicalSpace.Opens S} [SigmaCompactSpace D]
    {O : TopologicalSpace.Opens V} {a : O → N} [T2Space N] {i : S → V}
    (hi : nativeDiscPointForward F i) (hin : ∀ x : D, i x ∈ O)
    (ha : Topology.IsEmbedding a) {b : D → N}
    (eq : ∀ x, b x = a ⟨i x, hin x⟩) :
    letI : MeasurableSpace D := borel D
    letI : MeasurableSpace N := borel N
    MeasurableEmbedding b := by
  let : MeasurableSpace D := borel D
  let : BorelSpace D := ⟨rfl⟩
  let : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  obtain ⟨G, e, _, he⟩ := hi.2
  have hj : Topology.IsEmbedding i := by
    rw [show i = (Subtype.val : G → V) ∘ e from funext fun x => (he x).symm]
    exact Topology.IsEmbedding.subtypeVal.comp e.toHomeomorph.isEmbedding
  have hb : Topology.IsEmbedding b := by
    rw [show b = a ∘ (fun x : D => (⟨i x, hin x⟩ : O)) from funext eq]
    apply ha.comp
    exact (hj.comp (Topology.IsEmbedding.subtypeVal (p := fun x => x ∈ D))).codRestrict _ hin
  apply hb.measurableEmbedding
  obtain ⟨K, hk, heq⟩ := isSigmaCompact_range hb.continuous
  rw [← heq]
  exact MeasurableSet.iUnion fun n => (hk n).measurableSet

end MMPCheck
end
