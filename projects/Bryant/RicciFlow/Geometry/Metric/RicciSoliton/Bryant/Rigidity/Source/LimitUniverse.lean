/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.PointedLimits
import RicciFlow.Bamler.MetricFlow.ComparisonAmbient
import Mathlib.Logic.Small.Set

/-! # The ambient universe of a blow-up sequence

At each correspondence time the union of the images of the sequence and its limit
has a carrier in the flow universe. Distances and all windowed transport comparisons
are unchanged after restriction to that union. This is the sequence analogue of
Bamler.MetricFlow.Correspondence.exists_binary_model.
-/

noncomputable section
open Set Filter Bamler
open scoped Topology
namespace BryantBlueprint
universe u v w
namespace LimitUniverse

/-- Separable metric slices and second-countable Hausdorff manifolds can be represented
in any universe: the sequence of basic open neighborhoods distinguishes their points. -/
theorem small_carrier (X : Type v) [TopologicalSpace X] [SecondCountableTopology X] [T0Space X] :
    Small.{u} X := by
  let e (x : X) : Set (TopologicalSpace.countableBasis X) := {U | x ∈ U.val}
  let : Small.{u} (TopologicalSpace.countableBasis X) := Countable.toSmall _
  apply small_of_injective.{u} (f := e)
  intro x y h
  apply (TopologicalSpace.isBasis_countableBasis X).eq_iff.mpr
  exact fun U hU => Set.ext_iff.mp h ⟨U, hU⟩

/-- Metric flow slices have separable metric spaces as carriers. -/
theorem small_slice {J : Set ℝ} (G : MetricFlow.{v} J) (t : J) : Small.{u} (G.Slice t) :=
  small_carrier (G.Slice t)

variable {ι : Type w} [Small.{u} ι] {I : ι → Set ℝ}
  {F : ∀ i, MetricFlow.{u} (I i)} {A : Set ℝ}
  (C : MetricFlow.Correspondence.{u, v} F A)

/-- Embedded points at the given time, allowing a source with no embedding at that time. -/
private def imageAt (i : ι) (t : A) : Set (C.Space t) := by
  classical
  exact if h : t.val ∈ C.times i then range (C.embedding i ⟨t, h⟩) else ∅

private instance (i : ι) (t : A) : Small.{u} (imageAt C i t) := by
  classical
  unfold imageAt
  split <;> infer_instance

/-- A small indexed family only needs ambient slices in the same universe as its flows. -/
theorem exists_model : ∃ D : MetricFlow.Correspondence.{u, u} F A,
    (∀ i, D.times i = C.times i) ∧ Nonempty (D.AmbientEmbedding C) := by
  classical
  let S (t : A) := ⋃ i, imageAt C i t
  let (t : A) : Small.{u} (S t) := inferInstanceAs (Small.{u} ↥(⋃ i, imageAt C i t))
  let T (t : A) := Shrink.{u} (S t)
  let e (t : A) : T t ≃ S t := (equivShrink (S t)).symm
  let (t : A) : MetricSpace (T t) := MetricSpace.induced (e t) (e t).injective inferInstance
  let f (t : A) : T t ≃ᵢ S t := { e t with isometry_toFun := fun _ _ => rfl }
  let a (i : ι) (t : C.times i) (x : (F i).Slice ⟨t, C.subset_domain i t.2⟩) :
      T ⟨t, C.subset_ambient i t.2⟩ :=
    (f _).symm ⟨C.embedding i t x, mem_iUnion.mpr ⟨i, by simp [imageAt, t.2]⟩⟩
  have ha (i : ι) (t : C.times i) : Isometry (a i t) :=
    (f _).symm.isometry.comp (fun x y => C.isometry_embedding i t x y)
  let D : MetricFlow.Correspondence.{u, u} F A :=
    ⟨T, inferInstance, C.times, C.subset_domain, C.subset_ambient, a, ha⟩
  refine ⟨D, fun _ => rfl, ⟨?_⟩⟩
  exact {
    times_subset := fun _ => Subset.rfl
    map := fun t x => (f t x : C.Space t)
    isometry_map := fun t => isometry_subtype_coe.comp (f t).isometry
    map_embedding := fun _ _ _ => congrArg Subtype.val ((f _).apply_symm_apply _) }

end LimitUniverse

/-- A correspondence of any ambient universe witnessing compact-interval convergence
gives precisely the convergence used for finite-time blow-ups. -/
theorem FConvergesOnCompactIntervals.of_anyAmbient {I : ℕ → Set ℝ} {J A : Set ℝ}
    {P : ∀ n, MetricFlowPair.{u} (I n)} {Q : MetricFlowPair.{u} J}
    (C : MetricFlow.Correspondence.{u, v} (fun i => (limitFamily P Q i).flow) A)
    (h : MetricFlowPair.ConvergesWithinOnCompacts (limitFamily P Q) C ∅) :
    FConvergesOnCompactIntervals P Q := by
  obtain ⟨D, htime, ⟨e⟩⟩ := LimitUniverse.exists_model C
  refine ⟨A, D, (MetricFlowPair.convergesWithinOnCompacts_iff _ _ _).mpr ?_⟩
  intro a b hab
  obtain ⟨hnull, hincl, hlim⟩ := (MetricFlowPair.convergesWithinOnCompacts_iff _ _ _).mp h a b hab
  refine ⟨hnull, hincl, hlim.congr fun n => ?_⟩
  let hW : A ∩ Icc a b ⊆ A := inter_subset_left
  exact (e.restrictTime hW).fDistanceWithin_eq (fun i =>
    inter_subset_inter_left _ (htime i).symm.subset)

end BryantBlueprint
