/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.LinearAlgebra.Orientation
public import Mathlib.Topology.FiberBundle.Basic

/-! # The intrinsic space of oriented metric frames

A frame is an actual quadratic isometry onto a fibre with the specified orientation. The total
space has the evaluation topology inherited from the original bundle: its base point and each
of its evaluated vectors vary continuously. This definition uses no chosen local frames or
transition functions.
-/

public section
noncomputable section
open Bundle Topology

namespace Smoothability
variable {ι R V B : Type*}
  [CommRing R] [PartialOrder R] [IsStrictOrderedRing R]
  [AddCommGroup V] [Module R V]
  (F : Type*) (E : B → Type*) [∀ x, AddCommGroup (E x)] [∀ x, Module R (E x)]
  (Q : QuadraticForm R V) (P : ∀ x, QuadraticForm R (E x))
  (o : Orientation R V ι) (oE : ∀ x, Orientation R (E x) ι)

/-- An oriented metric frame of an original bundle fibre, together with its base point.
The model fibre `F` specifies the original bundle total space used in the evaluation topology. -/
structure OrientedMetricFrame (F : Type*) (E : B → Type*)
    [∀ x, AddCommGroup (E x)] [∀ x, Module R (E x)]
    (Q : QuadraticForm R V) (P : ∀ x, QuadraticForm R (E x))
    (o : Orientation R V ι) (oE : ∀ x, Orientation R (E x) ι) where
  /-- The base point of the frame. -/
  proj : B
  /-- The actual isometric linear isomorphism onto the original fibre. -/
  frame : Q.IsometryEquiv (P proj)
  /-- The frame carries the specified source orientation to the specified fibre orientation. -/
  map_orientation : Orientation.map ι frame.toLinearEquiv o = oE proj

namespace OrientedMetricFrame
variable {F E Q P o oE}

/-- Frames with the same base point and the same fibre isometry are equal. -/
@[ext] theorem ext {p q : OrientedMetricFrame F E Q P o oE}
    (hb : p.proj = q.proj) (hf : HEq p.frame q.frame) : p = q := by
  cases p
  cases q
  cases hb
  cases hf
  rfl

/-- Record the base point and all original-bundle evaluations of an oriented metric frame. -/
@[expose] def evaluation (p : OrientedMetricFrame F E Q P o oE) :
    B × (V → TotalSpace F E) :=
  (p.proj, fun v => ⟨p.proj, p.frame v⟩)

/-- The base point and vector evaluations determine an oriented metric frame uniquely. -/
theorem evaluation_injective :
    Function.Injective (evaluation : OrientedMetricFrame F E Q P o oE → _) := by
  rintro ⟨x, f, hf⟩ ⟨y, g, hg⟩ he
  have hxy : x = y := congrArg Prod.fst he
  subst y
  have hfg : f = g := by
    apply DFunLike.ext
    intro v
    have hv := congrFun (congrArg Prod.snd he) v
    exact TotalSpace.mk_injective x hv
  subst g
  rfl

variable [TopologicalSpace B] [TopologicalSpace (TotalSpace F E)]

/-- The intrinsic evaluation topology on oriented metric frames of the original bundle. -/
instance : TopologicalSpace (OrientedMetricFrame F E Q P o oE) :=
  TopologicalSpace.induced evaluation inferInstance

/-- The frame space is a subspace of the base and its original-bundle vector evaluations. -/
theorem isEmbedding_evaluation :
    IsEmbedding (evaluation : OrientedMetricFrame F E Q P o oE → _) :=
  evaluation_injective.isEmbedding_induced

/-- The intrinsic frame projection is continuous. -/
theorem continuous_proj : Continuous (fun p : OrientedMetricFrame F E Q P o oE => p.proj) :=
  continuous_fst.comp isEmbedding_evaluation.continuous

/-- Evaluation at a fixed vector is continuous in the original bundle total space. -/
theorem continuous_eval (v : V) :
    Continuous (fun p : OrientedMetricFrame F E Q P o oE =>
      (⟨p.proj, p.frame v⟩ : TotalSpace F E)) :=
  (continuous_apply v).comp (continuous_snd.comp isEmbedding_evaluation.continuous)

/-- Continuity into the intrinsic frame space is exactly continuity of the base and evaluations. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X]
    (f : X → OrientedMetricFrame F E Q P o oE) :
    Continuous f ↔ Continuous (fun x => (f x).proj) ∧
      ∀ v : V, Continuous (fun x =>
        (⟨(f x).proj, (f x).frame v⟩ : TotalSpace F E)) := by
  rw [isEmbedding_evaluation.continuous_iff]
  constructor
  · intro h
    exact ⟨h.fst, fun v => (continuous_apply v).comp h.snd⟩
  · rintro ⟨hb, hv⟩
    exact hb.prodMk (continuous_pi hv)

/-- Hausdorff original base and bundle topologies give a Hausdorff intrinsic frame space. -/
instance instT2Space [T2Space B] [T2Space (TotalSpace F E)] :
    T2Space (OrientedMetricFrame F E Q P o oE) :=
  isEmbedding_evaluation.t2Space

end OrientedMetricFrame
end Smoothability
