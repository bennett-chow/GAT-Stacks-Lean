/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.UpperCorrection

/-! # Extending a bounded potential in local primitives

The geometric classes of plurisubharmonic functions on the local
sets and the local extension theorem are inputs. The scalar extension
is constructed once, with no compatibility assumption on a list of
preassigned extensions.
-/

open Set Filter
open scoped Topology

namespace Real

variable {X Y I : Type*} [TopologicalSpace Y]

/-- A cover by local backgrounds. The local tests are sets of
functions on the indicated domains, so no exterior data enter them. -/
structure PotentialCover (i : X → Y) (I : Type*) where
  /-- Patches on the ambient space. -/
  U : I → Set Y
  /-- Each patch is open. -/
  opened : ∀ j, IsOpen (U j)
  /-- Together they cover the space. -/
  covers : ∀ y, ∃ j, y ∈ U j
  /-- Local primitives, with arbitrary values off the patch. -/
  primitive : I → Y → ℝ
  /-- Only continuity inside the patch is required. -/
  continuous : ∀ j, ContinuousOn (primitive j) (U j)
  /-- The local plurisubharmonic class on the regular part. -/
  regular : ∀ j, Set ((i ⁻¹' U j) → ℝ)
  /-- The local plurisubharmonic class on the whole patch. -/
  ambient : ∀ j, Set (U j → ℝ)

namespace PotentialCover

variable {i : X → Y} (C : PotentialCover i I)

/-- The bounded class in the continuity criterion, described
using the ambient tests with local primitives. -/
def admissible : Set (Y → ℝ) :=
  {w | (∃ a b, ∀ y, w y ∈ Icc a b) ∧ UpperSemicontinuous w ∧
    ∀ j, (fun y : C.U j => w y + C.primitive j y) ∈ C.ambient j}

/-- Local analytic input in the form used for Demailly's theorem
on a locally irreducible space. It acts on the corrected function. -/
def ExtendsLocal : Prop :=
  ∀ j, ∀ f : X → ℝ, (fun z : i ⁻¹' C.U j => f z) ∈ C.regular j →
    (∀ y ∈ C.U j, ∃ M, ∀ᶠ z in comap i (𝓝 y), f z ≤ M) →
    (fun y : C.U j => regularUpper i f y) ∈ C.ambient j

variable {C} [TopologicalSpace X] {a b : ℝ} {u : X → ℝ}

/-- On each patch the canonical scalar extension gives exactly
the ambient potential produced by local extension. -/
theorem ExtendsLocal.corrected (e : C.ExtendsLocal) (di : IsDenseInducing i)
    (bound : ∀ x, u x ∈ Icc a b) (j : I)
    (reg : (fun z : i ⁻¹' C.U j => u z + C.primitive j (i z)) ∈ C.regular j) :
    (fun y : C.U j => regularUpper i u y + C.primitive j y) ∈ C.ambient j := by
  have c : ∀ y ∈ C.U j, ContinuousAt (C.primitive j) y :=
    fun _ hy => (C.continuous j).continuousAt ((C.opened j).mem_nhds hy)
  have ext := e j (u + C.primitive j ∘ i) reg
    (fun y hy => regular_local_bound (fun x => (bound x).2) (c y hy) i)
  have same : (fun y : C.U j => regularUpper i (u + C.primitive j ∘ i) y) =
      fun y : C.U j => regularUpper i u y + C.primitive j y :=
    funext fun y => regularUpper_add di bound (c y y.property)
  rwa [same] at ext

/-- The extension is admissible, equals the given function on the
regular part and satisfies the original bounds everywhere. -/
theorem ExtendsLocal.extend (e : C.ExtendsLocal) (di : IsDenseInducing i)
    (bound : ∀ x, u x ∈ Icc a b) (cu : Continuous u)
    (reg : ∀ j, (fun z : i ⁻¹' C.U j => u z + C.primitive j (i z)) ∈ C.regular j) :
    regularUpper i u ∈ C.admissible ∧ regularUpper i u ∘ i = u ∧
      ∀ y, regularUpper i u y ∈ Icc a b := by
  have h := regularUpper_bounds di bound
  exact ⟨⟨⟨a, b, h⟩, regularUpper_usc di bound, fun j => e.corrected di bound j (reg j)⟩,
    regularUpper_comp di cu, h⟩

end PotentialCover
end Real
