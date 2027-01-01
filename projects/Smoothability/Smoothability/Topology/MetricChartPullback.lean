/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OrientedMetricBundleChart
public import Smoothability.Topology.CechCoveredPullback
public import Smoothability.Topology.SpinCoverRefinement
public import Mathlib.Topology.VectorBundle.Constructions

/-! # Pullback and refinement of original oriented metric charts

The chart is pulled back using the original pullback-bundle topology. Its metric
and orientation laws follow from the original chart laws. The actual coordinates,
frames, SO transitions, and continuous Čech cochains retain their original formulas.
Refining the cover only reindexes the original charts; it does not replace the
original bundle by an identity pullback or supply transition compatibility as data.
-/

public section
noncomputable section

open Bundle TopologicalSpace TauCeti
open scoped Bundle

namespace Smoothability

/-- The pullback fibres retain the original additive groups as a family instance. -/
local instance pullbackAddCommGroupFamily {B X : Type} (E : B → Type)
    [∀ x, AddCommGroup (E x)] (f : X → B) :
    ∀ x, AddCommGroup ((f *ᵖ E) x) := fun x => inferInstanceAs (AddCommGroup (E (f x)))

/-- The pullback fibres retain the original real modules as a family instance. -/
local instance pullbackModuleFamily {B X : Type} (E : B → Type)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] (f : X → B) :
    ∀ x, Module ℝ ((f *ᵖ E) x) := fun x => inferInstanceAs (Module ℝ (E (f x)))

variable {B X : Type} [TopologicalSpace B] [TopologicalSpace X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]

/-- Pulling back a linear trivialization retains its actual continuous linear map
on the original fibre over the image point. -/
theorem _root_.Bundle.Trivialization.continuousLinearEquivAt_pullback
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] (f : C(X, B))
    (x : X) (hx : x ∈ (e.pullback f).baseSet) :
    (e.pullback f).continuousLinearEquivAt ℝ x hx =
      e.continuousLinearEquivAt ℝ (f x) hx := by
  apply ContinuousLinearEquiv.ext
  rfl

namespace OrientedMetricBundleChart

variable {P : ∀ x, QuadraticForm ℝ (E x)}
  {oE : ∀ x, Orientation ℝ (E x) (Fin 4)}

local notation "V₄" => Fin 4 → ℝ

/-- Pull back an original oriented metric chart along an arbitrary continuous map.
The model map is unchanged; the fibre form and orientation are the original ones at `f x`. -/
@[expose] def pullback (e : OrientedMetricBundleChart F E P oE) (f : C(X, B)) :
    OrientedMetricBundleChart F ((f : X → B) *ᵖ E)
      (fun x => P (f x)) (fun x => oE (f x)) where
  chart := e.chart.pullback f
  model := e.model
  metric := by
    intro x hx v
    rw [Trivialization.continuousLinearEquivAt_pullback]
    exact e.metric (f x) hx v
  orientation := by
    intro x hx
    rw [Trivialization.continuousLinearEquivAt_pullback]
    exact e.orientation (f x) hx

/-- The pulled-back chart has exactly the inverse image of the original chart domain. -/
@[simp] theorem pullback_baseSet (e : OrientedMetricBundleChart F E P oE)
    (f : C(X, B)) : (e.pullback f).chart.baseSet = f ⁻¹' e.chart.baseSet := rfl

/-- The model normalization in the pullback chart is exactly the original model map. -/
@[simp] theorem pullback_model (e : OrientedMetricBundleChart F E P oE)
    (f : C(X, B)) : (e.pullback f).model = e.model := rfl

/-- The actual normalized coordinate equivalence of a pulled-back chart is unchanged. -/
theorem coordinates_pullback (e : OrientedMetricBundleChart F E P oE)
    (f : C(X, B)) (x : X) (hx : x ∈ (e.pullback f).chart.baseSet) :
    (e.pullback f).coordinates x hx = e.coordinates (f x) hx := by
  change ((e.chart.pullback f).continuousLinearEquivAt ℝ x hx).trans e.model = _
  exact congrArg (fun l : E (f x) ≃L[ℝ] F => l.trans e.model)
    (e.chart.continuousLinearEquivAt_pullback f x hx)

/-- Original vector evaluations obey the exact pullback coordinate equation. -/
theorem coordinates_pullback_apply (e : OrientedMetricBundleChart F E P oE)
    (f : C(X, B)) (x : X) (hx : x ∈ (e.pullback f).chart.baseSet)
    (v : ((f : X → B) *ᵖ E) x) :
    (e.pullback f).coordinates x hx v = e.coordinates (f x) hx v := by
  exact congrArg (fun c : E (f x) ≃L[ℝ] V₄ => c v)
    (coordinates_pullback e f x hx)

/-- The inverse coordinate map is the same actual oriented fibre isometry after pullback. -/
theorem frame_pullback (e : OrientedMetricBundleChart F E P oE)
    (f : C(X, B)) (x : X) (hx : x ∈ (e.pullback f).chart.baseSet) :
    ((e.pullback f).frame ⟨x, hx⟩).frame = (e.frame ⟨f x, hx⟩).frame := by
  have ext (a b : (realCliffordForm 4 0).IsometryEquiv (P (f x)))
      (h : a.toLinearEquiv = b.toLinearEquiv) : a = b := by
    cases a
    cases b
    cases h
    rfl
  apply ext
  exact congrArg (fun c : E (f x) ≃L[ℝ] V₄ => c.toLinearEquiv.symm)
    (coordinates_pullback e f x hx)

/-- Lifting an evaluated pullback frame to the original total space gives the
original frame evaluation, with the original base map on its first coordinate. -/
theorem lift_frame_pullback (e : OrientedMetricBundleChart F E P oE)
    (f : C(X, B)) (x : X) (hx : x ∈ (e.pullback f).chart.baseSet) (v : V₄) :
    Pullback.lift (f : X → B)
        (TotalSpace.mk' F x (((e.pullback f).frame ⟨x, hx⟩).frame.toLinearEquiv v)) =
      TotalSpace.mk' F (f x) ((e.frame ⟨f x, hx⟩).frame v) := by
  exact congrArg (fun w : E (f x) => TotalSpace.mk' F (f x) w)
    (congrArg (fun c : E (f x) ≃L[ℝ] V₄ => c.symm v) (coordinates_pullback e f x hx))

/-- Pullback preserves the actual special orthogonal transition element, including
its action on the original normalized fibre coordinates. -/
theorem transition_pullback (e d : OrientedMetricBundleChart F E P oE)
    (f : C(X, B)) (x : X) (he : x ∈ (e.pullback f).chart.baseSet)
    (hd : x ∈ (d.pullback f).chart.baseSet) :
    (e.pullback f).transition (d.pullback f) x he hd = e.transition d (f x) he hd := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  change (d.pullback f).coordinates x hd (((e.pullback f).coordinates x he).symm v) =
    d.coordinates (f x) hd ((e.coordinates (f x) he).symm v)
  exact congrArg₂ (fun (c d : E (f x) ≃L[ℝ] V₄) => d (c.symm v))
    (coordinates_pullback e f x he) (coordinates_pullback d f x hd)

section CoveredPullback

variable {ι κ : Type}
  (U : ι → Opens B) (e : ι → OrientedMetricBundleChart F E P oE)
  (he : ∀ i, (U i : Set B) ⊆ (e i).chart.baseSet)
  (W : κ → Opens X) (f : C(X, B)) (r : κ → ι)
  (hf : ∀ j, Set.MapsTo f (W j) (U (r j)))

/-- The transition cochain of the actual pulled-back charts equals the covered
pullback of the original transition cochain. Coverage is unnecessary for this identity. -/
theorem transitionCochain_coveredPullback :
    transitionCochain W (fun j => (e (r j)).pullback f)
        (fun j _ hx => he (r j) (hf j hx)) =
      cechCoveredPullback (fun j => (W j : Set X)) (fun i => (U i : Set B))
        f r hf 1 (transitionCochain U e he) := by
  funext a
  apply ContinuousMap.ext
  intro x
  exact transition_pullback (e (r (a 0))) (e (r (a 1))) f x.val
    (he _ (hf _ (x.property 0))) (he _ (hf _ (x.property 1)))

/-- The inverse-image cover gives the original pullback transition cochain, with
the identity on chart indices and no supplied transition-comparison hypothesis. -/
theorem transitionCochain_pullback :
    transitionCochain (fun i => Opens.comap f (U i)) (fun i => (e i).pullback f)
        (fun i _ hx => he i hx) =
      cechCoveredPullback (fun i => ((Opens.comap f (U i) : Opens X) : Set X))
        (fun i => (U i : Set B)) f id (fun _ _ hx => hx) 1
          (transitionCochain U e he) :=
  transitionCochain_coveredPullback U e he (fun i => Opens.comap f (U i))
    f id (fun _ _ hx => hx)

end CoveredPullback

section Refinement

variable {ι κ : Type}
  (U : ι → Opens B) (e : ι → OrientedMetricBundleChart F E P oE)
  (he : ∀ i, (U i : Set B) ⊆ (e i).chart.baseSet)
  (W : κ → Opens B) (r : κ → ι) (hr : ∀ j, (W j : Set B) ⊆ U (r j))

/-- Reindexing the original charts along an actual refinement gives the original
covered restriction cochain on the same original vector bundle. -/
theorem transitionCochain_refinement :
    transitionCochain W (fun j => e (r j)) (fun j _ hx => he (r j) (hr j hx)) =
      cechCoveredPullback (fun j => (W j : Set B)) (fun i => (U i : Set B))
        (ContinuousMap.id B) r hr 1 (transitionCochain U e he) := by
  funext a
  apply ContinuousMap.ext
  intro x
  rfl

/-- The refinement used by the genuine Spin obstruction criterion has exactly the
transition cochain of the reindexed original metric charts. -/
theorem transitionCochain_spinCoverRefinement
    (D : SpinCoverRefinement U 4 (transitionCochain U e he)) :
    transitionCochain D.cover (fun x => e (D.index x))
        (fun x _ hx => he (D.index x) (D.subset x hx)) = D.transitions :=
  transitionCochain_refinement U e he D.cover D.index D.subset

end Refinement
end OrientedMetricBundleChart
end Smoothability
