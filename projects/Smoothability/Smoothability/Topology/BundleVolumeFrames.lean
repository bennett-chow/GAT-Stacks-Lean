/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ComplexVolumeFrame
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
public import Mathlib.Topology.VectorBundle.Constructions

/-! # Continuous determinant-one transition maps from a nonzero complex volume section

The fibre frames normalize original bundle charts. Their transition maps are continuous
on the original overlaps, satisfy the cocycle equation, and have determinant one. This is
an actual structure-group reduction; it does not yet construct a spin lift or identify Wu classes.
-/

public section
noncomputable section

open Bundle Set

namespace Smoothability

variable {B : Type*} [TopologicalSpace B] {E : B → Type*}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (ℂ × ℂ) E)]
  [FiberBundle (ℂ × ℂ) E] [VectorBundle ℂ (ℂ × ℂ) E]
variable (η : ∀ x, E x [⋀^Fin 2]→L[ℂ] ℂ)

/-- The coefficient of the original volume section in an original bundle chart. -/
@[expose] def bundleVolumeCoefficient (e : Trivialization (ℂ × ℂ) (π (ℂ × ℂ) E))
    [e.IsLinear ℂ] (x : B) : ℂ :=
  complexAlternatingLineCoordinate ((η x).compContinuousLinearMap (e.symmL ℂ x))

omit [VectorBundle ℂ (ℂ × ℂ) E] in
/-- On the chart domain, this is exactly the coefficient in its actual fibre equivalence. -/
theorem bundleVolumeCoefficient_eq (e : Trivialization (ℂ × ℂ) (π (ℂ × ℂ) E))
    [e.IsLinear ℂ] (x : B) (hx : x ∈ e.baseSet) :
    bundleVolumeCoefficient η e x =
      complexVolumeCoordinate (η x) (e.continuousLinearEquivAt ℂ x hx) := by
  rw [complexVolumeCoordinate, e.symm_continuousLinearEquivAt_eq' hx]
  rfl

omit [VectorBundle ℂ (ℂ × ℂ) E] in
/-- Nonzero volume gives a nonzero coefficient throughout every original chart. -/
theorem bundleVolumeCoefficient_ne_zero (hη : ∀ x, η x ≠ 0)
    (e : Trivialization (ℂ × ℂ) (π (ℂ × ℂ) E)) [e.IsLinear ℂ]
    (x : B) (hx : x ∈ e.baseSet) : bundleVolumeCoefficient η e x ≠ 0 := by
  rw [bundleVolumeCoefficient_eq η e x hx]
  exact complexVolumeCoordinate_ne_zero (η x) (hη x) _

/-- Continuity is proved in the original alternating-bundle topology and original chart. -/
theorem continuousOn_bundleVolumeCoefficient
    (hη : Continuous fun x => TotalSpace.mk' ((ℂ × ℂ) [⋀^Fin 2]→L[ℂ] ℂ) x (η x))
    (e : Trivialization (ℂ × ℂ) (π (ℂ × ℂ) E)) [MemTrivializationAtlas e] :
    ContinuousOn (bundleVolumeCoefficient η e) e.baseSet := by
  let : MemTrivializationAtlas (Bundle.Trivial.trivialization B ℂ) := ⟨by simp⟩
  let t := e.continuousAlternatingMap ℂ (Fin 2) (Bundle.Trivial.trivialization B ℂ)
  have ht : ContinuousOn (fun x => (t ⟨x, η x⟩).2) e.baseSet :=
    (t.continuousOn.comp hη.continuousOn (fun x hx => t.mem_source.mpr ⟨hx, mem_univ x⟩)).snd
  have hc := complexAlternatingLineEquiv.continuous.comp_continuousOn ht
  convert hc using 1
  funext x
  simp only [t, Trivialization.continuousAlternatingMap_apply,
    Bundle.Trivial.continuousLinearMapAt_trivialization]
  rfl

/-- A normalized chart is a homeomorphism on the original total-space chart domain. -/
@[expose] def bundleVolumeFrameHomeomorph (hη0 : ∀ x, η x ≠ 0)
    (hη : Continuous fun x => TotalSpace.mk' ((ℂ × ℂ) [⋀^Fin 2]→L[ℂ] ℂ) x (η x))
    (e : Trivialization (ℂ × ℂ) (π (ℂ × ℂ) E)) [MemTrivializationAtlas e] :
    e.source ≃ₜ e.baseSet × (ℂ × ℂ) :=
  e.sourceHomeomorphBaseSetProd.trans (complexCoordinateScaleHomeomorph
    (fun x : e.baseSet => bundleVolumeCoefficient η e x)
    (fun x => bundleVolumeCoefficient_ne_zero η hη0 e x x.property)
    ((continuousOn_bundleVolumeCoefficient η hη e).domRestrict))

/-- The normalized chart keeps the actual base point. -/
theorem bundleVolumeFrameHomeomorph_fst (hη0 : ∀ x, η x ≠ 0)
    (hη : Continuous fun x => TotalSpace.mk' ((ℂ × ℂ) [⋀^Fin 2]→L[ℂ] ℂ) x (η x))
    (e : Trivialization (ℂ × ℂ) (π (ℂ × ℂ) E)) [MemTrivializationAtlas e] (p : e.source) :
    ((bundleVolumeFrameHomeomorph η hη0 hη e p).1 : B) = p.val.proj := by
  simp only [bundleVolumeFrameHomeomorph, Homeomorph.trans_apply,
    Trivialization.sourceHomeomorphBaseSetProd_apply]
  rfl

/-- Its fibre coordinate is exactly the volume-normalized original fibre equivalence. -/
theorem bundleVolumeFrameHomeomorph_snd (hη0 : ∀ x, η x ≠ 0)
    (hη : Continuous fun x => TotalSpace.mk' ((ℂ × ℂ) [⋀^Fin 2]→L[ℂ] ℂ) x (η x))
    (e : Trivialization (ℂ × ℂ) (π (ℂ × ℂ) E)) [MemTrivializationAtlas e] (p : e.source) :
    (bundleVolumeFrameHomeomorph η hη0 hη e p).2 =
      complexVolumeFrame (η p.val.proj) (hη0 p.val.proj)
        (e.continuousLinearEquivAt ℂ p.val.proj (e.mem_source.mp p.property)) p.val.2 := by
  simp only [bundleVolumeFrameHomeomorph, Homeomorph.trans_apply,
    Trivialization.sourceHomeomorphBaseSetProd_apply]
  change (bundleVolumeCoefficient η e p.val.proj * (e p.val).2.1, (e p.val).2.2) = _
  rw [bundleVolumeCoefficient_eq η e p.val.proj (e.mem_source.mp p.property)]
  rfl

/-- Transition operator between the original chart frames normalized by the volume section. -/
@[expose] def bundleVolumeTransition
    (e f : Trivialization (ℂ × ℂ) (π (ℂ × ℂ) E)) [e.IsLinear ℂ] [f.IsLinear ℂ]
    (x : B) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  (complexFirstCoordinateScaleMap (bundleVolumeCoefficient η f x)).comp
    ((e.coordChangeL ℂ f x).toContinuousLinearMap.comp
      (complexFirstCoordinateScaleMap (bundleVolumeCoefficient η e x)⁻¹))

omit [VectorBundle ℂ (ℂ × ℂ) E] in
/-- On the overlap this operator is the transition between actual normalized fibre frames. -/
theorem bundleVolumeTransition_eq (hη : ∀ x, η x ≠ 0)
    (e f : Trivialization (ℂ × ℂ) (π (ℂ × ℂ) E)) [e.IsLinear ℂ] [f.IsLinear ℂ]
    (x : B) (hx : x ∈ e.baseSet ∩ f.baseSet) :
    bundleVolumeTransition η e f x = (ContinuousLinearEquiv.toContinuousLinearMap
      ((complexVolumeFrame (η x) (hη x) (e.continuousLinearEquivAt ℂ x hx.1)).symm.trans
        (complexVolumeFrame (η x) (hη x) (f.continuousLinearEquivAt ℂ x hx.2)))) := by
  rw [bundleVolumeTransition, bundleVolumeCoefficient_eq η e x hx.1,
    bundleVolumeCoefficient_eq η f x hx.2,
    ← e.comp_continuousLinearEquivAt_eq_coord_change f hx]
  rfl

/-- The normalized transition operators are continuous on the actual overlaps. -/
theorem continuousOn_bundleVolumeTransition (hη0 : ∀ x, η x ≠ 0)
    (hη : Continuous fun x => TotalSpace.mk' ((ℂ × ℂ) [⋀^Fin 2]→L[ℂ] ℂ) x (η x))
    (e f : Trivialization (ℂ × ℂ) (π (ℂ × ℂ) E))
    [MemTrivializationAtlas e] [MemTrivializationAtlas f] :
    ContinuousOn (bundleVolumeTransition η e f) (e.baseSet ∩ f.baseSet) := by
  have he : ContinuousOn (bundleVolumeCoefficient η e) (e.baseSet ∩ f.baseSet) :=
    (continuousOn_bundleVolumeCoefficient η hη e).mono inter_subset_left
  have hf : ContinuousOn (bundleVolumeCoefficient η f) (e.baseSet ∩ f.baseSet) :=
    (continuousOn_bundleVolumeCoefficient η hη f).mono inter_subset_right
  have hi := he.inv₀ (fun x hx => bundleVolumeCoefficient_ne_zero η hη0 e x hx.1)
  exact (continuous_complexFirstCoordinateScaleMap.comp_continuousOn hf).clm_comp
    ((continuousOn_coordChange ℂ e f).clm_comp
      (continuous_complexFirstCoordinateScaleMap.comp_continuousOn hi))

omit [VectorBundle ℂ (ℂ × ℂ) E] in
/-- Every actual normalized overlap operator has complex determinant one. -/
theorem bundleVolumeTransition_det (hη : ∀ x, η x ≠ 0)
    (e f : Trivialization (ℂ × ℂ) (π (ℂ × ℂ) E)) [e.IsLinear ℂ] [f.IsLinear ℂ]
    (x : B) (hx : x ∈ e.baseSet ∩ f.baseSet) :
    LinearMap.det (bundleVolumeTransition η e f x).toLinearMap = 1 := by
  rw [bundleVolumeTransition_eq η hη e f x hx]
  exact complexVolumeFrame_transition_det (η x) (hη x) _ _

omit [VectorBundle ℂ (ℂ × ℂ) E] in
/-- Normalized transition maps satisfy the genuine cocycle equation on triple overlaps. -/
theorem bundleVolumeTransition_comp (hη : ∀ x, η x ≠ 0)
    (e f g : Trivialization (ℂ × ℂ) (π (ℂ × ℂ) E))
    [e.IsLinear ℂ] [f.IsLinear ℂ] [g.IsLinear ℂ]
    (x : B) (he : x ∈ e.baseSet) (hf : x ∈ f.baseSet) (hg : x ∈ g.baseSet) :
    (bundleVolumeTransition η f g x).comp (bundleVolumeTransition η e f x) =
      bundleVolumeTransition η e g x := by
  rw [bundleVolumeTransition_eq η hη e f x ⟨he, hf⟩,
    bundleVolumeTransition_eq η hη f g x ⟨hf, hg⟩,
    bundleVolumeTransition_eq η hη e g x ⟨he, hg⟩]
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply]

end Smoothability
