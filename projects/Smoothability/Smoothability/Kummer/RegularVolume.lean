/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.TorusVolume
public import Smoothability.Kummer.TorusSmoothLifts
public import Smoothability.Kummer.TorusTranslations

/-! # Descent of the actual complex volume form to the regular torus quotient -/

public section
noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace Smoothability.Kummer

local notation "I" => 𝓘(ℂ, ℂ × ℂ)
open ComplexTwoForm

/-- The actual torus involution preserves its holomorphic volume form. -/
theorem torusVolumeForm_negation : pullback (fun x : Torus => -x) torusVolumeForm =
    torusVolumeForm := by
  apply pullback_injective torusProjection isLocalDiffeomorph_torusProjection
    torusProjection_surjective
  have hπ := contMDiff_torusProjection.mdifferentiable (by simp)
  have hn := contMDiff_torus_neg.mdifferentiable (by simp)
  have hv : MDifferentiable I I (fun z : ℂ × ℂ => -z) :=
    (contDiff_neg : ContDiff ℂ ∞ (fun z : ℂ × ℂ => -z)).contMDiff.mdifferentiable (by simp)
  rw [← pullback_comp _ _ hπ hn]
  have he : (fun x : Torus => -x) ∘ torusProjection =
      torusProjection ∘ (fun z : ℂ × ℂ => -z) := funext fun z => (map_neg torusProjection z).symm
  rw [he, pullback_comp _ _ hv hπ, torusVolumeForm_pullback, pullback_complexArea_negation]

/-- Every element of the original sign action preserves the volume form. -/
theorem torusVolumeForm_smul (g : ℤˣ) : pullback (fun x : Torus => g • x) torusVolumeForm =
    torusVolumeForm := by
  rcases Int.isUnit_iff.mp g.isUnit with h | h
  · simp only [Units.smul_def, h, one_smul]
    exact pullback_id _
  · simpa only [Units.smul_def, h, neg_one_smul] using torusVolumeForm_negation

/-- Restriction to the original free torus locus, through its actual inclusion derivative. -/
@[expose] def freeTorusVolumeForm : ComplexTwoForm FreeTorus :=
  pullback (Subtype.val : FreeTorus → Torus) torusVolumeForm

theorem freeTorusVolumeForm_isHolomorphic : freeTorusVolumeForm.IsHolomorphic :=
  torusVolumeForm_isHolomorphic.pullback _ isLocalDiffeomorph_freeTorusVal.contMDiff

theorem freeTorusVolumeForm_ne_zero (x : FreeTorus) : freeTorusVolumeForm x ≠ 0 :=
  pullback_ne_zero _ isLocalDiffeomorph_freeTorusVal _ x (torusVolumeForm_ne_zero x.1)

/-- The original free sign action preserves the restricted form. -/
theorem freeTorusVolumeForm_smul (g : ℤˣ) :
    pullback (fun x : FreeTorus => g • x) freeTorusVolumeForm = freeTorusVolumeForm := by
  have hg : ContMDiff I I ∞ (fun x : FreeTorus => g • x) := contMDiff_const_smul g
  have ht : ContMDiff I I ∞ (fun x : Torus => g • x) := contMDiff_const_smul g
  have hi := isLocalDiffeomorph_freeTorusVal.mdifferentiable (by simp)
  rw [freeTorusVolumeForm, ← pullback_comp _ _ (hg.mdifferentiable (by simp)) hi]
  have he : (Subtype.val : FreeTorus → Torus) ∘ (fun x : FreeTorus => g • x) =
      (fun x : Torus => g • x) ∘ (Subtype.val : FreeTorus → Torus) := rfl
  rw [he, pullback_comp _ _ hi (ht.mdifferentiable (by simp)), torusVolumeForm_smul]

/-- Fibrewise compatibility for the actual free quotient projection. -/
theorem freeQuotientVolume_compatible :
    Compatible (Quotient.mk (MulAction.orbitRel ℤˣ FreeTorus))
      isLocalDiffeomorph_freeTorusQuotientMk freeTorusVolumeForm := by
  intro x y h
  obtain ⟨g, hg⟩ := Quotient.exact h
  have hT : ContMDiff I I ∞ (fun z : FreeTorus => g⁻¹ • z) := contMDiff_const_smul g⁻¹
  have hF : (Quotient.mk (MulAction.orbitRel ℤˣ FreeTorus)) ∘ (fun z => g⁻¹ • z) =ᶠ[𝓝 x]
      Quotient.mk (MulAction.orbitRel ℤˣ FreeTorus) :=
    Eventually.of_forall fun _ => MulAction.orbitRel.Quotient.quotient_smul_eq
  exact pushAt_eq_of_local_comparison_at _ isLocalDiffeomorph_freeTorusQuotientMk
    _ isLocalDiffeomorph_freeTorusQuotientMk freeTorusVolumeForm freeTorusVolumeForm
    (fun z => g⁻¹ • z) x y (hT.mdifferentiableAt (by simp)) hF
    (congrFun (freeTorusVolumeForm_smul g⁻¹) x)
    (by simpa only [inv_smul_smul] using congrArg (fun z => g⁻¹ • z) hg.symm) h

/-- The actual holomorphic two-form on the regular sign quotient. -/
@[expose] def freeQuotientVolumeForm : ComplexTwoForm FreeTorusQuotient :=
  descend (Quotient.mk (MulAction.orbitRel ℤˣ FreeTorus))
    isLocalDiffeomorph_freeTorusQuotientMk Quotient.mk_surjective freeTorusVolumeForm

theorem freeQuotientVolumeForm_pullback :
    pullback (Quotient.mk (MulAction.orbitRel ℤˣ FreeTorus)) freeQuotientVolumeForm =
      freeTorusVolumeForm :=
  pullback_descend _ _ _ _ freeQuotientVolume_compatible

theorem freeQuotientVolumeForm_isHolomorphic : freeQuotientVolumeForm.IsHolomorphic :=
  isHolomorphic_descend _ _ _ _ freeQuotientVolume_compatible freeTorusVolumeForm_isHolomorphic

theorem freeQuotientVolumeForm_ne_zero (x : FreeTorusQuotient) :
    freeQuotientVolumeForm x ≠ 0 :=
  descend_ne_zero _ _ _ _ freeQuotientVolume_compatible freeTorusVolumeForm_ne_zero x

/-- Pullback through a local torus lift computes the descended form. -/
theorem freeQuotientVolume_of_torusLift
    {M : Type*} [TopologicalSpace M] [ChartedSpace (ℂ × ℂ) M]
    {f : M → FreeTorusQuotient} {g : M → Torus} {x : M}
    (hg : ContMDiffAt I I ∞ g x)
    (he : ∀ᶠ y in 𝓝 x, torusQuotientMk (g y) = freeTorusQuotientInclusion (f y)) :
    pullback f freeQuotientVolumeForm x = pullback g torusVolumeForm x := by
  let t : FreeTorus := ⟨g x, mem_freeTorus_of_quotient_eq (g x) (f x) he.self_of_nhds⟩
  let hv := isLocalDiffeomorph_freeTorusVal t
  let w : M → FreeTorus := hv.localInverse ∘ g
  have hw : ContMDiffAt I I ∞ w x := hv.contMDiffAt_localInverse.comp x hg
  have hr : (Subtype.val : FreeTorus → Torus) ∘ w =ᶠ[𝓝 x] g :=
    hv.localInverse_eventuallyEq_right.comp_tendsto hg.continuousAt
  have hq : (Quotient.mk (MulAction.orbitRel ℤˣ FreeTorus)) ∘ w =ᶠ[𝓝 x] f := by
    filter_upwards [he, hr] with y hy hyr
    apply freeTorusQuotientInclusion_injective
    exact (freeTorusQuotientInclusion_mk (w y)).trans
      ((congrArg torusQuotientMk hyr).trans hy)
  calc
    pullback f freeQuotientVolumeForm x =
        pullback ((Quotient.mk (MulAction.orbitRel ℤˣ FreeTorus)) ∘ w)
          freeQuotientVolumeForm x := (pullback_congr_at hq _).symm
    _ = pullback w freeTorusVolumeForm x := by
      rw [pullback_comp_at _ _ (hw.mdifferentiableAt (by simp))
        (isLocalDiffeomorph_freeTorusQuotientMk.contMDiff.mdifferentiableAt (by simp)),
        freeQuotientVolumeForm_pullback]
    _ = pullback ((Subtype.val : FreeTorus → Torus) ∘ w) torusVolumeForm x := by
      rw [pullback_comp_at _ _ (hw.mdifferentiableAt (by simp))
        (isLocalDiffeomorph_freeTorusVal.contMDiff.mdifferentiableAt (by simp))]
      rfl
    _ = pullback g torusVolumeForm x := pullback_congr_at hr _

/-- Translation of the original vector covering leaves its area form unchanged. -/
theorem torusVolumeForm_centered (a : Torus) :
    pullback (fun z : ℂ × ℂ => a + torusProjection z) torusVolumeForm =
      const complexAreaForm := by
  obtain ⟨c, rfl⟩ := torusProjection_surjective a
  have he : (fun z : ℂ × ℂ => torusProjection c + torusProjection z) =
      torusProjection ∘ (fun z => z + c) := by
    funext z
    simp only [Function.comp_apply, map_add, add_comm]
  have hc : ContDiff ℂ ∞ (fun z : ℂ × ℂ => z + c) := contDiff_id.add contDiff_const
  rw [he, pullback_comp _ _
    (hc.contMDiff.mdifferentiable (by simp))
    (contMDiff_torusProjection.mdifferentiable (by simp)), torusVolumeForm_pullback,
    pullback_complexArea_translation]

/-- Every local vector lift above any torus center computes the actual quotient volume. -/
theorem freeQuotientVolume_of_vectorLift
    {M : Type*} [TopologicalSpace M] [ChartedSpace (ℂ × ℂ) M]
    {f : M → FreeTorusQuotient} {g : M → ℂ × ℂ} {x : M} (a : Torus)
    (hg : ContMDiffAt I I ∞ g x)
    (he : ∀ᶠ y in 𝓝 x,
      torusQuotientMk (a + torusProjection (g y)) = freeTorusQuotientInclusion (f y)) :
    pullback f freeQuotientVolumeForm x = pullback g (const complexAreaForm) x := by
  have ht : ContMDiff I I ∞ (fun z : ℂ × ℂ => a + torusProjection z) :=
    (contMDiff_torus_addLeft a).comp contMDiff_torusProjection
  rw [freeQuotientVolume_of_torusLift (ht.contMDiffAt.comp x hg) he]
  change pullback ((fun z => a + torusProjection z) ∘ g) torusVolumeForm x = _
  rw [pullback_comp_at _ _ (hg.mdifferentiableAt (by simp))
    (ht.mdifferentiableAt (by simp)), torusVolumeForm_centered]

end Smoothability.Kummer
