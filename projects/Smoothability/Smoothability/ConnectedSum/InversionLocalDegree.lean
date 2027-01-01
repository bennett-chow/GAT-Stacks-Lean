/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.ConnectedSum.DoubleDegree
public import Smoothability.Realization.Sphere
public import Smoothability.Topology.LocalOrientationAction

/-! # The local orientation sign of the actual inversion neck -/

public section
noncomputable section

open Set Topology EuclideanGeometry DifferentialGeometry.Topology IndexTheory.Donaldson

namespace Smoothability

/-- Radial inversion fixes each point of the unit sphere inside punctured four-space. -/
theorem puncturedInversion_fixed_of_norm_eq_one
    (v : ↥({0}ᶜ : Set Model4)) (hv : ‖(v : Model4)‖ = 1) :
    puncturedInversionHomeomorph v = v := by
  apply Subtype.ext
  exact inversion_of_mem_sphere (by simpa only [Metric.mem_sphere, dist_zero_right] using hv)

/-- At a unit-sphere point, the inversion neck negates actual local H₄.
The proof detects this action through the piece exchange of the actual double
of S⁴. It uses no smooth orientation convention or determinant definition. -/
theorem integralLocalHomologyMap_puncturedInversion
    (v : ↥({0}ᶜ : Set Model4)) (hv : ‖(v : Model4)‖ = 1)
    (a : integralRelativeHomology 4 ({v}ᶜ : Set ↥({0}ᶜ : Set Model4))) :
    integralRelativeHomologyMap 4
      (ContinuousMap.ofClass (puncturedInversionHomeomorph (E := Model4)))
      (show MapsTo (ContinuousMap.ofClass puncturedInversionHomeomorph)
          ({v}ᶜ : Set ↥({0}ᶜ : Set Model4)) ({v}ᶜ : Set ↥({0}ᶜ : Set Model4)) from
        fun _ hx h => hx (puncturedInversionHomeomorph.injective
          (h.trans (puncturedInversion_fixed_of_norm_eq_one v hv).symm))) a = -a := by
  obtain ⟨f, hf, _⟩ := exists_openEmbedding_euclidean_at (E := Model4)
    (Classical.arbitrary Realization.Sphere4)
  let X := ChartConnectedSum f hf f hf
  let i : C(↥({0}ᶜ : Set Model4), X) :=
    (ChartConnectedSum.left f hf f hf).comp (puncturedChartMap f hf.injective)
  have hi : IsOpenEmbedding i :=
    (ChartConnectedSum.isOpenEmbedding_left f hf f hf).comp
      (isOpenEmbedding_puncturedChartMap f hf)
  let F := ChartConnectedSum.swapMap f hf f hf
  let G := ContinuousMap.ofClass (puncturedInversionHomeomorph (E := Model4))
  have hG : G v = v := puncturedInversion_fixed_of_norm_eq_one v hv
  have hcomm : F.comp i = i.comp G := by
    ext w
    change ChartConnectedSum.swapMap f hf f hf
        (ChartConnectedSum.left f hf f hf (puncturedChartMap f hf.injective w)) =
      ChartConnectedSum.left f hf f hf
        (puncturedChartMap f hf.injective (puncturedInversionHomeomorph w))
    rw [ChartConnectedSum.swapMap_left]
    simpa only [puncturedInversionHomeomorph_apply_apply] using
      (ChartConnectedSum.left_chart_eq_right_inversion f hf f hf
        (puncturedInversionHomeomorph w)).symm
  have hF : F (i v) = i v := by
    have h := DFunLike.congr_fun hcomm v
    simpa only [ContinuousMap.comp_apply, hG] using h
  let hI : MapsTo i ({v}ᶜ : Set ↥({0}ᶜ : Set Model4)) ({i v}ᶜ : Set X) :=
    fun _ hx => hi.injective.ne hx
  let hFm : MapsTo F ({i v}ᶜ : Set X) ({i v}ᶜ : Set X) :=
    fun _ hx h => hx ((ChartConnectedSum.swapHomeomorph f hf f hf).injective (h.trans hF.symm))
  let hGm : MapsTo G ({v}ᶜ : Set ↥({0}ᶜ : Set Model4))
      ({v}ᶜ : Set ↥({0}ᶜ : Set Model4)) :=
    fun _ hx h => hx (puncturedInversionHomeomorph.injective (h.trans hG.symm))
  have hneg (b : integralRelativeHomology 4 ({i v}ᶜ : Set X)) :
      integralRelativeHomologyMap 4 F hFm b = -b :=
    relativeHomologyMap_eq_neg_of_absolute_surjective 4 _ F hFm
      (integralAbsoluteToLocalFour_bijective (i v)).surjective
      (ChartConnectedSum.integralHomologyMap_doubleSwap f hf) b
  apply (integralLocalHomologyMap_bijective_of_openEmbedding 4 i hi v).injective
  change integralRelativeHomologyMap 4 i hI
      (integralRelativeHomologyMap 4 G hGm a) = integralRelativeHomologyMap 4 i hI (-a)
  have hn : (integralRelativeHomologyMap 4 i hI).comp
      (integralRelativeHomologyMap 4 G hGm) =
    (integralRelativeHomologyMap 4 F hFm).comp (integralRelativeHomologyMap 4 i hI) := by
    rw [← integralRelativeHomologyMap_comp, ← integralRelativeHomologyMap_comp]
    congr 1
    exact hcomm.symm
  change ((integralRelativeHomologyMap 4 i hI).comp
    (integralRelativeHomologyMap 4 G hGm)) a = _
  rw [hn, LinearMap.comp_apply, hneg, map_neg]

end Smoothability
