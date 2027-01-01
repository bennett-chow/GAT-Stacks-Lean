/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550EntropyLocalLinesChildren
import RicciFlow.Bamler.Structure.Thm1560RegularSliceNonCircular

/-! # The singular set is null at almost every scale (Theorem 15.50 (v))

Proof of the child `Thm1550SingularNullAeStatement` (`Thm1550EntropyLocalLinesChildren.lean`),
Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, remark after `Thm_NN_in_limit`
(TeX line 5259: at `Δ ≥ 1` the condition `eq_dnu_SS_0_condition` holds for almost every scale).

As in `thm1560RegularTimesDense`: on a good subsequence (`thm1528RadiusSelection`) the window
`(a, 0)` of a far tail has the `Δ = 1` space-time cover of `𝒮*`
(`limitRowWindowStarSpaceTimeCoverGood`, from `thm1528StarCoverPoleOne`) and the pole mass
bound, so `ν_{z;s}(𝒮*_s) = 0` for almost every `s` (`limitRowWindowNullAeAt_of_cover`). Points
of `ℛ*` are regular (`lemma923_chart_uniform_bounded`, i.e. `ℛ* ⊆ ℛ`), and regularity passes
from the window to `R` (`isRegularPoint_restrict_iff`), so `𝒮_s ⊆ 𝒮*_s`. The window kernel is
the kernel of `R.flow`, and `s = t(z) - σ` is a quasi-measure-preserving change of variable.
No `ℛ ⊆ ℛ*`, fixed-time nullity or Nash transfer is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **`Thm1550SingularNullAeStatement`**, proved. -/
theorem thm1550SingularNullAe : Thm1550SingularNullAeStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M _ _ z hz
  obtain ⟨ψ, hψ, rad', hrad'⟩ := thm1528RadiusSelection (E := E) Y Z hlim φ R C hZ
  have hZ' : IsLimitRowSlabLimit Z (φ ∘ ψ) R (thm1528SubseqCorrespondence Z φ R C ψ) :=
    isLimitRowSlabLimit_subseq hZ hψ
  have hnull := limitRowWindowNullAeAt_of_cover hlim hZ'
    (limitRowWindowStarSpaceTimeCoverGood (E := E) Y Z hlim (φ ∘ ψ) R _ hZ' ⟨rad', hrad'⟩)
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict hlim hZ' a
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hR : R.times = Iic 0 := hZ.2.1
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have ha0 : a < 0 := hz.2.1.trans hz.2.2
  have hInw := limitRowWindow_nontrivial ha0 hlt hS
  set t : ℝ := (z.time : ℝ) with ht
  have htw : t ∈ Ioo a 0 := ⟨hz.2.1, hz.2.2⟩
  let zw : (limitRowWindow Z (φ ∘ ψ) R N a none).flow.SpaceTime :=
    limitRowWindowPoint Z (φ ∘ ψ) R N a z.time.2 htw z.point
  have hae := hnull a N hlt hS hInw zw
  have hae' := (quasiMeasurePreserving_sub_left (volume : Measure ℝ) t).ae hae
  -- the window as an open time restriction of `R.flow`
  have hJ : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Iic)
  have hopen : IsOpen (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) :
      Set R.times) := by
    have he : (Subtype.val ⁻¹' ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) : Set R.times) =
        {t : R.times | a < (t : ℝ)} ∩ {t : R.times | (t : ℝ) < 0} := by
      ext t
      exact ⟨fun h => ⟨h.1.2.1, h.1.2.2⟩,
        fun h => ⟨⟨(show (t : ℝ) < 0 from h.2).le, h.1, h.2⟩, t.2⟩⟩
    rw [he]
    exact (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) t := by
    intro t
    have h1 : a < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJ t
      ⟨⟨(a + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (a + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (a + t) / 2 < (t : ℝ) by linarith
  filter_upwards [hae'] with σ hσ hσ0 hσa hs
  have hsw : t - σ ∈ (limitRowWindow Z (φ ∘ ψ) R N a none).times :=
    ⟨⟨show t - σ ≤ 0 by linarith [hz.2.2, hσ0], by rw [ht]; exact hσa,
      by linarith [hz.2.2, hσ0]⟩, hs⟩
  have h0 := hσ hsw (show t - σ < (zw.time : ℝ) by change t - σ < t; linarith)
  refine measure_mono_null (fun w hw => ?_) h0
  intro hsm
  apply hw
  let ww : (limitRowWindow Z (φ ∘ ψ) R N a none).flow.SpaceTime := ⟨⟨t - σ, hsw⟩, w⟩
  have hregW : ww ∈ (limitRowWindow Z (φ ∘ ψ) R N a none).flow.regularPart :=
    (lemma923_chart_uniform_bounded hS _ _ _ ww hsm (limitRowWindow_htop ww)).1
  exact (isRegularPoint_restrict_iff (F := R.flow) inter_subset_right hJ hopen hleft
    ww).mp hregW

end RicciFlow.Bamler.Structure
