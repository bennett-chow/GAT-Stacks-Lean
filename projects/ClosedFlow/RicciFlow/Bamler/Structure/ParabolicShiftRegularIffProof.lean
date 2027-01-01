/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CurvatureDecayGenLinesAssembly
import RicciFlow.Bamler.Structure.CentredBaseRowValIsoGenProof
import RicciFlow.Bamler.Structure.Thm1550SliceChartBumpProof
import RicciFlow.Bamler.Structure.ShiftTransportPointSplit

/-! # (RI-3) `ParabolicShiftRegularIffStatement`, proved (J330)

Bamler II, arXiv:2008.09298v2, Definition 9.11 and Lemma 3.4 at scale `1`; used in Bamler III,
arXiv:2009.03243v2, proof of `Lem_improve_rrm_10`. Regularity is unchanged by the time shift
`H ↦ H^{1, t₀}`.

* (⇒) `shiftSpaceTime_mem_regularPart`: a regular chart `d` of `H^{1, t₀}` at `x` becomes the
  regular chart `unshiftChart d` of `H` at `shiftSpaceTime H t₀ x`; its times
  `(· + t₀)⁻¹' d.times` are a neighbourhood of the shifted time within `I`.
* (⇐) the same for `H^{1, t₀}` and the shift `-t₀`, composed with the flow isometry
  `shiftShiftIso : H|_K ≅ (H^{1, t₀})^{1, -t₀}` (`K` the double-shifted times, equal to `I` as a
  set) and the restriction to the equal time set `K` (`mem_regularPart_restrict_iff_of_superset`).

Consequences: `basePastRegularIff` (child 4) unconditional, (a′-Gen) and α2a′-Gen
unconditional.
-/

set_option autoImplicit false
noncomputable section

universe u uE

open Set Filter Topology MeasureTheory Bamler Bamler.MetricFlow
open scoped NNReal

namespace RicciFlow.Bamler.Structure

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

section ShiftRegular

variable {I : Set ℝ}

/-- **Restriction to an equal time set keeps regular points.** -/
theorem mem_regularPart_restrict_iff_of_superset {J : Set ℝ} (F : MetricFlow.{u} I)
    (hJI : J ⊆ I) (hIJ : I ⊆ J) (t : J) (w : F.Slice ⟨t, hJI t.2⟩) :
    (⟨t, w⟩ : (F.restrict hJI).SpaceTime) ∈ (F.restrict hJI).regularPart ↔
      (⟨⟨t, hJI t.2⟩, w⟩ : F.SpaceTime) ∈ F.regularPart := by
  obtain rfl : J = I := hJI.antisymm hIJ
  let φ : FlowIsometry F (F.restrict hJI) :=
    { slice := fun _ => IsometryEquiv.refl _
      map_kernel := fun _ _ _ _ => Measure.map_id }
  exact φ.isRegularPoint_iff ⟨⟨t, hJI t.2⟩, w⟩

/-- **(⇒) of (RI-3)**: the time shift `shiftSpaceTime H t₀` maps regular points of
`H^{1, t₀}` to regular points of `H`. -/
theorem shiftSpaceTime_mem_regularPart (H : MetricFlow.{u} I) (t₀ : ℝ)
    {x : (H.parabolicRescale 1 t₀).SpaceTime} (hx : x ∈ (H.parabolicRescale 1 t₀).regularPart) :
    shiftSpaceTime H t₀ x ∈ H.regularPart := by
  obtain ⟨d, hd, p, rfl⟩ := hx
  let c : H.RegularChart := unshiftChart d (isHomeomorph_shiftSpaceTime H t₀) (shiftChartHeat d)
    (shiftChartConjugate d)
  have hp : ((p.2 : ℝ) - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2 + t₀ = p.2 := by simp
  have hτ : (p.2 : ℝ) - t₀ ∈ c.times := by
    change (p.2 : ℝ) - t₀ + t₀ ∈ d.times
    simp
  refine ⟨c, ?_, (p.1, ⟨(p.2 : ℝ) - t₀, hτ⟩), ?_⟩
  · have hmaps : MapsTo (· + t₀) I (parabolicTimes I 1 t₀) :=
      fun τ hτ' => mem_parabolicTimes_one.2 (by simpa using hτ')
    have hc : Continuous fun τ : ℝ => τ + t₀ := continuous_id.add continuous_const
    have hT : Tendsto (fun τ : ℝ => τ + t₀) (𝓝[I] (((p.2 : ℝ) - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2))
        (𝓝[parabolicTimes I 1 t₀] (((p.2 : ℝ) - t₀) / ((1 : ℝ≥0) : ℝ) ^ 2 + t₀)) :=
      hc.continuousWithinAt.tendsto_nhdsWithin hmaps
    rw [hp] at hT
    exact hT hd
  · have key : ∀ b : d.times, b = p.2 →
        (⟨parabolicPreTime (⟨(b : ℝ), d.times_subset b.2⟩ : parabolicTimes I 1 t₀),
          (H.parabolicRescaleEquiv 1 t₀ _).symm (d.slice b p.1)⟩ : H.SpaceTime) =
          shiftSpaceTime H t₀ (d.toSpaceTime p) := by
      rintro b rfl
      rfl
    exact (spaceTime_mk_sliceCongr H (shiftChart_preTime_eq d ⟨_, hτ⟩) _).trans
      (key ⟨(p.2 : ℝ) - t₀ + t₀, hτ⟩ (Subtype.ext (sub_add_cancel _ _)))

/-- The double-shifted times `K = (I^{1, t₀})^{1, -t₀}` lie in `I`. -/
theorem shiftShiftTimes_subset (t₀ : ℝ) :
    parabolicTimes (parabolicTimes I 1 t₀) 1 (-t₀) ⊆ I := fun τ hτ => by
  rw [mem_parabolicTimes_one, mem_parabolicTimes_one] at hτ
  simpa using hτ

/-- `I` lies in the double-shifted times. -/
theorem subset_shiftShiftTimes (t₀ : ℝ) :
    I ⊆ parabolicTimes (parabolicTimes I 1 t₀) 1 (-t₀) := fun τ hτ => by
  rw [mem_parabolicTimes_one, mem_parabolicTimes_one]
  simpa using hτ

theorem shiftShift_preTime_eq (t₀ : ℝ) (τ : parabolicTimes (parabolicTimes I 1 t₀) 1 (-t₀)) :
    (⟨τ, shiftShiftTimes_subset t₀ τ.2⟩ : I) = parabolicPreTime (parabolicPreTime τ) :=
  Subtype.ext (by simp)

/-- **The double shift is a flow isometry**: `H|_K ≅ (H^{1, t₀})^{1, -t₀}`. -/
def shiftShiftIso (H : MetricFlow.{u} I) (t₀ : ℝ) :
    FlowIsometry (H.restrict (shiftShiftTimes_subset t₀))
      ((H.parabolicRescale 1 t₀).parabolicRescale 1 (-t₀)) where
  slice τ := (H.sliceCongr (shiftShift_preTime_eq t₀ τ)).trans
    ((ScaledMetric.isometryEquivOne _).trans (ScaledMetric.isometryEquivOne _))
  map_kernel s t hst x := by
    have hk := map_sliceCongr_kernel H (shiftShift_preTime_eq t₀ s) (shiftShift_preTime_eq t₀ t)
      hst (parabolicPreTime_le_iff.mpr (parabolicPreTime_le_iff.mpr hst)) x
    have hm : Measurable (⇑((H.parabolicRescale 1 t₀).parabolicRescaleEquiv 1 (-t₀) s) ∘
        ⇑(H.parabolicRescaleEquiv 1 t₀ (parabolicPreTime s))) :=
      (MeasurableEquiv.measurable _).comp (MeasurableEquiv.measurable _)
    have h2 := parabolicRescale_parabolicRescale_kernel_apply (F := H) (c₁ := 1) (c₂ := 1)
      (t₁ := t₀) (t₂ := -t₀) hst (H.sliceCongr (shiftShift_preTime_eq t₀ t) x)
    refine Eq.trans ?_ h2.symm
    refine Eq.trans ?_ (congrArg (Measure.map _) hk)
    exact (Measure.map_map hm (H.sliceCongr _).continuous.measurable).symm

/-- **(RI-3) `ParabolicShiftRegularIffStatement`, proved.** -/
theorem parabolicShiftRegularIff : ParabolicShiftRegularIffStatement.{u} := by
  intro I H t₀ t' w
  have hinj : Function.Injective (shiftSpaceTime H t₀) := fun a b h => by
    rw [← unshift_shiftSpaceTime (H := H) (t₀ := t₀) a, h, unshift_shiftSpaceTime]
  have hS : shiftSpaceTime H t₀ ⟨t', H.parabolicRescaleEquiv 1 t₀ t' w⟩ =
      ⟨parabolicPreTime t', w⟩ := by
    change (⟨parabolicPreTime t', (H.parabolicRescaleEquiv 1 t₀ t').symm
      (H.parabolicRescaleEquiv 1 t₀ t' w)⟩ : H.SpaceTime) = _
    rw [MeasurableEquiv.symm_apply_apply]
  constructor
  · intro hx
    have h := shiftSpaceTime_mem_regularPart H t₀ hx
    rwa [hS] at h
  · intro hy
    let hK := shiftShiftTimes_subset (I := I) t₀
    let τ : parabolicTimes (parabolicTimes I 1 t₀) 1 (-t₀) :=
      ⟨parabolicPreTime t', subset_shiftShiftTimes t₀ (parabolicPreTime t').2⟩
    have h1 : (⟨τ, w⟩ : (H.restrict hK).SpaceTime) ∈ (H.restrict hK).regularPart :=
      (mem_regularPart_restrict_iff_of_superset H hK (subset_shiftShiftTimes t₀) τ w).2 hy
    have h2 := ((shiftShiftIso H t₀).isRegularPoint_iff _).2 h1
    have h3 := shiftSpaceTime_mem_regularPart (H.parabolicRescale 1 t₀) (-t₀) h2
    have heq : shiftSpaceTime (H.parabolicRescale 1 t₀) (-t₀)
        ((shiftShiftIso H t₀).spaceTimeEquiv ⟨τ, w⟩) =
          ⟨t', H.parabolicRescaleEquiv 1 t₀ t' w⟩ := by
      apply hinj
      rw [hS]
      exact spaceTime_mk_sliceCongr H (shiftShift_preTime_eq t₀ τ) w
    rwa [heq] at h3

end ShiftRegular

/-! ## Consequences -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child 4 `BasePastRegularIffStatement`, proved.** -/
theorem basePastRegularIff : BasePastRegularIffStatement.{u} :=
  basePastRegularIff_of_shift parabolicShiftRegularIff

/-- **(a′-Gen) `CentredPastBaseChangeTransportStatementGen'`, proved**, every `n`. -/
theorem centredPastBaseChangeTransportGen' {n : ℕ} :
    CentredPastBaseChangeTransportStatementGen'.{u} E n :=
  centredPastBaseChangeTransportGen'_of_regularIff_shiftPoint basePastRegularIff
    shiftTransportPoint

/-- **α2a′-Gen `CentredLimitWindowGradientLinesStatementGen'`, proved**, every `n`. -/
theorem centredLimitWindowGradientLinesGen' {n : ℕ} :
    CentredLimitWindowGradientLinesStatementGen'.{u} E n :=
  centredLimitWindowGradientLinesGen'_of_partition_shiftChildren thm1550SliceGreenPartition
    centredBaseRowValIsoGen parabolicShiftRegularIff shiftTransportPoint

end RicciFlow.Bamler.Structure
