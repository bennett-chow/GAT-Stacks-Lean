/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569SlabChartCurvatureBoundProof
import RicciFlow.Bamler.Structure.Thm1569SlabBackwardChartRealizationProof
import RicciFlow.Bamler.Structure.Thm1569SlabRadiusChartBoundChildrenProof
import RicciFlow.Bamler.Structure.TimeDepLocalFlowNhdsProof
import RicciFlow.Bamler.Structure.Thm1569EndpointLimitChildrenProof

/-! # Theorem 15.69: the limit cutoff `hcut` closed, and the slab-radius Nash floor (EL-rad)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69 (l.5581), with Claim 15.65
(l.5512–5523), Lemma 15.16 (`Lem_tdrrm`, l.4741–4760) and Theorem 15.45(b)
(`Thm_NN_in_limit`, l.5245–5256, remark l.5259).

## `hcut` (assembly)

The chain, every link a proved theorem:

* (r1) `Thm1569SlabRadiusBackwardChartStatement'` ⇐ (r1a) `thm1569SlabBackwardChartRealization'`
  and (r1c) `thm1569SlabChartCurvatureBound'` (`thm1569SlabRadiusBackwardChart'_of_children`);
* (a1) `Thm1569SlabRadiusChartRicciStatement'` ⇐ (r1) (`thm1569SlabRadiusChartRicci'_of_children`);
* (FL-a) `Thm1569SlabRadiusChartBoundStatement'` ⇐ (a1) (`thm1569SlabRadiusChartBound'_of_ricci`,
  with (a2) `ricciFlowMetricGrowth` and (a3) `thm1569ChartPotentialGradientBound'`);
* (FL-ab) `Thm1569SlabRadiusBackwardExistenceStatement'` ⇐ (FL-a) and (FL-b)
  `chartGradientFlowUniform` (`thm1569SlabRadiusBackwardExistence'_of_children`);
* `hcut` `Thm1569LimitCutoffStatement' E n 4` ⇐ (FL-ab) (`thm1569LimitCutoff'_four_of_backward`).

`thm1569LimitCutoff'_euclidean` is the binder `hcut` of `thm1569_four_coneALE`
(`ConeALEBoxesSweep.lean`) and of `bamStruct_thm_2_18_coneALE'` (`Box218ConeALEAssembled.lean`).

## (EL-rad) `Thm1569SlabRadiusNashFloorStatement'` (proved here)

Step 2 of `thm1560LocalSurvival_of_children`, for the slab radius `r̃` selected along `φ ∘ ψ`:
in the window `(t(z) - r² - 1, 0)` of a far tail of `(φ ∘ ψ, thm1528SubseqCorrespondence)`,
the second clause of `Thm1560IsSlabWindowRadius` is the radius hypothesis of 15.45(b)′ for
`r̃ ∘ restrictSpaceTimeEquiv`, the null condition is the proved `thm1560WindowNull_three`
(`CSR(n, Δ) ⇒ CSR(n, 3)`), and `𝒩_z(r²)` is unchanged in the window
(`limitPointedNashRestrict`). Theorem 15.45(b)′ is the statement's own antecedent. No
`(g)`-type statement, no `T*`, no `NashRowStarCover`, no `NashRowOriginalRadius`.

With (EL-rad) and (FL-ab) closed, `hEnd` rests on (ER-fwd) alone
(`thm1569EndpointLimit'_of_forwardExistence`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## `hcut` closed -/

/-- **(r1) `Thm1569SlabRadiusBackwardChartStatement'`, closed** over (r1a) and (r1c). -/
theorem thm1569SlabRadiusBackwardChart' {n Δ : ℕ} :
    Thm1569SlabRadiusBackwardChartStatement'.{u} E n Δ :=
  thm1569SlabRadiusBackwardChart'_of_children thm1569SlabBackwardChartRealization'
    thm1569SlabChartCurvatureBound'

/-- **(a1) `Thm1569SlabRadiusChartRicciStatement'`, closed.** -/
theorem thm1569SlabRadiusChartRicci' {n Δ : ℕ} :
    Thm1569SlabRadiusChartRicciStatement'.{u} E n Δ :=
  thm1569SlabRadiusChartRicci'_of_children thm1569SlabRadiusBackwardChart'

/-- **(FL-a) `Thm1569SlabRadiusChartBoundStatement'`, closed.** -/
theorem thm1569SlabRadiusChartBound' {n Δ : ℕ} :
    Thm1569SlabRadiusChartBoundStatement'.{u} E n Δ :=
  thm1569SlabRadiusChartBound'_of_ricci thm1569SlabRadiusChartRicci'

/-- **(FL-ab) `Thm1569SlabRadiusBackwardExistenceStatement'`, closed**: uniform backward
existence of flow lines of `∂_𝔱 - ∇f` where `r̃ ≥ r` and `f ≤ F₀`. -/
theorem thm1569SlabRadiusBackwardExistence' {n Δ : ℕ} :
    Thm1569SlabRadiusBackwardExistenceStatement'.{u} E n Δ :=
  thm1569SlabRadiusBackwardExistence'_of_children thm1569SlabRadiusChartBound'
    chartGradientFlowUniform

/-- **(FL) `Thm1569SlabRadiusFlowLineEntryStatement'`, closed.** -/
theorem thm1569SlabRadiusFlowLineEntry' {n Δ : ℕ} :
    Thm1569SlabRadiusFlowLineEntryStatement'.{u} E n Δ :=
  thm1569SlabRadiusFlowLineEntry'_of_backward thm1569SlabRadiusBackwardExistence'

/-- **`hcut` closed: `Thm1569LimitCutoffStatement' E n 4`** (Theorem 15.69, the limit cutoffs
of Claim 15.65 with clause (b6) along `∂_𝔱 - ∇f`). -/
theorem thm1569LimitCutoff'_four {n : ℕ} : Thm1569LimitCutoffStatement'.{u} E n 4 :=
  thm1569LimitCutoff'_four_of_backward thm1569SlabRadiusBackwardExistence'

/-- **The binder `hcut` of `thm1569_four_coneALE` and `bamStruct_thm_2_18_coneALE'`, closed.** -/
theorem thm1569LimitCutoff'_euclidean :
    ∀ (n : ℕ) [NeZero n], Thm1569LimitCutoffStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4 :=
  fun _ _ => thm1569LimitCutoff'_four

/-! ## (EL-rad) -/

/-- **(EL-rad) `Thm1569SlabRadiusNashFloorStatement'`, proved**: Theorem 15.45(b) for the slab
radius `r̃` on the limit. See the module docstring. -/
theorem thm1569SlabRadiusNashFloor' {n Δ : ℕ} :
    Thm1569SlabRadiusNashFloorStatement'.{u} E n Δ := by
  intro _ h45 hn hΔ h3 Y Z hlim φ R C hZ ψ Rad hRad
  obtain ⟨ε₀, hε₀, h45'⟩ := h45
  refine ⟨ε₀, hε₀, fun z hz0 r hr hNz => ?_⟩
  have hZ' : IsLimitRowSlabLimit Z (φ ∘ ψ) R (thm1528SubseqCorrespondence Z φ R C ψ) :=
    isLimitRowSlabLimit_subseq hZ hRad.1
  have hr2 : 0 < r ^ 2 := by positivity
  set a : ℝ := (z.time : ℝ) - r ^ 2 - 1 with ha
  have ha0 : a < 0 := by linarith
  obtain ⟨N, hNs⟩ := hZ'.exists_setting_restrict hlim a
  obtain ⟨hlt, hS⟩ := hNs N le_rfl
  have hInw := limitRowWindow_nontrivial ha0 hlt hS
  have hsw : (z.time : ℝ) ∈ Ioo a 0 := ⟨by linarith, hz0⟩
  -- the window as an open time restriction of `R.flow`
  have hmem : ∀ s : ℝ, s ≤ 0 → s ∈ R.times := fun s h => by rw [hZ.2.1]; exact h
  have hI : R.times.OrdConnected := by rw [hZ.2.1]; exact ordConnected_Iic
  have hIl : ∀ t ∈ R.times, ∃ s ∈ R.times, s < t := fun t ht => by
    rw [hZ.2.1] at ht
    exact ⟨t - 1, hmem _ (by linarith [mem_Iic.1 ht]), by linarith⟩
  have hJ : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter hI
  have hJmem : ∀ s : ℝ, a < s → s < 0 → s ∈ (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times :=
    fun s h1 h2 => ⟨⟨h2.le, h1, h2⟩, hmem s h2.le⟩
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
    exact isLeftAccumulationTime_of_ordConnected hJ t
      ⟨⟨(a + t) / 2, hJmem _ (by linarith) (by linarith)⟩,
        show (a + t) / 2 < (t : ℝ) by linarith⟩
  -- the point `z` in the window
  let zw := limitRowWindowPoint Z (φ ∘ ψ) R N a z.time.2 hsw z.point
  have hwin : Icc ((z.time : ℝ) - r ^ 2) z.time ⊆
      (limitRowWindow Z (φ ∘ ψ) R N a none).times := fun s hs =>
    hJmem s (by linarith [hs.1]) (by linarith [hs.2])
  have hbase : (zw.time : ℝ) - r ^ 2 ∈ (Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times :=
    hwin ⟨le_rfl, sub_le_self _ hr2.le⟩
  have hNw : -ε₀ ≤ limitPointedNash (limitRowWindow Z (φ ∘ ψ) R N a none).flow
      (Module.finrank ℝ E) zw (r ^ 2) := by
    have heq := limitPointedNashRestrict R.flow inter_subset_right hI hIl hJ hopen hleft
      (Module.finrank ℝ E) zw (r ^ 2) hbase
    rw [← hn] at hNz
    exact hNz.trans_eq heq.symm
  -- the radius of 15.45(b)′: `r̃` read through the window
  let Rw : (limitRowWindow Z (φ ∘ ψ) R N a none).flow.SpaceTime → ℝ≥0∞ :=
    fun X => Rad (R.flow.restrictSpaceTimeEquiv inter_subset_right X).val
  have hRw : ∀ X : ∀ o, (limitRowWindow Z (φ ∘ ψ) R N a o).flow.SpaceTime,
      (∃ s ∈ Iic (0 : ℝ) ∩ Ioo a 0, ((X none).time : ℝ) < s) →
      (limitRowWindowCorrespondence Z (φ ∘ ψ) R (thm1528SubseqCorrespondence Z φ R C ψ) N
          a).PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) (∅ ∩ Ioo a 0) →
      Tendsto (fun k => (limitRowWindowNashSupportRow' Z (φ ∘ ψ) R N a k).radius (X (some k)))
        atTop (𝓝 (Rw (X none))) := fun X _ hc => hRad.2 _ a N hlt hS X rfl hc
  have hnull := thm1560WindowNull_three hn (hΔ.mono_delta h3) le_rfl Y Z hlim (φ ∘ ψ) R
    (thm1528SubseqCorrespondence Z φ R C ψ) hZ' a N hlt hS hInw zw r hr hbase
  obtain ⟨-, hRad'⟩ := h45' (limitRowWindow Z (φ ∘ ψ) R N a)
    (limitRowWindowCorrespondence Z (φ ∘ ψ) R (thm1528SubseqCorrespondence Z φ R C ψ) N a)
    (∅ ∩ Ioo a 0) hS hInw 1 Y one_pos (limitRowWindowNashSupportRow' Z (φ ∘ ψ) R N a)
    ⟨0, fun _ => le_rfl⟩ Rw hRw zw r hr (limitRowWindow_htop zw) hwin hnull hNw
  exact hRad'

/-- **`hEnd` (`Thm1569EndpointLimitStatement'`) over (ER-fwd) alone**: (EL-rad) and (FL-ab)
are closed above. -/
theorem thm1569EndpointLimit'_of_forwardExistence {n Δ : ℕ}
    (hF : Thm1569SlabRadiusForwardExistenceStatement'.{u} E n Δ) :
    Thm1569EndpointLimitStatement'.{u} E n Δ :=
  thm1569EndpointLimit'_of_radiusFloor thm1569SlabRadiusNashFloor'
    thm1569SlabRadiusBackwardExistence' hF

end RicciFlow.Bamler.Structure
