/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueSmoothStage
import RicciFlow.Bamler.Spacetime.RegularPartUnconditional

/-! # Window-row regular charts are static in the row manifold

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31, journal
9.21), proof l.6018–6186: the stage charts of the atlas, read in the row manifold, are static
in time.

`LimitRow.eventually_windowRegularChart_slice_eq`: for a limit row `X` whose slab starts below
`a`, if the window flow is `H`-concentrated, then near a chart point `(w₀, t₀)` with `t₀` interior
to the chart times, the slice point `c_s(w)`, read in `X.M`, does not depend on `s`. Through
`c(w₀, t₀)` passes the identity chart `ψ` of the row (the construction of
`LimitRow.contMDiff_windowRegularChart_slice`), whose slices are all the model change
`ModelChanged E X.M → X.M`; the slice transitions from `c` to `ψ` are time independent
(Claim 9.12.1 for `H`-concentrated flows, `IsHConcentrated.transitionsTimeIndependent`), so
`c_s(w) = ψ_s(χ w) = ψ_{t₀}(χ w) = c_{t₀}(w)` in `X.M`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence RicciFlow.Geometry.ModelChange
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Window-row regular charts are static in the row manifold**: near `(w₀, t₀)`, with `t₀`
interior to the chart times, `c_s(w) = c_{t₀}(w)` in `X.M`. -/
theorem LimitRow.eventually_windowRegularChart_slice_eq [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (X : LimitRow.{u} E Y) (a : ℝ) (hlt : X.shiftStart < a)
    (c : (X.slabPair.restrict
      (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.RegularChart)
    {H : ℝ≥0} (hH : (X.slabPair.restrict
      (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.IsHConcentrated H)
    {t₀ : ℝ} (ht₀ : t₀ ∈ c.times) (hnhd : c.times ∈ 𝓝 t₀) (w₀ : c.Carrier) :
    ∀ᶠ q : c.Carrier × ℝ in 𝓝 (w₀, t₀), ∀ hq : q.2 ∈ c.times,
      (show X.M from (c.slice ⟨q.2, hq⟩ q.1).val) =
        (show X.M from (c.slice ⟨t₀, ht₀⟩ q.1).val) := by
  let z := c.toSpaceTime (w₀, ⟨t₀, ht₀⟩)
  have hz : X.shiftStart < (z.time : ℝ) := hlt.trans (c.toSpaceTime (w₀, ⟨t₀, ht₀⟩)).time.2.1.2.1
  let J' : Set ℝ := Ioo X.shiftStart 0 ∩ Ioo a 0
  have hJ'o : IsOpen J' := isOpen_Ioo.inter isOpen_Ioo
  have hJ'c : OrdConnected J' := ordConnected_Ioo.inter ordConnected_Ioo
  have hJ's : J' ⊆ Icc X.shiftStart 0 := fun r hr => Ioo_subset_Icc_self hr.1
  have hJ'W : J' ⊆ (Icc X.shiftStart 0 ∩ Ioo a 0) ∩ Icc X.shiftStart 0 :=
    fun r hr => ⟨⟨hJ's hr, hr.2⟩, hJ's hr⟩
  have hJ'l : ∀ r ∈ J', ∃ s ∈ J', s < r := by
    intro r hr
    have h1 : max X.shiftStart a < r := max_lt hr.1.1 hr.2.1
    have h2 := le_max_left X.shiftStart a
    have h3 := le_max_right X.shiftStart a
    refine ⟨(max X.shiftStart a + r) / 2, ⟨⟨by linarith, by linarith [hr.1.2]⟩,
      ⟨by linarith, by linarith [hr.1.2]⟩⟩, by linarith⟩
  have htJ : (z.time : ℝ) ∈ J' := ⟨⟨hz, z.time.2.1.2.2⟩, z.time.2.1.2⟩
  have hflowE := X.shift_isRicciFlowOn.mono hJ's
  have hKE := X.shift_isEvolvingHeatKernelOn.mono hJ's
  have hflowR := (isRicciFlowOn_modelChanged X.shiftStart_lt X.shift_isRicciFlowOn).mono hJ's
  have hKR := (isEvolvingHeatKernelOn_modelChanged X.shift_isEvolvingHeatKernelOn
    X.shift_isRicciFlowOn.metric_local_extension).mono hJ's
  have hfull : ∀ r : J', (X.slabConjugate.probability ⟨r, hJ's r.2⟩ :
      Measure (X.slabFlow.Slice ⟨r, hJ's r.2⟩)).support = univ := by
    intro r
    rw [MetricFlow.ConjugateHeatFlow.support_eq_sliceSupport _ _
      ⟨r, hJ's r.2⟩ ⟨0, X.isGreatest_slab.1⟩ r.2.1.2]
    unfold LimitRow.slabFlow metricFlowOfRicciFlowOn
    exact sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ ordConnected_Icc _ _ _
      (t := ⟨0, X.isGreatest_slab.1⟩) r.2.1.2
  let W := (X.slabPair.restrict (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow
  let iso3 : FlowIsometry (X.slabPair.flow.restrict hJ's) (W.restrict hJ'W) :=
    FlowIsometry.refl _
  let iso : FlowIsometry (metricFlowOfRicciFlowOn hJ'c hflowR hKR) (W.restrict hJ'W) :=
    ((modelChangeFlowIsometry hJ'c hflowE hKE hflowR hKR).trans
      (ofConjugateHeatFlowSupportFlowIsometry X.slabConjugate hJ's hfull).symm).trans iso3
  have hopen : IsOpen (Subtype.val ⁻¹' J' :
      Set ↥((Icc X.shiftStart 0 ∩ Ioo a 0) ∩ Icc X.shiftStart 0)) :=
    hJ'o.preimage continuous_subtype_val
  have hleft : ∀ r : J', IsLeftAccumulationTime J' r := by
    intro r
    apply MetricFlow.isLeftAccumulationTime_of_ordConnected hJ'c r
    obtain ⟨s, hs, hsr⟩ := hJ'l r r.2
    exact ⟨⟨s, hs⟩, hsr⟩
  let ψ : W.RegularChart :=
    ((regularChartOfRicciFlowOn hJ'c hJ'l hflowR hKR).mapFlowIsometry iso
      ).liftTimeRestrictionOfLeftAccumulation hopen hleft
  have hψ : ψ.toSpaceTime ((z.point.val : ModelChanged E X.M), ⟨_, htJ⟩) = z := rfl
  have hval : ∀ (r : ψ.times) (w : ψ.Carrier),
      (show X.M from (ψ.slice r w).val) = modelChangeDiffeomorph E X.M w := fun _ _ => rfl
  have hcO : t₀ ∈ c.openTimes := ⟨ht₀, mem_nhdsWithin_of_mem_nhds hnhd⟩
  have hψO : t₀ ∈ ψ.openTimes := ⟨htJ, mem_nhdsWithin_of_mem_nhds (hJ'o.mem_nhds htJ)⟩
  obtain ⟨χ, U, hU, J, hJ, hχ⟩ :=
    hH.transitionsTimeIndependent c ψ w₀ _ t₀ hcO hψO hψ.symm
  have hJ0 : {s : ℝ | s ∈ (Icc X.shiftStart 0 ∩ Ioo a 0) ∩ Icc X.shiftStart 0 → s ∈ J} ∈
      𝓝 t₀ := by
    rw [mem_nhdsWithin_iff_eventually] at hJ
    exact hJ
  -- slice equality from space-time equality
  have hsl : ∀ (s : ℝ) (h1 : s ∈ c.times) (h2 : s ∈ ψ.times) (w : c.Carrier) (v : ψ.Carrier),
      c.toSpaceTime (w, ⟨s, h1⟩) = ψ.toSpaceTime (v, ⟨s, h2⟩) →
      (show X.M from (c.slice ⟨s, h1⟩ w).val) = modelChangeDiffeomorph E X.M v := by
    intro s h1 h2 w v h
    simp only [RegularChart.toSpaceTime, SpaceTime.mk.injEq, heq_eq_eq, true_and] at h
    exact (congrArg Subtype.val h).trans (hval ⟨s, h2⟩ v)
  have hev : ∀ᶠ q : c.Carrier × ℝ in 𝓝 (w₀, t₀), q.1 ∈ U ∧ q.2 ∈ J' ∧
      (q.2 ∈ (Icc X.shiftStart 0 ∩ Ioo a 0) ∩ Icc X.shiftStart 0 → q.2 ∈ J) := by
    rw [nhds_prod_eq]
    exact prod_mem_prod hU (inter_mem (hJ'o.mem_nhds htJ) hJ0)
  filter_upwards [hev] with q hq hqc
  obtain ⟨hqU, hqJ', hqJ⟩ := hq
  have hqI := c.times_subset hqc
  have hJt0 : t₀ ∈ J := mem_of_mem_nhds hJ0 (c.times_subset ht₀)
  rw [hsl q.2 hqc hqJ' q.1 (χ q.1) (hχ q.1 hqU q.2 hqc hqJ' (hqJ hqI)),
    hsl t₀ ht₀ htJ q.1 (χ q.1) (hχ q.1 hqU t₀ ht₀ htJ hJt0)]

end RicciFlow.Bamler.Structure
