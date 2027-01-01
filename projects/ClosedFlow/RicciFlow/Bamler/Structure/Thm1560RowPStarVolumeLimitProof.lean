/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560LimitPStarVolumeProof
import RicciFlow.Bamler.Structure.PStarSliceVolumeLimit
import RicciFlow.Bamler.Structure.ParabolicNeighborhoodConvergence
import RicciFlow.Bamler.MetricFlow.Centers
import RicciFlow.Bamler.MetricFlow.RegularChartTimeRestriction
import RicciFlow.Bamler.MetricFlow.NaturalConvergence

/-! # Row P-star slice volumes pass to the limit (`Thm1560RowPStarVolumeLimitStatement`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_limit_HK_bound`(b)
(l.4650–4656), with `Lem_conv_P_star` and Bamler II, Theorem 9.31.

* `wassersteinOnePrimal_kernel_triangle`: the triangle inequality for kernel distances at a
  common earlier base time, read at two later base times by monotonicity.
* `sliceVolume_eq_zero_of_forall_time_ne`: a set with no point at time `t` has zero slice volume.
* `regularPartSpacetime_sliceVolume_le_restrict`: restricting regular charts to an open time
  window (`RegularChart.restrictFlowTime`) does not decrease slice volumes.
* `LimitRow.window_sliceVolume_parabolicNeighborhood_le`: on a window of a row, the slice volume
  of the regular part of a P-star set is at most the row volume of the slab P-star set.
* `rowPStarVolume_core`: for `t_q < 0`, the generic
  `sliceVolume_le_of_eventually_parabolicNeighborhood_sliceVolume_le` on the window `(w, 0)` of
  a far tail, with `w` below `t`, the limit base time and the row base times.
* `thm1560RowPStarVolumeLimit`: the frozen statement. For `t_q = 0` the centre is shifted to an
  `H`-centre `q'` of `ν_{q; -e}`; `P*(q; r) ⊆ P*(q'; 5r/4, r², r² + e)` in the limit and,
  eventually, `P*(a'ₖ; 3r/2, r² + e, r² + 2e) ⊆ P*(aₖ; 2r, 2r², 2r²)` in the rows, for row
  points `a'ₖ → q'`, by `Lem_conv_P_star` (`eventually_mem_parabolicNeighborhood_of_pointConverges`)
  and the triangle inequality. No continuity of kernels in time is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure DifferentialGeometry
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry.ModelChange
open scoped Manifold ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

section Generic

variable {I : Set ℝ}

/-- **Triangle inequality for kernel distances**: at a base time `b` below `b₁` and `b₂`,
`d^b(x, z) ≤ d^{b₁}(x, y) + d^{b₂}(y, z)`. -/
theorem wassersteinOnePrimal_kernel_triangle (F : MetricFlow.{u} I) (b b₁ b₂ : I)
    (x y z : F.SpaceTime) (h₁ : b ≤ b₁) (h₂ : b ≤ b₂) (hx : b₁ ≤ x.time) (hy₁ : b₁ ≤ y.time)
    (hy₂ : b₂ ≤ y.time) (hz : b₂ ≤ z.time) :
    wassersteinOnePrimal (F.kernelProbability b x.time (h₁.trans hx) x.point)
        (F.kernelProbability b z.time (h₂.trans hz) z.point) ≤
      wassersteinOnePrimal (F.kernelProbability b₁ x.time hx x.point)
          (F.kernelProbability b₁ y.time hy₁ y.point) +
        wassersteinOnePrimal (F.kernelProbability b₂ y.time hy₂ y.point)
          (F.kernelProbability b₂ z.time hz z.point) :=
  calc _ ≤ wassersteinOnePrimal (F.kernelProbability b x.time (h₁.trans hx) x.point)
          (F.kernelProbability b y.time (h₁.trans hy₁) y.point) +
        wassersteinOnePrimal (F.kernelProbability b y.time (h₁.trans hy₁) y.point)
          (F.kernelProbability b z.time (h₂.trans hz) z.point) :=
        wassersteinOnePrimal_triangle _ _ _
    _ ≤ _ := add_le_add
        (F.wassersteinOnePrimal_kernel_mono_of_terminal_times b b₁ x.time y.time h₁ hx hy₁
          x.point y.point)
        (F.wassersteinOnePrimal_kernel_mono_of_terminal_times b b₂ y.time z.time h₂ hy₂ hz
          y.point z.point)

/-- A set with no point at time `t` has zero slice volume. -/
theorem sliceVolume_eq_zero_of_forall_time_ne {𝓜 : Type u} [TopologicalSpace 𝓜]
    (𝓢 : RicciFlowSpacetime I 𝓜) (t : ℝ) (S : Set 𝓜) (h : ∀ z ∈ S, 𝓢.time z ≠ t) :
    𝓢.sliceVolume t S = 0 := by
  refine le_antisymm ?_ bot_le
  refine iSup_le fun k => iSup_le fun φ => iSup_le fun _ => iSup_le fun ht =>
    iSup_le fun U => iSup_le fun _ => iSup_le fun hUS => iSup_le fun _ => ?_
  have hU0 : ∀ j, U j = ∅ := fun j => eq_empty_of_forall_notMem fun y hy =>
    h _ (hUS j ⟨y, hy, ht j, rfl⟩) (by simp)
  simp [hU0]

/-- The slice volume of a set is that of its time-`t` slice. -/
theorem sliceVolume_eq_sliceVolume_sliceOf {𝓜 : Type u} [TopologicalSpace 𝓜]
    (𝓢 : RicciFlowSpacetime I 𝓜) (t : ℝ) (S : Set 𝓜) :
    𝓢.sliceVolume t S = 𝓢.sliceVolume t (𝓢.sliceOf S t) := by
  apply le_antisymm
  · refine iSup_le fun k => iSup_le fun φ => iSup_le fun hφ => iSup_le fun ht =>
      iSup_le fun U => iSup_le fun hU => iSup_le fun hS => iSup_le fun hd => ?_
    have hSt (j : Fin k) : 𝓢.chartSliceImage (φ j) t (U j) ⊆ 𝓢.sliceOf S t := by
      intro z hz
      refine ⟨hS j hz, ?_⟩
      obtain ⟨y, _, hty, rfl⟩ := hz
      exact 𝓢.time_chart_apply _ _
    exact le_iSup_of_le k (le_iSup_of_le φ (le_iSup_of_le hφ (le_iSup_of_le ht
      (le_iSup_of_le U (le_iSup_of_le hU (le_iSup_of_le hSt (le_iSup_of_le hd le_rfl)))))))
  · exact RicciFlowSpacetime.sliceVolume_mono inter_subset_left

/-- **Slice volumes do not decrease under an open time restriction.** Every chart packing of
`F` at a time `t ∈ J` restricts (`RegularChart.restrictFlowTime`) to a chart packing of
`F.restrict hJI` with the same chart sets and metrics. -/
theorem regularPartSpacetime_sliceVolume_le_restrict {J : Set ℝ} (F : MetricFlow.{u} I)
    (hJI : J ⊆ I) (hJ : J.OrdConnected) (hopen : IsOpen (Subtype.val ⁻¹' J : Set I))
    (hleft : ∀ t : J, IsLeftAccumulationTime J t) (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hc : ∀ c₁ c₂ : F.RegularChart, c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    (hI' : J.OrdConnected) (hIn' : J.Nontrivial)
    (hc' : ∀ c₁ c₂ : (F.restrict hJI).RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    {t : ℝ} (htJ : t ∈ J) (S : Set F.regularPart) (S' : Set (F.restrict hJI).regularPart)
    (hS : ∀ z' : (F.restrict hJI).regularPart,
      ∀ hz : (F.restrictSpaceTimeEquiv hJI z'.val).val ∈ F.regularPart,
        (⟨_, hz⟩ : F.regularPart) ∈ S → z' ∈ S') :
    (F.regularPartSpacetime hI hIn hc).sliceVolume t S ≤
      ((F.restrict hJI).regularPartSpacetime hI' hIn' hc').sliceVolume t S' := by
  refine iSup_le fun k => iSup_le fun φ => iSup_le fun hφ => iSup_le fun ht =>
    iSup_le fun U => iSup_le fun hU => iSup_le fun hUS => iSup_le fun hd => ?_
  choose cs hcs using hφ
  have he : φ = fun j => (cs j).toRegularPartChart := funext fun j => (hcs j).symm
  subst he
  let c' : Fin k → (F.restrict hJI).RegularChart := fun j =>
    (cs j).restrictFlowTime hJI hJ hopen hleft
  have ht' : ∀ j, t ∈ (c' j).toRegularPartChart.times := fun j =>
    ⟨⟨(ht j).1, htJ⟩, inter_mem (nhdsWithin_mono _ hJI (ht j).2) self_mem_nhdsWithin⟩
  refine le_iSup_of_le k (le_iSup_of_le (fun j => (c' j).toRegularPartChart) ?_)
  refine le_iSup_of_le (fun j => ⟨c' j, rfl⟩) (le_iSup_of_le ht' (le_iSup_of_le U ?_))
  refine le_iSup_of_le hU (le_iSup_of_le ?_ (le_iSup_of_le ?_ le_rfl))
  · rintro j _ ⟨y, hy, hty, rfl⟩
    exact hS _ ((cs j).toRegularPartChart (y, ⟨t, ht j⟩)).2 (hUS j ⟨y, hy, ht j, rfl⟩)
  · intro j l hjl
    refine disjoint_left.mpr ?_
    rintro _ ⟨y, hy, hty, rfl⟩ ⟨y', hy', hty', he⟩
    refine disjoint_left.mp (hd hjl) ⟨y, hy, ht j, rfl⟩ ⟨y', hy', ht l, ?_⟩
    apply Subtype.ext
    exact congrArg (fun z : (F.restrict hJI).regularPart =>
      (F.restrictSpaceTimeEquiv hJI z.val).val) he

end Generic

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-- **Window regular P-star slices of a row have at most the row volume.** -/
theorem LimitRow.window_sliceVolume_parabolicNeighborhood_le [NeZero (Module.finrank ℝ E)]
    {Y : ℝ} (X : LimitRow.{u} E Y) {w : ℝ} (hw : X.shiftStart < w)
    (hI : (X.slabPair.restrict
      (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo w 0 ⊆ _)).times.OrdConnected)
    (hIn : (X.slabPair.restrict
      (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo w 0 ⊆ _)).times.Nontrivial)
    (hc : ∀ c₁ c₂ : (X.slabPair.restrict
      (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo w 0 ⊆ _)).flow.RegularChart,
        c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    (x : (X.slabPair.restrict
      (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo w 0 ⊆ _)).flow.SpaceTime)
    (A m p : ℝ≥0) (hb : (x.time : ℝ) - m ∈ (X.slabPair.restrict
      (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo w 0 ⊆ _)).times)
    (t : ℝ) (ht : t ∈ Icc X.shiftStart 0) (hbk : (x.time : ℝ) - m ∈ Icc X.shiftStart 0) :
    ((X.slabPair.restrict
      (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo w 0 ⊆ _)).flow.regularPartSpacetime
        hI hIn hc).sliceVolume t
      (((↑) : (X.slabPair.restrict
        (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo w 0 ⊆ _)).flow.regularPart → _) ⁻¹'
        (X.slabPair.restrict
          (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo w 0 ⊆ _)).flow.parabolicNeighborhood
            x A m p hb) ≤
      sliceVolume X.shiftMetric t
        {y | (⟨⟨t, ht⟩, y⟩ : X.slabFlow.SpaceTime) ∈
          X.slabFlow.parabolicNeighborhood ⟨⟨x.time, x.time.2.2⟩, x.point.val⟩ A m p hbk} := by
  classical
  let W := (X.slabPair.restrict
    (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo w 0 ⊆ _)).flow
  by_cases htw : t ∈ Ioo w 0
  swap
  · refine (sliceVolume_eq_zero_of_forall_time_ne _ t _ fun z _ hzt => htw ?_).le.trans
      bot_le
    change ((z : W.SpaceTime).time : ℝ) = t at hzt
    rw [← hzt]
    exact (z : W.SpaceTime).time.2.1.2
  -- the identity chart of the row on `J' = (shiftStart, 0) ∩ (w, 0)`
  let J' : Set ℝ := Ioo X.shiftStart 0 ∩ Ioo w 0
  have htJ : t ∈ J' := ⟨⟨hw.trans htw.1, htw.2⟩, htw⟩
  have hJ'o : IsOpen J' := isOpen_Ioo.inter isOpen_Ioo
  have hJ'c : OrdConnected J' := ordConnected_Ioo.inter ordConnected_Ioo
  have hJ's : J' ⊆ Icc X.shiftStart 0 := fun r hr => Ioo_subset_Icc_self hr.1
  have hJ'W : J' ⊆ (Icc X.shiftStart 0 ∩ Ioo w 0) ∩ Icc X.shiftStart 0 :=
    fun r hr => ⟨⟨hJ's hr, hr.2⟩, hJ's hr⟩
  have hJ'l : ∀ r ∈ J', ∃ s ∈ J', s < r := by
    intro r hr
    have h1 : max X.shiftStart w < r := max_lt hr.1.1 hr.2.1
    have h2 := le_max_left X.shiftStart w
    have h3 := le_max_right X.shiftStart w
    refine ⟨(max X.shiftStart w + r) / 2, ⟨⟨by linarith, by linarith [hr.1.2]⟩,
      ⟨by linarith, by linarith [hr.1.2]⟩⟩, by linarith⟩
  have hflowE := X.shift_isRicciFlowOn.mono hJ's
  have hKE := X.shift_isEvolvingHeatKernelOn.mono hJ's
  have hflowR : RicciFlow.Geometry.Flow.IsRicciFlowOn
      (fun t => modelChangedMetric (X.shiftMetric t)) J' :=
    (isRicciFlowOn_modelChanged X.shiftStart_lt X.shift_isRicciFlowOn).mono hJ's
  have hKR : IsEvolvingHeatKernelOn (fun t => modelChangedMetric (X.shiftMetric t))
      J' (X.shiftKernel : KernelFunction (ModelChanged E X.M)) :=
    (isEvolvingHeatKernelOn_modelChanged X.shift_isEvolvingHeatKernelOn
      X.shift_isRicciFlowOn.metric_local_extension).mono hJ's
  have hfull : ∀ r : J', (X.slabConjugate.probability ⟨r, hJ's r.2⟩ :
      Measure (X.slabFlow.Slice ⟨r, hJ's r.2⟩)).support = univ := fun r =>
    X.thm1528Pole_slabConjugate_support_eq_univ ⟨r, r.2.1⟩
  let c : (X.slabFlow.restrict hJ's).RegularChart :=
    (regularChartOfRicciFlowOn hJ'c hJ'l hflowR hKR).mapFlowIsometry
      (modelChangeFlowIsometry hJ'c hflowE hKE hflowR hKR)
  let iso := ofConjugateHeatFlowSupportFlowIsometry X.slabConjugate hJ's hfull
  let c' : (X.slabPair.flow.restrict hJ's).RegularChart := c.mapFlowIsometry iso.symm
  let iso3 : FlowIsometry (X.slabPair.flow.restrict hJ's) (W.restrict hJ'W) :=
    FlowIsometry.refl _
  have hopen : IsOpen (Subtype.val ⁻¹' J' :
      Set ↥((Icc X.shiftStart 0 ∩ Ioo w 0) ∩ Icc X.shiftStart 0)) :=
    hJ'o.preimage continuous_subtype_val
  have hleft : ∀ r : J', IsLeftAccumulationTime J' r := by
    intro r
    apply _root_.Bamler.MetricFlow.isLeftAccumulationTime_of_ordConnected hJ'c r
    obtain ⟨s, hs, hsr⟩ := hJ'l r r.2
    exact ⟨⟨s, hs⟩, hsr⟩
  let ψ : W.RegularChart :=
    (c'.mapFlowIsometry iso3).liftTimeRestrictionOfLeftAccumulation hopen hleft
  have hct : t ∈ ψ.toRegularPartChart.times :=
    ⟨htJ, mem_nhdsWithin_of_mem_nhds (hJ'o.mem_nhds htJ)⟩
  let V : Set ψ.Carrier := {y | (⟨⟨t, ht⟩, (y : X.M)⟩ : X.slabFlow.SpaceTime) ∈
    X.slabFlow.parabolicNeighborhood ⟨⟨x.time, x.time.2.2⟩, x.point.val⟩ A m p hbk}
  have hcover : (W.regularPartSpacetime hI hIn hc).sliceOf
      (((↑) : W.regularPart → W.SpaceTime) ⁻¹' W.parabolicNeighborhood x A m p hb) t ⊆
      (W.regularPartSpacetime hI hIn hc).chartSliceImage ψ.toRegularPartChart t V := by
    rintro ⟨⟨tz, zp⟩, hzreg⟩ hz
    have hzt : (tz : ℝ) = t := hz.2
    obtain ⟨tz, htz⟩ := tz
    change tz = t at hzt
    subst hzt
    refine ⟨zp.val, ?_, hct, ?_⟩
    · exact (mem_parabolicNeighborhood_ofConjugateHeatFlowSupport_iff X.slabConjugate
        ⟨⟨x.time, x.time.2.2⟩, x.point⟩ ⟨⟨tz, htz.2⟩, zp⟩ A m p hbk).mp hz.1
    · apply Subtype.ext
      rfl
  rw [sliceVolume_eq_sliceVolume_sliceOf]
  refine (RicciFlowSpacetime.sliceVolume_le_of_subset_chartSliceImage
    (𝓢 := W.regularPartSpacetime hI hIn hc) ⟨ψ, rfl⟩ hct hcover).trans (le_of_eq ?_)
  exact congrArg (fun μ : Measure X.M => μ _) (sliceVolume_modelChanged X.shiftMetric t)

/-! ## The case `t_q < 0` -/

/-- **The row-to-limit P-star volume transfer for `t_q < 0`**, at general radii
`A₀ < A₁`, `m₀ < m₁`, `p₀ < p₁`. For `t ≥ 0` the regular part has no point at time `t`
(`thm1560RegularBeforePole`). Otherwise, on the window `(w, 0)` of a far tail, with `w` below
`t`, the limit base time and the row base times, the generic
`sliceVolume_le_of_eventually_parabolicNeighborhood_sliceVolume_le` applies: `ℛ ⊆ ℛ*`
(`LimitRowRegularStarStatement`) gives the smooth-set hypothesis, and the window stage
volumes are bounded by the row volumes (`LimitRow.window_sliceVolume_parabolicNeighborhood_le`).
The window limit volume dominates the limit volume
(`regularPartSpacetime_sliceVolume_le_restrict`). -/
theorem rowPStarVolume_core [NeZero (Module.finrank ℝ E)]
    (hstar : LimitRowRegularStarStatement.{u} E) {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0)) {φ : ℕ → ℕ}
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C)
    (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
    (hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    (q : R.flow.SpaceTime) (hq : (q.time : ℝ) < 0)
    (a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime) (ha : LimitRowPointConverges C q a)
    {A₀ A₁ m₀ m₁ p₀ p₁ : ℝ≥0} (hA : A₀ < A₁) (hm : m₀ < m₁) (hp : p₀ < p₁)
    (hb₀ : (q.time : ℝ) - m₀ ∈ R.times) (t : ℝ) (B : ℝ≥0∞)
    (hrow : ∀ᶠ k in atTop, ∀ (ht : t ∈ Icc (Z (φ k)).shiftStart 0)
      (hbk : ((a k).time : ℝ) - (m₁ : ℝ) ∈ Icc (Z (φ k)).shiftStart 0),
      sliceVolume (Z (φ k)).shiftMetric t
        {y | (⟨⟨t, ht⟩, y⟩ : (Z (φ k)).slabFlow.SpaceTime) ∈
          (Z (φ k)).slabFlow.parabolicNeighborhood ⟨(a k).time, (a k).point.val⟩
            A₁ m₁ p₁ hbk} ≤ B) :
    (thm1560Spacetime R.flow hI hIn hcompat).sliceVolume t
      (((↑) : R.flow.regularPart → R.flow.SpaceTime) ⁻¹'
        R.flow.parabolicNeighborhood q A₀ m₀ p₀ hb₀) ≤ B := by
  have hR : R.times = Iic 0 := hZ.2.1
  by_cases ht0 : 0 ≤ t
  · refine (sliceVolume_eq_zero_of_forall_time_ne _ t _ fun z _ hzt => ?_).le.trans bot_le
    have h := thm1560RegularBeforePole hstar Y Z hlim φ R C hZ z
    change ((z : R.flow.SpaceTime).time : ℝ) = t at hzt
    linarith
  push Not at ht0
  have hm' : (m₀ : ℝ) < m₁ := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m₀ := m₀.2
  set w : ℝ := min t ((q.time : ℝ) - m₁) - 1 with hwdef
  have hwt : w < t := by
    have := min_le_left t ((q.time : ℝ) - m₁)
    linarith
  have hwq : w < (q.time : ℝ) - m₁ := by
    have := min_le_right t ((q.time : ℝ) - m₁)
    linarith
  have hw0 : w < 0 := by linarith
  obtain ⟨N, hN⟩ := hZ.exists_setting_restrict hlim w
  have hev : ∀ᶠ k in atTop, ((a k).time : ℝ) ∈ Ioo (w + m₁) 0 :=
    ha.tendsto_time.eventually (Ioo_mem_nhds (by linarith) hq)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hev.and hrow)
  set M := max N N₁ with hMdef
  obtain ⟨hlt, hS⟩ := hN M (le_max_left _ _)
  have hκ : StrictMono (fun k : ℕ => k + M) := fun _ _ h => Nat.add_lt_add_right h M
  set XA := limitRowFamilyPoint q a with hXA
  have htA : ∀ o : Option ℕ, ((XA (o.map (fun k => k + M))).time : ℝ) ∈ Ioo w 0 := by
    intro o
    cases o with
    | none =>
      change (q.time : ℝ) ∈ Ioo w 0
      exact ⟨by linarith, hq⟩
    | some k =>
      change ((a (k + M)).time : ℝ) ∈ Ioo w 0
      have h := (hN₁ (k + M) (by omega)).1
      exact ⟨by linarith [h.1, m₁.2], h.2⟩
  have hwA := restrictCorrespondence_pointConvergesWithin_of_mem (limitRowTail Z φ R M)
    (C.reindex (Option.map (fun k => k + M))) (Ioo w 0)
    (fun o : Option ℕ => (XA (o.map (fun k => k + M))).time) htA
    (fun o : Option ℕ => (XA (o.map (fun k => k + M))).point) ∅ (ha.comp_strictMono hκ)
  let WA : ∀ o, (limitRowWindow Z φ R M w o).flow.SpaceTime := fun o =>
    ⟨⟨(XA (o.map (fun k => k + M))).time,
      ⟨⟨(limitRowTail Z φ R M o).subset (XA (o.map (fun k => k + M))).time.2, htA o⟩,
        (XA (o.map (fun k => k + M))).time.2⟩⟩, (XA (o.map (fun k => k + M))).point⟩
  have hWA : (limitRowWindowCorrespondence Z φ R C M w).PointConvergesWithin
      (fun o => (WA o).time) (fun o => (WA o).point) (∅ ∩ Ioo w 0) := hwA
  rw [empty_inter] at hWA
  have hmemR : ∀ s : ℝ, s ≤ 0 → s ∈ R.times := fun s h => by rw [hR]; exact h
  have hbW₀ : ((WA none).time : ℝ) - m₀ ∈ (limitRowWindow Z φ R M w none).times :=
    ⟨⟨show (q.time : ℝ) - m₀ ≤ 0 by linarith, by change w < (q.time : ℝ) - m₀; linarith,
      by change (q.time : ℝ) - m₀ < 0; linarith⟩, hb₀⟩
  have hbW₁ : ((WA none).time : ℝ) - m₁ ∈ (limitRowWindow Z φ R M w none).times :=
    ⟨⟨show (q.time : ℝ) - m₁ ≤ 0 by linarith [m₁.2], hwq,
      by change (q.time : ℝ) - m₁ < 0; linarith [m₁.2]⟩,
      hmemR _ (by change (q.time : ℝ) - m₁ ≤ 0; linarith [m₁.2])⟩
  have htop : ∃ s ∈ (limitRowWindow Z φ R M w none).times, t < s :=
    ⟨t / 2, ⟨⟨show t / 2 ≤ 0 by linarith, by linarith, by linarith⟩, hmemR _ (by linarith)⟩,
      by linarith⟩
  have hgen := sliceVolume_le_of_eventually_parabolicNeighborhood_sliceVolume_le hS WA hWA
    htop hA hm hp hbW₀ hbW₁
    (S := ((↑) : (limitRowWindow Z φ R M w none).flow.regularPart → _) ⁻¹'
      (limitRowWindow Z φ R M w none).flow.parabolicNeighborhood (WA none) A₀ m₀ p₀ hbW₀)
    (B := B) (fun z _ _ => hstar Y Z hlim φ R C hZ w M hS _ _ _ z.2) (fun _ hz => hz) ?_
  · -- the window limit volume dominates the limit volume
    refine le_trans ?_ hgen
    set Jw : Set ℝ := (Iic (0 : ℝ) ∩ Ioo w 0) ∩ R.times with hJwdef
    have hJc : Jw.OrdConnected :=
      (ordConnected_Iic.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Iic)
    have hJ : ∀ s : Jw, IsLeftAccumulationTime Jw s := by
      intro s
      have h1 : w < (s : ℝ) := s.2.1.2.1
      have h2 : (s : ℝ) < 0 := s.2.1.2.2
      refine isLeftAccumulationTime_of_ordConnected hJc s
        ⟨⟨(w + s) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
      · exact show (w + s) / 2 ≤ 0 by linarith
      · linarith
      · linarith
      · exact hmemR _ (by linarith)
      · exact show (w + s) / 2 < (s : ℝ) by linarith
    have hopen : IsOpen (Subtype.val ⁻¹' Jw : Set R.times) := by
      have he : (Subtype.val ⁻¹' Jw : Set R.times) = Subtype.val ⁻¹' Ioo w 0 := by
        ext s
        exact ⟨fun h => h.1.2, fun h => ⟨⟨(show (s : ℝ) < 0 from h.2).le, h⟩, s.2⟩⟩
      rw [he]
      exact isOpen_Ioo.preimage continuous_subtype_val
    have htJ : t ∈ Jw := ⟨⟨ht0.le, hwt, ht0⟩, hmemR _ ht0.le⟩
    exact regularPartSpacetime_sliceVolume_le_restrict R.flow inter_subset_right hJc hopen hJ
      hI hIn hcompat _ _ _ htJ _ _ fun z' _ hzS => hzS
  · -- the window stage volumes are the row volumes
    refine Eventually.of_forall fun i => ?_
    obtain ⟨htime, hrowk⟩ := hN₁ (i + M) (by omega)
    have hbk : ((a (i + M)).time : ℝ) - m₁ ∈ Icc (Z (φ (i + M))).shiftStart 0 :=
      ⟨by linarith [hlt i, htime.1], by linarith [htime.2, m₁.2]⟩
    have hbW : ((WA (some i)).time : ℝ) - m₁ ∈ (limitRowWindow Z φ R M w (some i)).times :=
      ⟨⟨hbk, by change w < ((a (i + M)).time : ℝ) - m₁; linarith [htime.1],
        by change ((a (i + M)).time : ℝ) - m₁ < 0; linarith [htime.2, m₁.2]⟩, hbk⟩
    have htk : t ∈ Icc (Z (φ (i + M))).shiftStart 0 := ⟨by linarith [hlt i], ht0.le⟩
    exact ⟨hbW, ((Z (φ (i + M))).window_sliceVolume_parabolicNeighborhood_le (hlt i)
      _ _ _ (WA (some i)) A₁ m₁ p₁ hbW t htk hbk).trans (hrowk htk hbk)⟩

/-! ## The frozen statement -/

/-- **`Thm1560RowPStarVolumeLimitStatement`** (Bamler III, proof of `Lem_limit_HK_bound`(b)).
For `t_q < 0` this is `rowPStarVolume_core` at `(r, r², r²) < (2r, 2r², 2r²)`. For `t_q = 0`,
let `q' = (z, -e)` with `z` an `H`-centre of `ν_{q; -e}`, `3e < r²`, `√(He) < r/4`, so
`q' ∈ P*(q; r/4, -e, 0)`; take row points `a'ₖ → q'`. Then
`P*(q; r, r², r²) ⊆ P*(q'; r + r/4, r², r² + e)` (triangle inequality at the base time
`-e - r²`), and by `Lem_conv_P_star` eventually `a'ₖ ∈ P*(aₖ; r/2, r², 1)`, whence
`P*(a'ₖ; r + r/2, r² + e, r² + 2e) ⊆ P*(aₖ; 2r, 2r², 2r²)`; `rowPStarVolume_core` at `q'`
concludes. -/
theorem thm1560RowPStarVolumeLimit : Thm1560RowPStarVolumeLimitStatement.{u} E := by
  intro hstar _ Y Z hlim φ R C hZ hI hIn hcompat q a ha r hr hb t B hrow
  have hR : R.times = Iic 0 := hZ.2.1
  have hr' : (0 : ℝ) < r := hr
  have hmemR : ∀ s : ℝ, s ≤ 0 → s ∈ R.times := fun s h => by rw [hR]; exact h
  have hq0 : (q.time : ℝ) ≤ 0 := hR.subset q.time.2
  have h2r : r < 2 * r := by
    rw [two_mul]
    exact lt_add_of_pos_left r hr
  have h2r2 : r ^ 2 < 2 * r ^ 2 := by
    rw [two_mul]
    exact lt_add_of_pos_left _ (pow_pos hr 2)
  rcases hq0.lt_or_eq with hq | hq
  · exact rowPStarVolume_core hstar hlim hZ hI hIn hcompat q hq a ha h2r h2r2 h2r2 hb t B hrow
  -- the centre shift at `t_q = 0`
  set H : ℝ≥0 := bamlerHn (Module.finrank ℝ E) with hHdef
  have hconc : R.flow.IsHConcentrated H := (hZ.2.2.2.1 (Iic 0) subset_rfl).concentrated
  set eR : ℝ := (r : ℝ) ^ 2 / (64 * ((H : ℝ) + 1)) with heRdef
  have hH0 : (0 : ℝ) ≤ H := H.2
  have heR0 : 0 < eR := by positivity
  set e : ℝ≥0 := eR.toNNReal with hedef
  have he : (e : ℝ) = eR := Real.coe_toNNReal _ heR0.le
  have he3 : 3 * (e : ℝ) < (r : ℝ) ^ 2 := by
    rw [he, heRdef, mul_div_assoc']
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [pow_pos hr' 2]
  have heH : Real.sqrt ((H : ℝ) * e) < (r : ℝ) / 4 := by
    rw [Real.sqrt_lt' (by positivity), he, heRdef]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [pow_pos hr' 2]
  have he0 : (0 : ℝ) < e := by rw [he]; exact heR0
  have hbq : (q.time : ℝ) - e ∈ R.times := hmemR _ (by linarith)
  let sR : R.times := ⟨(q.time : ℝ) - e, hbq⟩
  have hsq : sR ≤ q.time := sub_le_self _ e.2
  obtain ⟨z, hz⟩ := R.flow.exists_isHCenter hconc sR q.time hsq q.point
  let q' : R.flow.SpaceTime := ⟨sR, z⟩
  have hq't : (q'.time : ℝ) = (q.time : ℝ) - e := rfl
  have hq'mem : q' ∈ R.flow.parabolicNeighborhood q (r / 4) e 0 hbq := by
    refine ⟨le_rfl, ?_, ?_⟩
    · change (q.time : ℝ) - e ≤ (q.time : ℝ) + ((0 : ℝ≥0) : ℝ)
      push_cast
      linarith
    · change wassersteinOnePrimal (R.flow.kernelProbability sR q.time hsq q.point)
        (R.flow.kernelProbability sR sR le_rfl z) < _
      rw [kernelProbability_self, wassersteinOnePrimal_comm]
      refine (R.flow.wassersteinOnePrimal_le_of_isHCenter sR q.time hsq hz).trans_lt ?_
      have hsub : (q.time : ℝ) - (sR : ℝ) = e := by
        change (q.time : ℝ) - ((q.time : ℝ) - e) = e
        ring
      rw [hsub, ← ENNReal.ofReal_coe_nnreal]
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
      push_cast
      exact heH
  have hr2 : ((r ^ 2 : ℝ≥0) : ℝ) = (r : ℝ) ^ 2 := by push_cast; ring
  have h2r2' : ((2 * r ^ 2 : ℝ≥0) : ℝ) = 2 * (r : ℝ) ^ 2 := by push_cast; ring
  have hre : ((r ^ 2 + e : ℝ≥0) : ℝ) = (r : ℝ) ^ 2 + e := by push_cast; ring
  have hr2e : ((r ^ 2 + 2 * e : ℝ≥0) : ℝ) = (r : ℝ) ^ 2 + 2 * e := by push_cast; ring
  -- row points converging to `q'`
  obtain ⟨a', ha', -⟩ := exists_limitRowPointConverges hZ q'
  have hss := (LimitRow.shiftStart_tendsto_atBot Z hlim).comp hZ.1.tendsto_atTop
  have hta := ha.tendsto_time
  have hta' := ha'.tendsto_time
  have hdiff : ∀ᶠ k in atTop, ((a' k).time : ℝ) - (a k).time ∈
      Ioo ((e : ℝ) - (r : ℝ) ^ 2) ((r : ℝ) ^ 2 - 2 * e) :=
    (hta'.sub hta).eventually
      (Ioo_mem_nhds (by rw [hq't]; linarith) (by rw [hq't]; linarith))
  have hlow : ∀ᶠ k in atTop, (q.time : ℝ) - 1 < (a k).time :=
    hta.eventually (lt_mem_nhds (by linarith))
  have hst : ∀ᶠ k in atTop, (Z (φ k)).shiftStart < (q.time : ℝ) - 1 - 3 * (r : ℝ) ^ 2 :=
    hss.eventually (eventually_lt_atBot _)
  have hsrc : ∀ᶠ k in atTop, ((limitRowFamilyPoint q a (some k)).time : ℝ) -
      ((r ^ 2 : ℝ≥0) : ℝ) ∈ (limitRowFamily Z φ R (some k)).times := by
    filter_upwards [hlow, hst] with k h1 h2
    have h0 : ((a k).time : ℝ) ≤ 0 := (a k).time.2.2
    refine ⟨?_, ?_⟩
    · change (Z (φ k)).shiftStart ≤ ((a k).time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ)
      rw [hr2]
      nlinarith
    · change ((a k).time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ≤ 0
      rw [hr2]
      nlinarith
  have hA4 : r / 4 < r / 2 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    linarith
  have hme : e < r ^ 2 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    nlinarith
  have hclose := eventually_mem_parabolicNeighborhood_of_pointConverges hZ.2.2.2.2.2.2.2 hI
    (limitRowFamilyPoint q a) (limitRowFamilyPoint q' a') ha ha'
    (A₀ := r / 4) (A₁ := r / 2) (m₀ := e) (m₁ := r ^ 2) (p₀ := 0) (p₁ := 1)
    hA4 hme zero_lt_one hbq hb hsrc hq'mem
  -- the shifted centre
  have hb' : (q'.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ∈ R.times :=
    hmemR _ (by rw [hq't, hr2]; nlinarith)
  have hA' : r + r / 4 < r + r / 2 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    linarith
  have hm'' : r ^ 2 < r ^ 2 + e := by
    rw [← NNReal.coe_lt_coe, hre, ← hr2]
    push_cast
    linarith
  have hp'' : r ^ 2 + e < r ^ 2 + 2 * e := by
    rw [← NNReal.coe_lt_coe, hre, hr2e]
    linarith
  have hcore := rowPStarVolume_core hstar hlim hZ hI hIn hcompat q' (by rw [hq't]; linarith)
    a' ha' hA' hm'' hp'' hb' t B ?_
  · -- `P*(q; r, r², r²) ⊆ P*(q'; r + r/4, r², r² + e)` in the limit
    refine le_trans (RicciFlowSpacetime.sliceVolume_mono ?_) hcore
    intro y hy
    obtain ⟨hl, hu, hc⟩ := hy
    let b : R.times := ⟨(q'.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ), hb'⟩
    let b₂ : R.times := ⟨(q.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ), hb⟩
    have h1 : b ≤ sR := by
      change (q'.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ≤ (q.time : ℝ) - e
      rw [hq't, hr2]
      nlinarith
    have h2 : b ≤ b₂ := by
      change (q'.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ) ≤ (q.time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ)
      rw [hq't]
      linarith
    have htri := wassersteinOnePrimal_kernel_triangle R.flow b sR b₂ q' q y.val h1 h2
      (le_refl sR) hsq (sub_le_self _ (r ^ 2).2) hl
    have hc1 := hq'mem.2.2
    rw [wassersteinOnePrimal_comm] at hc1
    refine ⟨h2.trans hl, ?_, htri.trans_lt ?_⟩
    · change ((y.val.time : ℝ)) ≤ (q.time : ℝ) + ((r ^ 2 : ℝ≥0) : ℝ) at hu
      rw [hq't, hre]
      rw [hr2] at hu
      linarith
    · refine (ENNReal.add_lt_add hc1 hc).trans_le ?_
      rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
      push_cast
      linarith
  · -- eventually `P*(a'ₖ; r + r/2, r² + e, r² + 2e) ⊆ P*(aₖ; 2r, 2r², 2r²)` in the rows
    filter_upwards [hrow, hclose, hdiff, hlow, hst] with k hrk hck hdk hlk hsk
    intro ht hbk'
    obtain ⟨hb1, hc1⟩ := hck
    have h0 : ((a k).time : ℝ) ≤ 0 := (a k).time.2.2
    have hbk2 : ((a k).time : ℝ) - ((2 * r ^ 2 : ℝ≥0) : ℝ) ∈ Icc (Z (φ k)).shiftStart 0 :=
      ⟨by rw [h2r2']; nlinarith, by rw [h2r2']; nlinarith⟩
    refine le_trans (measure_mono ?_) (hrk ht hbk2)
    intro y hy
    have hc1' := (mem_parabolicNeighborhood_ofConjugateHeatFlowSupport_iff
      (Z (φ k)).slabConjugate (a k) (a' k) _ _ _ hb1).mp hc1
    obtain ⟨hl1, hu1, hd1⟩ := hc1'
    obtain ⟨hl2, hu2, hd2⟩ := hy
    let F := (Z (φ k)).slabFlow
    let X : F.SpaceTime := ⟨(a k).time, (a k).point.val⟩
    let X' : F.SpaceTime := ⟨(a' k).time, (a' k).point.val⟩
    let Yp : F.SpaceTime := ⟨⟨t, ht⟩, y⟩
    let b : Icc (Z (φ k)).shiftStart 0 := ⟨((a k).time : ℝ) - ((2 * r ^ 2 : ℝ≥0) : ℝ), hbk2⟩
    let b₁ : Icc (Z (φ k)).shiftStart 0 := ⟨((a k).time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ), hb1⟩
    let b₂ : Icc (Z (φ k)).shiftStart 0 :=
      ⟨((a' k).time : ℝ) - ((r ^ 2 + e : ℝ≥0) : ℝ), hbk'⟩
    have h1 : b ≤ b₁ := by
      change ((a k).time : ℝ) - ((2 * r ^ 2 : ℝ≥0) : ℝ) ≤ ((a k).time : ℝ) - ((r ^ 2 : ℝ≥0) : ℝ)
      rw [h2r2', hr2]
      nlinarith
    have h2 : b ≤ b₂ := by
      change ((a k).time : ℝ) - ((2 * r ^ 2 : ℝ≥0) : ℝ) ≤
        ((a' k).time : ℝ) - ((r ^ 2 + e : ℝ≥0) : ℝ)
      rw [h2r2', hre]
      linarith [hdk.1]
    have htri := wassersteinOnePrimal_kernel_triangle F b b₁ b₂ X X' Yp h1 h2
      (sub_le_self _ (r ^ 2).2) hl1 (sub_le_self _ (r ^ 2 + e).2) hl2
    refine ⟨h2.trans hl2, ?_, htri.trans_lt ?_⟩
    · change t ≤ ((a k).time : ℝ) + ((2 * r ^ 2 : ℝ≥0) : ℝ)
      change t ≤ ((a' k).time : ℝ) + ((r ^ 2 + 2 * e : ℝ≥0) : ℝ) at hu2
      rw [h2r2']
      rw [hr2e] at hu2
      linarith [hdk.2]
    · refine (ENNReal.add_lt_add hd1 hd2).trans_le ?_
      rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
      push_cast
      linarith

end RicciFlow.Bamler.Structure
