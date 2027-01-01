/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560SlabRadiusClauses
import RicciFlow.Bamler.Structure.LimitRowStarDim
import RicciFlow.Bamler.Structure.LimitRowWindowRowChart
import RicciFlow.Bamler.MetricFlow.ChartRealization

/-! # The slab radius floor at points of `ℛ*` of a window

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_tdrrm` (l.4741–4870),
`Cl_rrm_RRstar_conv` (a), converse: at a point of `ℛ*` the Definition 9.20 witness bounds the
curvature on `P(x_k; ρ)`, which is an admissible curvature radius of the slab rows.

* `selbr_ofReal_le_slabRadius_of_rmBoundedOn` — the window form of Lane C's
  `ofReal_le_rowRadius_of_rmBoundedOn`: a regular-part bound `|Rm| ≤ ρ⁻²` on `P(q; ρ)` of a
  window row gives `r_Rm(q) ≥ r` for the slab radius, whenever `r ≤ ρ` and
  `[t(q) - r², t(q) + r²] ⊆ (s₀, 0) ∩ (a, 0)`. It reads the bound in the identity chart of the
  row in the model `ℝ^{dim E}` (the chart of `LimitRow.exists_windowRegularChart_dim`), with
  `RegularChart.curvDerivNorm_le_of_rmBoundedOn`, and `curvatureRadius_modelChanged`.
* `thm1560WindowStarSlabFloor` — `Thm1560WindowStarSlabFloorStatement`, proved: take the witness
  family with `r = min(ρ, √c)`, `c = min((t(x) - a)/2, -t(x)/2)`; hence `thm1560SlabRadiusPos`
  (`Lem_tdrrm`(c)), proved.
* `thm1560SlabRadiusZeroContinuity_of_frequentStar` — `Thm1560SlabRadiusZeroContinuityStatement`
  over one child `Thm1560SlabRadiusFrequentStarStatement` (l.4848–4859, (g), Bamler II
  Theorem 9.24): frequent radius `≥ ε` near `z` puts `z` in `ℛ*` of a window of `φ ∘ ψ`; the
  floor then gives `r̃(z) > 0`. Hence `thm1560SlabRadiusContinuous_of_frequentStar`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.ModelChange
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A regular-part curvature bound on a window row is a slab radius floor** (the window form
of Lane C's `ofReal_le_rowRadius_of_rmBoundedOn`). If `|Rm| ≤ ρ⁻²` on `P(q; ρ)` in the regular
part of the window row `[s₀, 0] ∩ (a, 0)` of `Z i`, `0 < r ≤ ρ` and
`[t(q) - r², t(q) + r²] ⊆ (s₀, 0) ∩ (a, 0)`, then `r_Rm(q) ≥ r` for the slab radius. -/
theorem selbr_ofReal_le_slabRadius_of_rmBoundedOn [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (i : ℕ) (a : ℝ)
    (hI : ((Z i).slabPair.restrict
      (inter_subset_left : Icc (Z i).shiftStart 0 ∩ Ioo a 0 ⊆ _)).times.OrdConnected)
    (hIn : ((Z i).slabPair.restrict
      (inter_subset_left : Icc (Z i).shiftStart 0 ∩ Ioo a 0 ⊆ _)).times.Nontrivial)
    (hc : ∀ c₁ c₂ : ((Z i).slabPair.restrict
      (inter_subset_left : Icc (Z i).shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.RegularChart,
      c₁.toRegularPartChart.Compatible c₂.toRegularPartChart)
    (q : ((Z i).slabPair.restrict
      (inter_subset_left : Icc (Z i).shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.regularPart)
    {ρ r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ)
    (hwin : Icc ((q.val.time : ℝ) - r ^ 2) ((q.val.time : ℝ) + r ^ 2) ⊆
      Ioo (Z i).shiftStart 0 ∩ Ioo a 0)
    (hRm : (((Z i).slabPair.restrict
      (inter_subset_left : Icc (Z i).shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.regularPartSpacetime
        hI hIn hc).RmBoundedOn ((((Z i).slabPair.restrict
      (inter_subset_left : Icc (Z i).shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.regularPartSpacetime
        hI hIn hc).parabolicBall q ρ) (ρ ^ 2)⁻¹) :
    ENNReal.ofReal r ≤
      selbrSlabRadius Z R i (show (Z i).M from q.val.point.val) (q.val.time : ℝ) := by
  have hρ : 0 < ρ := hr.trans_le hrρ
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  set t : ℝ := (q.val.time : ℝ) with ht_def
  let J' : Set ℝ := Ioo (Z i).shiftStart 0 ∩ Ioo a 0
  have hJ'o : IsOpen J' := isOpen_Ioo.inter isOpen_Ioo
  have hJ'c : OrdConnected J' := ordConnected_Ioo.inter ordConnected_Ioo
  have hJ's : J' ⊆ Icc (Z i).shiftStart 0 := fun r hr => Ioo_subset_Icc_self hr.1
  have hJ'W : J' ⊆ (Icc (Z i).shiftStart 0 ∩ Ioo a 0) ∩ Icc (Z i).shiftStart 0 :=
    fun r hr => ⟨⟨hJ's hr, hr.2⟩, hJ's hr⟩
  have hJ'l : ∀ r ∈ J', ∃ s ∈ J', s < r := by
    intro r hr
    have h1 : max (Z i).shiftStart a < r := max_lt hr.1.1 hr.2.1
    have h2 := le_max_left (Z i).shiftStart a
    have h3 := le_max_right (Z i).shiftStart a
    refine ⟨(max (Z i).shiftStart a + r) / 2, ⟨⟨by linarith, by linarith [hr.1.2]⟩,
      ⟨by linarith, by linarith [hr.1.2]⟩⟩, by linarith⟩
  have hwJ : Icc (t - r ^ 2) (t + r ^ 2) ⊆ J' := hwin
  have htmem : t ∈ Icc (t - r ^ 2) (t + r ^ 2) := ⟨by linarith, by linarith⟩
  have hflowE := (Z i).shift_isRicciFlowOn.mono hJ's
  have hKE := (Z i).shift_isEvolvingHeatKernelOn.mono hJ's
  have hflowR :=
    (isRicciFlowOn_modelChanged (Z i).shiftStart_lt (Z i).shift_isRicciFlowOn).mono hJ's
  have hKR := (isEvolvingHeatKernelOn_modelChanged (Z i).shift_isEvolvingHeatKernelOn
    (Z i).shift_isRicciFlowOn.metric_local_extension).mono hJ's
  have hfull : ∀ r : J', ((Z i).slabConjugate.probability ⟨r, hJ's r.2⟩ :
      Measure ((Z i).slabFlow.Slice ⟨r, hJ's r.2⟩)).support = univ := by
    intro r
    rw [MetricFlow.ConjugateHeatFlow.support_eq_sliceSupport _ _
      ⟨r, hJ's r.2⟩ ⟨0, (Z i).isGreatest_slab.1⟩ r.2.1.2]
    unfold LimitRow.slabFlow metricFlowOfRicciFlowOn
    exact sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ ordConnected_Icc _ _ _
      (t := ⟨0, (Z i).isGreatest_slab.1⟩) r.2.1.2
  let W := ((Z i).slabPair.restrict (inter_subset_left : Icc (Z i).shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow
  let iso3 : FlowIsometry ((Z i).slabPair.flow.restrict hJ's) (W.restrict hJ'W) :=
    FlowIsometry.refl _
  let iso : FlowIsometry (metricFlowOfRicciFlowOn hJ'c hflowR hKR) (W.restrict hJ'W) :=
    ((modelChangeFlowIsometry hJ'c hflowE hKE hflowR hKR).trans
      (ofConjugateHeatFlowSupportFlowIsometry (Z i).slabConjugate hJ's hfull).symm).trans iso3
  have hopen : IsOpen (Subtype.val ⁻¹' J' :
      Set ↥((Icc (Z i).shiftStart 0 ∩ Ioo a 0) ∩ Icc (Z i).shiftStart 0)) :=
    hJ'o.preimage continuous_subtype_val
  have hleft : ∀ r : J', IsLeftAccumulationTime J' r := by
    intro r
    apply MetricFlow.isLeftAccumulationTime_of_ordConnected hJ'c r
    obtain ⟨s, hs, hsr⟩ := hJ'l r r.2
    exact ⟨⟨s, hs⟩, hsr⟩
  let ψ : W.RegularChart :=
    ((regularChartOfRicciFlowOn hJ'c hJ'l hflowR hKR).mapFlowIsometry iso
      ).liftTimeRestrictionOfLeftAccumulation hopen hleft
  have hopenT : ∀ s ∈ J', s ∈ ψ.openTimes := fun s hs =>
    ⟨hs, mem_nhdsWithin_of_mem_nhds (hJ'o.mem_nhds hs)⟩
  have htO : t ∈ ψ.openTimes := hopenT t (hwJ htmem)
  have hcenter :
      ψ.toSpaceTime ((q.val.point.val : ModelChanged E (Z i).M), ⟨_, htO.1⟩) = q.val := rfl
  let S := (limitRowWindowNashSupportRow' Z id R 0 0 i).toNashSupportRow.solution
  have hadm : IsCurvatureRadius (modelChangedSolution S)
      (q.val.point.val : ModelChanged E (Z i).M) t r := by
    refine ⟨hr, fun s _ hst y hy => ?_⟩
    have habs := abs_le.mp hst
    have hsw : s ∈ Icc (t - r ^ 2) (t + r ^ 2) := ⟨by linarith, by linarith⟩
    have hseg : uIcc t s ⊆ ψ.openTimes := fun w hw =>
      hopenT w (hwJ ((ordConnected_Icc).uIcc_subset htmem hsw hw))
    have hsq : r ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hr.le hrρ 2
    have hw : s ∈ Icc (t - ρ ^ 2) (t + ρ ^ 2) := ⟨by linarith, by linarith⟩
    have hz : riemannianEDistOf (ψ.metric t) (q.val.point.val : ModelChanged E (Z i).M) y <
        ENNReal.ofReal ρ := hy.trans_le (ENNReal.ofReal_le_ofReal hrρ)
    have hcurv := ψ.curvDerivNorm_le_of_rmBoundedOn hI hIn hc htO hcenter (A := ρ) (Tm := ρ ^ 2)
      (Tp := ρ ^ 2) (K := (ρ ^ 2)⁻¹) hRm hw hseg hz
    change Real.sqrt (Tensor0SBundle.normSq0S ((modelChangedSolution S).base.metric s) y 4
      ((modelChangedSolution S).base.rm04 s y)) ≤ (ρ ^ 2)⁻¹ at hcurv
    apply hcurv.trans
    rw [← inv_pow]
    exact (sq_le_sq₀ (inv_nonneg.mpr hρ.le) (inv_nonneg.mpr hr.le)).mpr (inv_anti₀ hr hrρ)
  calc ENNReal.ofReal r ≤ curvatureRadius (modelChangedSolution S)
        ((show (Z i).M from q.val.point.val) : ModelChanged E (Z i).M) t := hadm.le_radius
    _ = _ := curvatureRadius_modelChanged S _ _

/-- **`Thm1560WindowStarSlabFloorStatement`** (Bamler III, `Cl_rrm_RRstar_conv` (a), converse,
in the proof of `Lem_tdrrm`, l.4772–4779; the window form of Lane C's
`exists_tdrrmConverges_liminf_rowRadius_pos`). The Definition 9.20 witness at `x` has
`|Rm| ≤ ρ⁻²` on `P(x_k; ρ)` in the regular parts of the window rows; with
`c = min((t(x) - a)/2, -t(x)/2)` and `r = min(ρ, √c)`, eventually
`[t(x_k) - r², t(x_k) + r²] ⊆ (a, 0)` and `selbr_ofReal_le_slabRadius_of_rmBoundedOn` applies. -/
theorem thm1560WindowStarSlabFloor : Thm1560WindowStarSlabFloorStatement.{u} E := by
  intro _ Y Z _ φ R C _ a M hlt hS hIn' x hx
  obtain ⟨w⟩ := hx
  have htw : (x.time : ℝ) ∈ Ioo a 0 := x.time.2.1.2
  set t : ℝ := (x.time : ℝ) with ht_def
  set c : ℝ := min ((t - a) / 2) (-t / 2) with hc_def
  have hcpos : 0 < c := lt_min (by linarith [htw.1]) (by linarith [htw.2])
  have hc1 : c ≤ (t - a) / 2 := min_le_left _ _
  have hc2 : c ≤ -t / 2 := min_le_right _ _
  set r : ℝ := min w.scale (Real.sqrt c) with hr_def
  have hr : 0 < r := lt_min w.scale_pos (Real.sqrt_pos.mpr hcpos)
  have hrρ : r ≤ w.scale := min_le_left _ _
  have hr2 : r ^ 2 ≤ c := by
    calc r ^ 2 ≤ Real.sqrt c ^ 2 := pow_le_pow_left₀ hr.le (min_le_right _ _) 2
      _ = c := Real.sq_sqrt hcpos.le
  refine ⟨extend x w.point, r, hr, rfl, w.converges, ?_⟩
  have htime : Tendsto (fun k => ((w.point k).time : ℝ)) atTop (𝓝 t) := w.converges.1
  filter_upwards [w.curvature, Metric.tendsto_nhds.mp htime c hcpos] with k hk hd
  obtain ⟨h, hRm⟩ := hk
  rw [Real.dist_eq, abs_lt] at hd
  refine selbr_ofReal_le_slabRadius_of_rmBoundedOn Z R (φ (k + M)) a _ _ _ ⟨w.point k, h⟩ hr
    hrρ (fun s hs => ⟨⟨?_, ?_⟩, ?_, ?_⟩) hRm
  · linarith [hlt k, hs.1, hd.1]
  · linarith [hs.2, hd.2]
  · linarith [hs.1, hd.1]
  · linarith [hs.2, hd.2]

/-! ## Zero continuity -/

variable (E) in
/-- **Child: frequent radius `≥ ε` near a point puts it in `ℛ*`** (Bamler III, proof of
`Lem_tdrrm`, l.4848–4859, with (g), citing Bamler II `SYNConvParabNbhd`, journal Theorem 9.24).
If `t(z) < 0` and `r̃ ≥ ε` at points `y` arbitrarily close to `z` (natural topology of `R`), then
`z` is a point of `ℛ*` of a window `(a, 0)` of a far tail of `φ ∘ ψ` (with `C` reindexed along
`ψ`) with its `Setting`.

*Why true.* At such `y` (regular, `r̃(y) ≥ ε`), `Lem_tdrrm`(g) gives
`P°(y; ε, -ε², T*) = P*(y; ε, -ε², T*) ∩ 𝒳_{(t(y) - ε², t(y) + T*)} ⊆ ℛ*`. As `y → z` in the
natural topology, the `W₁`-distances of the conjugate heat kernels of `y` and `z` at a common
earlier time become small, so `z ∈ P*(y; ε, -ε², ε²)` with `|t(z) - t(y)| → 0`. If
`t(z) < t(y) + T*` then `z ∈ P° ⊆ ℛ*`; otherwise the second part of (g) (the heat kernel
`K(z; ·)` tends to `0` on `B(y, r')(t)` as `t ↗ t(y) + T*`) forces the `W₁`-distance between the
kernels of `y` and `z` to stay `≳ ε`, contradicting `y → z`. -/
def Thm1560SlabRadiusFrequentStarStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (ψ : ℕ → ℕ) (Rad : R.flow.SpaceTime → ℝ≥0∞), Thm1560IsSlabWindowRadius Z φ R C ψ Rad →
      ∀ z : R.flow.SpaceTime, (z.time : ℝ) < 0 → ∀ ε : ℝ, 0 < ε →
        (∃ᶠ y in 𝓝 z, ENNReal.ofReal ε ≤ Rad y) →
        ∃ (a : ℝ) (M : ℕ) (_ : ∀ k, (Z (φ (ψ (k + M)))).shiftStart < a)
          (hS : Setting (limitRowWindow Z (φ ∘ ψ) R M a)
            (limitRowWindowCorrespondence Z (φ ∘ ψ) R (thm1528SubseqCorrespondence Z φ R C ψ)
              M a) (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
          (hIn' : ∀ o, (limitRowWindow Z (φ ∘ ψ) R M a o).times.Nontrivial)
          (x : (limitRowWindow Z (φ ∘ ψ) R M a none).flow.SpaceTime),
          (R.flow.restrictSpaceTimeEquiv inter_subset_right x).val = z ∧
          x ∈ smoothSet (limitRowWindowCorrespondence Z (φ ∘ ψ) R
            (thm1528SubseqCorrespondence Z φ R C ψ) M a) (∅ ∩ Ioo a 0)
            hS.ordConnected_times hIn' hS.regularPartsCompatible'

/-- **`Thm1560SlabRadiusZeroContinuityStatement` over the frequent-star child** (Bamler III,
`Lem_tdrrm`, l.4743). If `r̃` does not tend to `0` at `z`, then `r̃ ≥ ε` frequently near `z` for
some real `ε > 0`; the child puts `z` in `ℛ*` of a window of `φ ∘ ψ`, where the floor
`thm1560WindowStarSlabFloor` (for `φ ∘ ψ`) gives a window family converging to `z` with slab
radii `≥ r > 0`, whose limit is `r̃(z) = 0` (`Thm1560IsSlabWindowRadius`). -/
theorem thm1560SlabRadiusZeroContinuity_of_frequentStar
    (hfr : Thm1560SlabRadiusFrequentStarStatement.{u} E) :
    Thm1560SlabRadiusZeroContinuityStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ ψ Rad hRad z hz h0
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_contra hne
  have hfreq : ∃ᶠ y in 𝓝 z, ε < Rad y := by
    rw [Filter.not_eventually] at hne
    exact hne.mono fun y hy => lt_of_not_ge hy
  obtain ⟨e, -, he0, heε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have he : 0 < e := ENNReal.ofReal_pos.mp he0
  obtain ⟨a, M, hlt, hS, hIn', x, hxz, hx⟩ := hfr Y Z hlim φ R C hZ ψ Rad hRad z hz e he
    (hfreq.mono fun y hy => heε.le.trans hy.le)
  obtain ⟨X, r, hr, hX0, hXc, hXr⟩ := thm1560WindowStarSlabFloor Y Z hlim (φ ∘ ψ) R
    (thm1528SubseqCorrespondence Z φ R C ψ) (isLimitRowSlabLimit_subseq hZ hRad.1) a M hlt hS
    hIn' x hx
  have hT := hRad.2 z a M hlt hS X (by rw [hX0]; exact hxz) hXc
  have hle : ENNReal.ofReal r ≤ Rad z := ge_of_tendsto hT hXr
  rw [h0] at hle
  exact (ENNReal.ofReal_pos.mpr hr).ne' (le_antisymm hle bot_le)

/-! ## Headlines -/

/-- **`Thm1560SlabRadiusPosStatement`** (Bamler III, `Lem_tdrrm`(c), l.4746), proved:
`thm1560SlabRadiusPos_of_floor` over the proved floor `thm1560WindowStarSlabFloor`. -/
theorem thm1560SlabRadiusPos : Thm1560SlabRadiusPosStatement.{u} E :=
  thm1560SlabRadiusPos_of_floor thm1560WindowStarSlabFloor

/-- **`Thm1560SlabRadiusContinuousStatement` over the frequent-star child** (Bamler III,
`Lem_tdrrm`, l.4743): `thm1560SlabRadiusContinuous_of_zero` with
`thm1560SlabRadiusZeroContinuity_of_frequentStar`. -/
theorem thm1560SlabRadiusContinuous_of_frequentStar
    (hfr : Thm1560SlabRadiusFrequentStarStatement.{u} E) :
    Thm1560SlabRadiusContinuousStatement.{u} E :=
  thm1560SlabRadiusContinuous_of_zero (thm1560SlabRadiusZeroContinuity_of_frequentStar hfr)

end RicciFlow.Bamler.Structure
