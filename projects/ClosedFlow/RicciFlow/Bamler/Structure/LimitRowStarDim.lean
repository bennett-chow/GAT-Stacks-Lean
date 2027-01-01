/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGlueProof
import RicciFlow.Bamler.MetricFlow.SliceBallDimension
import RicciFlow.Bamler.MetricFlow.RegularChartTimeRestriction
import RicciFlow.Bamler.MetricFlow.SmoothSetChartDim
import RicciFlow.Bamler.MetricFlow.OriginalRegularChart
import RicciFlow.Bamler.MetricFlow.ModelChangeTransport
import RicciFlow.Bamler.MetricFlow.FlowIsometryRegularChart
import RicciFlow.Bamler.MetricFlow.RegularChartTimeLift
import RicciFlow.Bamler.MetricFlow.ConjugateSupportFlowIsometry

/-! # The dimension child of the space-time glue

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31, journal
9.21, l.5430) and Lemma 9.23 (`Lem_smooth_conv_local`, l.5465).

`limitRowStarDim` proves `LimitRowStarDimStatement E` (`LimitRowSpacetimeGlueProof.lean`).

* **Rows.** Every regular chart with a point of a window row (slab start below `a`) has
  dimension `dim E` (`limitRowWindow_regularChart_dim_eq`): through that point passes the
  identity chart of the row read in `ℝ^{dim E}` (`LimitRow.exists_windowRegularChart_dim`, the
  construction of `LimitRow.exists_windowRegularChart` without its bounds), and two regular
  charts through one point have the same dimension.
* **Limit.** Lane C's `exists_regularChart_dim_eq_of_mem_smoothSet` (Lemma 9.23 and the local
  diffeomorphisms of the atlas form of Theorem 9.21) gives a `dim E`-dimensional chart of the
  window limit through the window point of `x ∈ ℛ*`; the window limit flow is the time
  restriction of `R`, so it lifts to a chart of `R` through `x`
  (`liftTimeRestrictionOfLeftAccumulation`), and `RegularChart.dim_eq_of_toSpaceTime_eq_of_mem`
  gives `c.dim = dim E` for the given chart `c`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence RicciFlow.Geometry.ModelChange
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A dimension-`dim E` chart through every point of a window row past the slab start**: the
identity chart of the translated row read in `ℝ^{dim E}` on `J' = (s₀, 0) ∩ (a, 0)`, carried
through the model change, the support identification and the open time lift (the construction
of `LimitRow.exists_windowRegularChart`, without its bounds). -/
theorem LimitRow.exists_windowRegularChart_dim [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (X : LimitRow.{u} E Y) (a : ℝ)
    (z : (X.slabPair.restrict
      (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.SpaceTime)
    (hz : X.shiftStart < z.time) :
    ∃ (ψ : (X.slabPair.restrict
        (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.RegularChart)
      (y : ψ.Carrier) (ht : (z.time : ℝ) ∈ ψ.times),
      ψ.toSpaceTime (y, ⟨_, ht⟩) = z ∧ ψ.dim = Module.finrank ℝ E := by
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
  exact ⟨ψ, (z.point.val : ModelChanged E X.M), htJ, rfl, rfl⟩

/-- **Every regular chart of a window row with a point has dimension `dim E`**, when every
slab of the tail starts below `a`. -/
theorem limitRowWindow_regularChart_dim_eq [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (M : ℕ)
    (a : ℝ) (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a) (k : ℕ)
    (c : (limitRowWindow Z φ R M a (some k)).flow.RegularChart) (q : c.Carrier × c.times) :
    c.dim = Module.finrank ℝ E := by
  have hz : (Z (φ (k + M))).shiftStart < ((c.toSpaceTime q).time : ℝ) :=
    (hlt k).trans (c.toSpaceTime q).time.2.1.2.1
  obtain ⟨ψ, y, ht, hψ, hdim⟩ :=
    (Z (φ (k + M))).exists_windowRegularChart_dim a (c.toSpaceTime q) hz
  exact (RegularChart.dim_eq_of_toSpaceTime_eq_of_mem c ψ q.2.2 ht hψ.symm).trans hdim

/-- **The dimension child of the space-time glue** (`LimitRowStarDimStatement E`): every regular
chart of `R` through a point of `ℛ*` has dimension `dim E`. -/
theorem limitRowStarDim : LimitRowStarDimStatement.{u} E := by
  intro _ Y Z _ φ R C hZ a M hlt hS hI hIn hcompat c p hp
  obtain ⟨hsw, hx⟩ := hp
  have hR : R.times = Iic 0 := hZ.2.1
  have hmem : ∀ r : ℝ, r ≤ 0 → r ∈ R.times := fun r h => by rw [hR]; exact h
  have hbelow : ∃ s ∈ Iic (0 : ℝ) ∩ Ioo a 0,
      ((limitRowWindowPoint Z φ R M a (c.toSpaceTime p).time.2 hsw
        (c.toSpaceTime p).point).time : ℝ) < s := by
    have h1 : a < ((c.toSpaceTime p).time : ℝ) := hsw.1
    have h2 : ((c.toSpaceTime p).time : ℝ) < 0 := hsw.2
    exact ⟨((c.toSpaceTime p).time : ℝ) / 2,
      ⟨show ((c.toSpaceTime p).time : ℝ) / 2 ≤ 0 by linarith, by linarith, by linarith⟩,
      show ((c.toSpaceTime p).time : ℝ) < ((c.toSpaceTime p).time : ℝ) / 2 by linarith⟩
  obtain ⟨ψ, b, ht, hψ, hdim⟩ := exists_regularChart_dim_eq_of_mem_smoothSet hS hI hIn hcompat
    (limitRowWindow_regularChart_dim_eq Z φ R M a hlt) _ hx hbelow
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
  have hJ : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times).OrdConnected :=
    (ordConnected_Iic.inter ordConnected_Ioo).inter (by rw [hR]; exact ordConnected_Iic)
  have hleft : ∀ t : ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times : Set ℝ),
      IsLeftAccumulationTime ((Iic (0 : ℝ) ∩ Ioo a 0) ∩ R.times) t := by
    intro t
    have h1 : a < (t : ℝ) := t.2.1.2.1
    have h2 : (t : ℝ) < 0 := t.2.1.2.2
    refine isLeftAccumulationTime_of_ordConnected hJ t ⟨⟨(a + t) / 2, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
    · exact show (a + t) / 2 ≤ 0 by linarith
    · linarith
    · linarith
    · exact hmem _ (by linarith)
    · exact show (a + t) / 2 < (t : ℝ) by linarith
  let ψ' : R.flow.RegularChart :=
    RegularChart.liftTimeRestrictionOfLeftAccumulation (F := R.flow)
      (hJI := inter_subset_right) ψ hopen hleft
  have hψ' : ψ'.toSpaceTime (b, ⟨_, ht⟩) = c.toSpaceTime p := by
    change (R.flow.restrictSpaceTimeEquiv inter_subset_right (ψ.toSpaceTime (b, ⟨_, ht⟩))).val =
      c.toSpaceTime p
    rw [hψ]
    rfl
  exact (RegularChart.dim_eq_of_toSpaceTime_eq_of_mem c ψ' p.2.2 ht hψ'.symm).trans hdim

end RicciFlow.Bamler.Structure
