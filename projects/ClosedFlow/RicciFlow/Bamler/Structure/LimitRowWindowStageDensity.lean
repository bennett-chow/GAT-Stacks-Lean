/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueLocalDensityProof
import RicciFlow.Bamler.Structure.Thm1560RegularKernelApproxProof
import RicciFlow.Bamler.Structure.Thm1560RowNashFloorProof

/-! # The stage density child of the local density glue, over its initial-time child

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31, journal
9.21(a), density line), proof l.6018–6186.

`limitRowWindowStageDensity_of_initial` proves `LimitRowWindowStageDensityStatement E`
(`LimitRowGlueLocalDensityProof.lean`) over `LimitRowWindowStageDensityInitialStatement E`, the
same identity at the slab start time `s = shiftStart` (reached only when the window starts
below the slab, `a < shiftStart`).

*Proof at a time `s > shiftStart`.* Let `c` be a regular chart of the window with
`s ∈ openTimes c`. The window's conjugate heat flow has a continuous density `v` in every chart
(`regularPartConjugateDensity`, journal Theorem 9.12(d)). On `(shiftStart, 0) ∩ (a, 0)` the
identity chart `ψ` of the translated row (read in `ℝ^{dim E}`, carried through the support
identification and lifted from the open time restriction, as in
`LimitRow.window_regularPartHeatKernel_eq`) pulls `ν_{p;s}` back to `K(p, T; ·, T + s) dg`
(`metricFlowOfRicciFlowOn_kernel`). Two continuous densities of one measure agree at points with
the same image (`RegularChart.density_eq_of_slice_eq_of_sigmaCompact`), and `ψ(y, s)` is the
point `y` itself; so `v(c(y, s)) = K(p, T; c(y, s), T + s)`, which gives both fields.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.ModelChange
open RicciFlow.Analysis.Heat.SmoothKernel DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

attribute [local instance] borelOf

variable (E) in
/-- **Child (the stage density at the slab start).** For a limit row `X` and a regular chart `c`
of the window `Icc shiftStart 0 ∩ Ioo a 0` of its slab pair with `shiftStart ∈ openTimes c`
(possible only if `a < shiftStart`), the slice `y ↦ K(p, T; c(y, shiftStart), T + shiftStart)`
is continuous and is the density of the pull-back of the window's conjugate heat flow at
`shiftStart`.

*Why true.* The slice of the window at `shiftStart` is the support of `ν_{p;shiftStart}`, an
open subset of the row manifold with the distance of `g(T + shiftStart)`; the slice map of `c`
is an injective local isometry into it, hence a smooth Riemannian isometric open embedding
(Myers–Steenrod), so the pull-back of `K(p, T; ·, T + shiftStart) dg(T + shiftStart)` is
`K(p, T; c(·, shiftStart), T + shiftStart) dg'_{shiftStart}`, and the kernel is smooth up to the
slab start since the row flow extends below it. -/
def LimitRowWindowStageDensityInitialStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (X : LimitRow.{u} E Y) (a t₀ : ℝ)
    (c : (X.slabPair.restrict
      (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.RegularChart)
    (hs : X.shiftStart ∈ c.openTimes) (hs₀ : X.shiftStart < t₀),
    Continuous (fun y => X.K X.p X.T (c.toSpaceTime (y, ⟨_, hs.1⟩)).point.val
        (X.T + X.shiftStart)) ∧
      Measure.comap (c.slice ⟨_, hs.1⟩)
          (((X.slabPair.restrict
            (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).conjugate.restrict
              (X.slabPair.restrict
                (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow
              (inter_subset_left : ((Icc X.shiftStart 0 ∩ Ioo a 0) ∩ Icc X.shiftStart 0) ∩
                Iio t₀ ⊆ _)).probability ⟨_, ⟨c.times_subset hs.1, hs₀⟩⟩).toMeasure =
        (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric X.shiftStart)).withDensity
          fun y => ENNReal.ofReal (X.K X.p X.T (c.toSpaceTime (y, ⟨_, hs.1⟩)).point.val
            (X.T + X.shiftStart))

namespace LimitRow

variable {Y : ℝ}

private local instance (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-- **The stage density at a time after the slab start.** See the module docstring. -/
theorem windowStageDensity_of_lt [NeZero (Module.finrank ℝ E)] (X : LimitRow.{u} E Y)
    (a t₀ : ℝ)
    (c : (X.slabPair.restrict
      (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow.RegularChart)
    {s : ℝ} (hs : s ∈ c.openTimes) (hs₀ : s < t₀) (hS : X.shiftStart < s) :
    Continuous (fun y => X.K X.p X.T (c.toSpaceTime (y, ⟨s, hs.1⟩)).point.val (X.T + s)) ∧
      Measure.comap (c.slice ⟨s, hs.1⟩)
          (((X.slabPair.restrict
            (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).conjugate.restrict
              (X.slabPair.restrict
                (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow
              (inter_subset_left : ((Icc X.shiftStart 0 ∩ Ioo a 0) ∩ Icc X.shiftStart 0) ∩
                Iio t₀ ⊆ _)).probability ⟨s, ⟨c.times_subset hs.1, hs₀⟩⟩).toMeasure =
        (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s)).withDensity
          fun y => ENNReal.ofReal (X.K X.p X.T (c.toSpaceTime (y, ⟨s, hs.1⟩)).point.val
            (X.T + s)) := by
  let W := (X.slabPair.restrict
    (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).flow
  have hsI : s ∈ (Icc X.shiftStart 0 ∩ Ioo a 0) ∩ Icc X.shiftStart 0 := c.times_subset hs.1
  have hsw : s ∈ Ioo a 0 := hsI.1.2
  have hs0 : s < 0 := hsw.2
  -- the identity chart `ψ` of the row on `J' = (shiftStart, 0) ∩ (a, 0)`
  let J' : Set ℝ := Ioo X.shiftStart 0 ∩ Ioo a 0
  have hsJ : s ∈ J' := ⟨⟨hS, hs0⟩, hsw⟩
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
  let cI : (X.slabFlow.restrict hJ's).RegularChart :=
    (regularChartOfRicciFlowOn hJ'c hJ'l hflowR hKR).mapFlowIsometry
      (modelChangeFlowIsometry hJ'c hflowE hKE hflowR hKR)
  let iso := ofConjugateHeatFlowSupportFlowIsometry X.slabConjugate hJ's hfull
  let c' : (X.slabPair.flow.restrict hJ's).RegularChart := cI.mapFlowIsometry iso.symm
  let iso3 : FlowIsometry (X.slabPair.flow.restrict hJ's) (W.restrict hJ'W) :=
    FlowIsometry.refl _
  have hopen : IsOpen (Subtype.val ⁻¹' J' :
      Set ↥((Icc X.shiftStart 0 ∩ Ioo a 0) ∩ Icc X.shiftStart 0)) :=
    hJ'o.preimage continuous_subtype_val
  have hleft : ∀ r : J', IsLeftAccumulationTime J' r := by
    intro r
    apply _root_.Bamler.MetricFlow.isLeftAccumulationTime_of_ordConnected hJ'c r
    obtain ⟨s, hs, hsr⟩ := hJ'l r r.2
    exact ⟨⟨s, hs⟩, hsr⟩
  let ψ : W.RegularChart :=
    (c'.mapFlowIsometry iso3).liftTimeRestrictionOfLeftAccumulation hopen hleft
  have hsc : s ∈ cI.times := hsJ
  have hsψ : s ∈ ψ.times := hsJ
  -- the row kernel from the pole is the density of `ν_{p;s}` in `ψ`
  have h0I : (0 : ℝ) ∈ Icc X.shiftStart 0 := X.isGreatest_slab.1
  have hKxy := X.shift_isEvolvingHeatKernelOn _ _ hs0 (ordConnected_Icc.out (hJ's hsJ) h0I)
  have hcont : Continuous fun y : X.M => X.shiftKernel (show X.M from X.p) 0 y s :=
    (continuous_of_kernelSmoothOn hKxy.smooth le_rfl hs0 le_rfl).comp
      (continuous_const.prodMk continuous_id)
  have hpos : ∀ y : X.M, 0 < X.shiftKernel (show X.M from X.p) 0 y s := fun y =>
    hKxy.positive _ _ le_rfl hs0 le_rfl (show X.M from X.p) y
  have hvol := sliceVolume_modelChanged X.shiftMetric s
  let pt : Icc X.shiftStart 0 := ⟨0, h0I⟩
  have hdens : Measure.comap (cI.slice ⟨s, hsc⟩)
      (X.slabFlow.kernel ⟨s, hJ's hsJ⟩ pt hs0.le (show X.M from X.p)) =
      (riemannianVolumeMeasure (𝓡 cI.dim) cI.Carrier (cI.metric s)).withDensity
        fun y => ENNReal.ofReal (X.shiftKernel (show X.M from X.p) 0 y s) := by
    refine (Measure.comap_id _).trans ?_
    refine (metricFlowOfRicciFlowOn_kernel ordConnected_Icc X.shift_isRicciFlowOn
      X.shift_isEvolvingHeatKernelOn
      (show (⟨s, hJ's hsJ⟩ : Icc X.shiftStart 0) ≤ pt from hs0.le)
      (show X.M from X.p)).trans ?_
    refine (ite_eq_right_iff.2 fun h => absurd h hs0.ne).trans ?_
    exact congrArg (fun m => m.withDensity
      fun y => ENNReal.ofReal (X.shiftKernel (show X.M from X.p) 0 y s)) hvol.symm
  -- the chart density of the window's conjugate heat flow before `t₀`
  let J : Set ℝ := ((Icc X.shiftStart 0 ∩ Ioo a 0) ∩ Icc X.shiftStart 0) ∩ Iio t₀
  have hJc : J.OrdConnected :=
    ((ordConnected_Icc.inter ordConnected_Ioo).inter ordConnected_Icc).inter ordConnected_Iio
  have hJr : ∀ r ∈ J, ∃ t ∈ J, r < t := by
    intro r hr
    have hr0 : r < 0 := hr.1.1.2.2
    have hrt : r < t₀ := hr.2
    have hm : r < min 0 t₀ := lt_min hr0 hrt
    have hm0 := min_le_left (0 : ℝ) t₀
    have hmt := min_le_right (0 : ℝ) t₀
    refine ⟨(r + min 0 t₀) / 2, ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ?_⟩, ?_⟩
    · linarith [hr.1.1.1.1]
    · linarith
    · linarith [hr.1.1.2.1]
    · linarith
    · linarith [hr.1.1.1.1]
    · linarith
    · change (r + min 0 t₀) / 2 < t₀
      linarith
    · linarith
  let μ' := (X.slabPair.restrict
    (inter_subset_left : Icc X.shiftStart 0 ∩ Ioo a 0 ⊆ _)).conjugate.restrict W
      (inter_subset_left : J ⊆ _)
  let v := regularPartConjugateDensity (F := W) (inter_subset_left : J ⊆ _) hJc μ'
  have hsJ2 : s ∈ J := ⟨hsI, hs₀⟩
  have hkern : (X.slabConjugate.probability ⟨s, hJ's hsJ⟩ :
      Measure (X.slabFlow.Slice ⟨s, hJ's hsJ⟩)) =
      X.slabFlow.kernel ⟨s, hJ's hsJ⟩ pt hs0.le (show X.M from X.p) := by
    rw [X.slabConjugate_probability_eq_kernel ⟨s, hJ's hsJ⟩]
    rfl
  have hmapk := (X.slabConjugate.map_onSupport_probability ⟨s, hJ's hsJ⟩).trans hkern
  have hwμ : Measure.comap (ψ.slice ⟨s, hsψ⟩) (μ'.probability ⟨s, hsJ2⟩).toMeasure =
      (riemannianVolumeMeasure (𝓡 ψ.dim) ψ.Carrier (ψ.metric s)).withDensity
        fun y => ENNReal.ofReal (X.shiftKernel (show X.M from X.p) 0 y s) := by
    let e := (iso.symm.slice ⟨s, hsc⟩).toHomeomorph.toMeasurableEquiv
    have hcomp := Measure.comap_comap
      (fun A hA => (cI.measurableEmbedding_slice_of_sigmaCompact hsc).measurableSet_image.mpr hA)
      e.injective (fun A hA => e.measurableSet_image.mpr hA)
      (μ'.probability ⟨s, hsJ2⟩).toMeasure
    refine hcomp.symm.trans ?_
    refine (congrArg (Measure.comap (cI.slice ⟨s, hsc⟩))
      (MeasurableEquiv.map_symm e).symm).trans ?_
    exact (congrArg (Measure.comap (cI.slice ⟨s, hsc⟩)) hmapk).trans hdens
  have hvμ := comap_eq_withDensity_regularPartConjugateDensity (F := W) inter_subset_left hJc μ'
    hJr c hs hsJ2
  have hvc := continuous_regularPartConjugateDensity_toSpaceTime (F := W) inter_subset_left hJc
    μ' hJr c hs hsJ2
  have hv0 := regularPartConjugateDensity_nonneg (F := W) inter_subset_left hJc μ' hJr
  have key : ∀ y : c.Carrier, X.K X.p X.T (c.toSpaceTime (y, ⟨s, hs.1⟩)).point.val (X.T + s) =
      v (c.toSpaceTime (y, ⟨s, hs.1⟩)) := by
    intro y
    have h := RegularChart.density_eq_of_slice_eq_of_sigmaCompact c ψ hs.1 hsψ
      (μ'.probability ⟨s, hsJ2⟩).toMeasure hvc hcont (fun _ => hv0 _) (fun y => (hpos y).le)
      hvμ hwμ (p := y)
      (q := ((c.toSpaceTime (y, ⟨s, hs.1⟩)).point.val : ModelChanged E X.M)) rfl
    rw [show v (c.toSpaceTime (y, ⟨s, hs.1⟩)) = _ from h]
    refine Eq.trans ?_ (X.shiftKernel_apply _ _ _ _).symm
    rw [add_zero]
  have hfun : (fun y : c.Carrier =>
      X.K X.p X.T (c.toSpaceTime (y, ⟨s, hs.1⟩)).point.val (X.T + s)) =
      fun y => v (c.toSpaceTime (y, ⟨s, hs.1⟩)) := funext key
  have hfun2 : (fun y : c.Carrier =>
      ENNReal.ofReal (X.K X.p X.T (c.toSpaceTime (y, ⟨s, hs.1⟩)).point.val (X.T + s))) =
      fun y => ENNReal.ofReal (v (c.toSpaceTime (y, ⟨s, hs.1⟩))) :=
    funext fun y => congrArg ENNReal.ofReal (key y)
  rw [hfun, hfun2]
  exact ⟨hvc, hvμ⟩

end LimitRow

/-- **The stage densities of a window past every slab start**: if every slab of the tail starts
below `a`, the conclusion of `LimitRowWindowStageDensityStatement E` holds without the
initial-time child (no chart time of the window reaches a slab start). -/
theorem limitRowWindowStageDensity_of_lt [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (M : ℕ)
    (a : ℝ) (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a) (j : ℕ) (t₀ : ℝ) :
    IsChartDensityBefore (limitRowWindow Z φ R M a (some j)).flow t₀
      ((limitRowWindow Z φ R M a (some j)).conjugate.restrict
        (limitRowWindow Z φ R M a (some j)).flow inter_subset_left)
      (fun x => (Z (φ (j + M))).K (Z (φ (j + M))).p (Z (φ (j + M))).T x.point.val
        ((Z (φ (j + M))).T + (x.time : ℝ))) := by
  intro c s hs hs₀
  have hsw : s ∈ Ioo a 0 := (c.times_subset hs.1).1.2
  exact (Z (φ (j + M))).windowStageDensity_of_lt a t₀ c hs hs₀ ((hlt j).trans hsw.1)

/-- **`LimitRowWindowStageDensityStatement E` over the initial-time child.** See the module
docstring. -/
theorem limitRowWindowStageDensity_of_initial
    (h0 : LimitRowWindowStageDensityInitialStatement.{u} E) :
    LimitRowWindowStageDensityStatement.{u} E := by
  intro _ Y Z φ R M a j t₀ c s hs hs₀
  have hsI : s ∈ Icc (Z (φ (j + M))).shiftStart 0 := (c.times_subset hs.1).1.1
  rcases hsI.1.lt_or_eq with hS | hS
  · exact (Z (φ (j + M))).windowStageDensity_of_lt a t₀ c hs hs₀ hS
  · subst hS
    exact h0 Y (Z (φ (j + M))) a t₀ c hs hs₀

end RicciFlow.Bamler.Structure
