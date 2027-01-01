/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560LimitGaussianProof
import RicciFlow.Bamler.Structure.NashSupportRowIdentity
import RicciFlow.Bamler.Structure.LimitRowRegularStarParabolic
import RicciFlow.Bamler.Structure.Thm1528FullSublevelCoverPole
import RicciFlow.Bamler.Kernel.NashGaussian
import RicciFlow.Bamler.Variance.GaussianTail
import RicciFlow.Bamler.Entropy.NashScaling
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound

/-! # The row Gaussian bound on the slab pair of a limit row

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_limit_HK_bound`(a)
(l.4650–4660), row side: Bamler I, arXiv:2008.07093v3, `Thm_HK_pointwise_Gaussian`
(`eq_Gaussian_HK_bound_1`) with `ε = 1`.

* `LimitRow.kernel_le_gaussian_at_center`: the smooth width-`9` bound at an `H_n`-centre, with
  the uniform coefficient `gaussianKernelBound n (-n/2) 1` (the maximum principle gives
  `R ≥ -n/(2τ)` at the earlier time, since the row starts at `shiftStart ≤ 2 𝔱(b)`).
* `LimitRow.slab_wassersteinOnePrimal_le`: `d_{W₁}(ν_{a;𝔱b}, δ_b) ≤ d(c, b) + √(H_n τ)` on the
  slab pair, for an `H_n`-centre `c`.
* `LimitRow.slab_limitPointedNash_eq`: the intrinsic `𝒩_a(τ)` of the slab pair is the smooth
  pointed Nash entropy of the row.
* `limitRowSlabGaussian_of_kernelIdentity`: `LimitRowSlabGaussianStatement` over the child
  `LimitRowSlabKernelIdentityStatement` (the heat kernel on the regular part of the slab pair is
  the row kernel).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Bamler.HeatKernelBootstrap
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.SmoothFlow
open RicciFlow.Geometry.ModelChange RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.Integral.Measure
open scoped ENNReal Topology NNReal Manifold ContDiff
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace LimitRow

variable {Y : ℝ}

private local instance (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-- Integral of a constant plus a function against a probability measure. -/
theorem lintegral_const_add_of_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (C : ℝ≥0∞) (g : α → ℝ≥0∞) :
    ∫⁻ v, (C + g v) ∂μ = C + ∫⁻ v, g v ∂μ := by
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]

/-- The row start lies strictly below `T + s` for `s ≥ shiftStart / 2`. -/
theorem start_lt_of_half_le (X : LimitRow.{u} E Y) {s : ℝ} (hs : X.shiftStart / 2 ≤ s) :
    splittingStart X.T X.tolerance 1 < X.T + s := by
  have h1 := X.shiftStart_eq
  have h2 := X.shiftStart_lt
  linarith

/-- Super-Ricci flow inequality on the open row slab. -/
theorem slab_superRicci (X : LimitRow.{u} E Y) :
    ∀ r ∈ Ioo (splittingStart X.T X.tolerance 1) X.T, ∀ (x : X.M)
      (v : TangentSpace 𝓘(ℝ, E) x),
      -2 * ricciTensor (X.S.base.metric r) x v v ≤
        deriv (fun q => (X.S.base.metric q).inner x v v) r := by
  intro r hr x v
  have hh := (metricDerivAt X.S X.isSolutionOn ⟨r, X.regularSlab hr⟩ x v v).deriv
  simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
    metricRicciAt_apply_eq_ricciTensor] using hh.symm.le

/-- **The smooth width-`9` Gaussian bound at an `H_n`-centre on a limit row.** For
`shiftStart / 2 ≤ s < t ≤ 0` (translated times), `τ = t - s`, the coefficient is the uniform
`gaussianKernelBound n (-n/2) 1`: the maximum principle from the row start gives
`R ≥ -n / (2 τ)` at time `T + s`. -/
theorem kernel_le_gaussian_at_center [NeZero (Module.finrank ℝ E)] (X : LimitRow.{u} E Y)
    {s t : ℝ} (hs : X.shiftStart / 2 ≤ s) (hst : s < t) (ht : t ≤ 0) (x c y : X.M)
    (hc : IsHnCenter X.S.base.metric X.K x (X.T + t) (X.T + s) c) :
    X.K x (X.T + t) y (X.T + s) ≤
      gaussianKernelBound (Module.finrank ℝ E) (-(Module.finrank ℝ E : ℝ) / 2) 1 *
        (t - s) ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
        Real.exp (-pointedNashEntropy X.S.base.metric X.K (X.T + s) (X.T + t) x) *
        Real.exp (-((riemannianEDistOf (X.S.base.metric (X.T + s)) c y).toReal ^ 2 /
          (9 * (t - s)))) := by
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hstart := X.start_lt_of_half_le hs
  have hss := X.shiftStart_eq
  have hs0 := X.shiftStart_lt
  have hτ : 0 < t - s := sub_pos.2 hst
  have hst' : X.T + s < X.T + t := by linarith
  have htb : X.T + t ≤ X.T := by linarith
  have hR : ∀ y : X.M, -(Module.finrank ℝ E : ℝ) / (2 * (t - s)) ≤
      metricScalarAt (X.S.family.metric (X.T + s)) y := by
    intro y
    have : Nonempty X.M := ⟨y⟩
    have h := scalar_lower_bound_from_earlier_slice X.S X.isSolutionOn hstart
      ((Icc_subset_Icc_right (by linarith)).trans X.window)
      ((Ioo_subset_Ioo_right (by linarith)).trans X.regularSlab) y
    refine le_trans ?_ h.le
    have hgap : t - s ≤ X.T + s - splittingStart X.T X.tolerance 1 := by linarith
    have hn' : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hn
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hn'.le (by linarith) (by linarith)
  have h := (kernel_gaussian_bounds X.S X.isSolutionOn X.heatKernel X.locallySmooth
    X.regularSlab X.window hstart.le hst' htb hn _ hR one_pos x).1 c hc y
  have hts : X.T + t - (X.T + s) = t - s := by ring
  have hRτ : -(Module.finrank ℝ E : ℝ) / (2 * (t - s)) * (t - s) =
      -(Module.finrank ℝ E : ℝ) / 2 := by
    field_simp
  rw [hts, hRτ, show (8 : ℝ) + 1 = 9 by norm_num, neg_div (9 * (t - s))] at h
  exact h

/-- **The slab transport distance to a point mass, through an `H_n`-centre.** -/
theorem slab_wassersteinOnePrimal_le [NeZero (Module.finrank ℝ E)] (X : LimitRow.{u} E Y)
    (a b : X.slabPair.flow.SpaceTime) (hba : b.time ≤ a.time)
    (hs : X.shiftStart / 2 ≤ (b.time : ℝ)) (c : X.M)
    (hc : IsHnCenter X.S.base.metric X.K a.point.val (X.T + a.time) (X.T + b.time) c) :
    wassersteinOnePrimal (X.slabPair.flow.kernelProbability _ _ hba a.point)
        (Measure.dirac b.point).toProbabilityMeasure ≤
      ENNReal.ofReal ((riemannianEDistOf (X.S.base.metric (X.T + b.time)) c
        b.point.val).toReal +
        Real.sqrt (Hn (Module.finrank ℝ E) * ((a.time : ℝ) - b.time))) := by
  set s : Icc X.shiftStart 0 := b.time with hsdef
  set t : Icc X.shiftStart 0 := a.time with htdef
  have hstart := X.start_lt_of_half_le hs
  have hst' : X.T + (s : ℝ) ≤ X.T + t := by
    have : (s : ℝ) ≤ t := hba
    linarith
  have htb : X.T + (t : ℝ) ≤ X.T := by linarith [t.2.2]
  have hmean := IsHnCenter.mean_distance_le X.heatKernel hstart.le htb hc
  rw [show X.T + (t : ℝ) - (X.T + s) = t - s by ring] at hmean
  -- the slab kernel, pushed to the full slice, is the row conjugate kernel
  have hker : (X.slabPair.flow.kernel s t hba a.point).map Subtype.val =
      conjugateKernelMeasure X.S.base.metric X.K (X.T + t) a.point.val (X.T + s) := by
    refine (ofConjugateHeatFlowSupport_map_kernel X.slabConjugate s t hba a.point).trans ?_
    exact (metricFlowOfRicciFlowOn_kernel ordConnected_Icc X.shift_isRicciFlowOn
      X.shift_isEvolvingHeatKernelOn hba a.point.val).trans
        (X.shift_conjugateKernelMeasure_gen t _ s)
  have hprob : IsProbabilityMeasure
      (conjugateKernelMeasure X.S.base.metric X.K (X.T + t) a.point.val (X.T + s)) :=
    X.heatKernel.isProbabilityMeasure_conjugate hstart.le hst' htb a.point.val
  have hmetric : X.shiftMetric s = X.S.base.metric (X.T + s) := X.shiftMetric_apply s
  -- edist in the full slice, written in the row metric
  have hed : ∀ v w : X.M, edist (α := X.slabFlow.Slice s) v w =
      ENNReal.ofReal (riemannianEDistOf (X.S.base.metric (X.T + s)) v w).toReal := by
    intro v w
    have hne : edist (α := X.slabFlow.Slice s) v w ≠ ⊤ := edist_ne_top _ _
    have he : edist (α := X.slabFlow.Slice s) v w =
        riemannianEDistOf (X.S.base.metric (X.T + s)) v w := by
      change riemannianEDistOf (X.shiftMetric s) v w = _
      rw [hmetric]
    rw [he] at hne ⊢
    rw [ENNReal.ofReal_toReal hne]
  -- integrability of the distance to the centre
  have hint : Integrable (fun y => (riemannianEDistOf (X.S.base.metric (X.T + s)) c y).toReal)
      (conjugateKernelMeasure X.S.base.metric X.K (X.T + t) a.point.val (X.T + s)) := by
    let : PseudoMetricSpace X.M := (X.S.base.metric (X.T + s)).toPseudoMetricSpace
    have hcont : Continuous (fun y => dist c y) := continuous_const.dist continuous_id
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [wassersteinOnePrimal_comm, wassersteinOnePrimal_dirac]
  have hiso := X.slabConjugate.restrictSupport_isometry s
  have hme := X.slabConjugate.restrictSupport_measurableEmbedding s
  have hfm : Measurable fun v : X.slabFlow.Slice s =>
      edist (α := X.slabFlow.Slice s) b.point.val v :=
    (continuous_const.edist continuous_id).measurable
  calc ∫⁻ y, edist b.point y ∂(X.slabPair.flow.kernelProbability s t hba a.point :
        Measure (X.slabPair.flow.Slice s))
      = ∫⁻ y, edist (α := X.slabFlow.Slice s) b.point.val y.val
          ∂(X.slabPair.flow.kernel s t hba a.point) := by
        refine lintegral_congr fun y => ?_
        exact (hiso.edist_eq b.point y).symm
    _ = ∫⁻ v, edist (α := X.slabFlow.Slice s) b.point.val v
          ∂((X.slabPair.flow.kernel s t hba a.point).map Subtype.val) :=
        (lintegral_map hfm hme.measurable).symm
    _ = ∫⁻ v : X.M, edist (α := X.slabFlow.Slice s) b.point.val v
          ∂(conjugateKernelMeasure X.S.base.metric X.K (X.T + t) a.point.val (X.T + s)) := by
        rw [hker]
        rfl
    _ ≤ ∫⁻ v : X.M, (edist (α := X.slabFlow.Slice s) b.point.val c +
          edist (α := X.slabFlow.Slice s) c v)
          ∂(conjugateKernelMeasure X.S.base.metric X.K (X.T + t) a.point.val (X.T + s)) :=
        lintegral_mono fun v => edist_triangle _ _ _
    _ = edist (α := X.slabFlow.Slice s) b.point.val c +
          ∫⁻ v : X.M, ENNReal.ofReal (riemannianEDistOf (X.S.base.metric (X.T + s)) c v).toReal
          ∂(conjugateKernelMeasure X.S.base.metric X.K (X.T + t) a.point.val (X.T + s)) := by
        exact (lintegral_const_add_of_prob _ _ _).trans
          (congrArg _ (lintegral_congr fun v => hed c v))
    _ = ENNReal.ofReal (riemannianEDistOf (X.S.base.metric (X.T + s)) c b.point.val).toReal +
          ENNReal.ofReal (∫ v, (riemannianEDistOf (X.S.base.metric (X.T + s)) c v).toReal
          ∂(conjugateKernelMeasure X.S.base.metric X.K (X.T + t) a.point.val (X.T + s))) := by
        refine congrArg₂ (· + ·)
          ((edist_comm (α := X.slabFlow.Slice s) _ _).trans (hed c b.point.val)) ?_
        exact (ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)).symm
    _ ≤ ENNReal.ofReal (riemannianEDistOf (X.S.base.metric (X.T + s)) c b.point.val).toReal +
          ENNReal.ofReal (Real.sqrt (Hn (Module.finrank ℝ E) * ((t : ℝ) - s))) := by
        gcongr
    _ = _ := (ENNReal.ofReal_add ENNReal.toReal_nonneg (Real.sqrt_nonneg _)).symm

/-- **The intrinsic Nash entropy of the slab pair is the smooth one of the row.** -/
theorem slab_limitPointedNash_eq [NeZero (Module.finrank ℝ E)] (X : LimitRow.{u} E Y)
    (a : X.slabPair.flow.SpaceTime) {s : ℝ} (hs : X.shiftStart < s) (hsa : s < a.time) :
    limitPointedNash X.slabPair.flow (Module.finrank ℝ E) a ((a.time : ℝ) - s) =
      pointedNashEntropy X.S.base.metric X.K (X.T + s) (X.T + a.time) a.point.val := by
  have ha0 : (a.time : ℝ) ≤ 0 := a.time.2.2
  have hsI : (a.time : ℝ) - ((a.time : ℝ) - s) ∈ Icc X.shiftStart 0 := by
    rw [sub_sub_cancel]
    exact ⟨hs.le, by linarith⟩
  have hbelow : ∃ s₀ ∈ Icc X.shiftStart 0, s₀ < (a.time : ℝ) - ((a.time : ℝ) - s) :=
    ⟨X.shiftStart, left_mem_Icc.2 X.shiftStart_lt.le, by rw [sub_sub_cancel]; exact hs⟩
  have h := limitPointedNash_restrictSupport_eq_pointedNashEntropy_modelChange
    ordConnected_Icc X.shift_isRicciFlowOn X.shift_isEvolvingHeatKernelOn X.isGreatest_slab
    X.p (subset_refl _) ordConnected_Icc a (sub_pos.2 hsa) hsI hbelow
  rw [sub_sub_cancel] at h
  have h2 := pointedNashEntropy_parabolic_rescale X.heatKernel
    (by have := X.shiftStart_eq; linarith : splittingStart X.T X.tolerance 1 ≤ X.T + s)
    (by linarith : X.T + s < X.T + a.time) (by linarith : X.T + (a.time : ℝ) ≤ X.T)
    1 one_pos X.T a.point.val
  rw [show (1 : ℝ) * (X.T + s - X.T) = s by ring,
    show (1 : ℝ) * (X.T + (a.time : ℝ) - X.T) = a.time by ring] at h2
  exact h.trans h2

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf in
/-- **The heat kernel on the regular part of the slab pair is the row kernel.** On
`(shiftStart, 0)` the identity chart of the row (read in `ℝ^{dim E}`) is carried to the slab pair
through the full-support identification and lifted from the open time restriction; there
`ν_{a;𝔱b}` has the row kernel as positive continuous density, so by uniqueness of densities it
is `K(a; ·)`. -/
theorem slab_regularPartHeatKernel_eq [NeZero (Module.finrank ℝ E)] (X : LimitRow.{u} E Y)
    (a b : X.slabPair.flow.SpaceTime) (hs : X.shiftStart < (b.time : ℝ))
    (hlt : (b.time : ℝ) < a.time) :
    X.slabPair.flow.regularPartHeatKernel a b =
      X.K a.point.val (X.T + a.time) b.point.val (X.T + b.time) := by
  set s : ℝ := (b.time : ℝ) with hsdef
  have ha0 : (a.time : ℝ) ≤ 0 := a.time.2.2
  have hsJ : s ∈ Ioo X.shiftStart 0 := ⟨hs, hlt.trans_le ha0⟩
  have hJD : Ioo X.shiftStart 0 ⊆ Icc X.shiftStart 0 := Ioo_subset_Icc_self
  have hJl : ∀ r ∈ Ioo X.shiftStart 0, ∃ q ∈ Ioo X.shiftStart 0, q < r := fun r hr =>
    ⟨(X.shiftStart + r) / 2, ⟨by linarith [hr.1], by linarith [hr.1, hr.2]⟩, by linarith [hr.1]⟩
  have hopen : IsOpen (Subtype.val ⁻¹' Ioo X.shiftStart 0 : Set (Icc X.shiftStart 0)) :=
    isOpen_Ioo.preimage continuous_subtype_val
  have hleft : ∀ r : Ioo X.shiftStart 0, IsLeftAccumulationTime (Ioo X.shiftStart 0) r := by
    intro r
    obtain ⟨q, hq, hqr⟩ := hJl r r.2
    exact _root_.Bamler.MetricFlow.isLeftAccumulationTime_of_ordConnected ordConnected_Ioo r
      ⟨⟨q, hq⟩, hqr⟩
  have hflowE := X.shift_isRicciFlowOn.mono hJD
  have hKE := X.shift_isEvolvingHeatKernelOn.mono hJD
  have hflowR : RicciFlow.Geometry.Flow.IsRicciFlowOn
      (fun t => modelChangedMetric (X.shiftMetric t)) (Ioo X.shiftStart 0) :=
    (isRicciFlowOn_modelChanged X.shiftStart_lt X.shift_isRicciFlowOn).mono hJD
  have hKR : IsEvolvingHeatKernelOn (fun t => modelChangedMetric (X.shiftMetric t))
      (Ioo X.shiftStart 0) (X.shiftKernel : KernelFunction (ModelChanged E X.M)) :=
    (isEvolvingHeatKernelOn_modelChanged X.shift_isEvolvingHeatKernelOn
      X.shift_isRicciFlowOn.metric_local_extension).mono hJD
  let c : (X.slabFlow.restrict hJD).RegularChart :=
    (regularChartOfRicciFlowOn ordConnected_Ioo hJl hflowR hKR).mapFlowIsometry
      (modelChangeFlowIsometry ordConnected_Ioo hflowE hKE hflowR hKR)
  let iso := ofConjugateHeatFlowSupportFlowIsometry X.slabConjugate hJD
    X.thm1528Pole_slabConjugate_support_eq_univ
  let c' : (X.slabPair.flow.restrict hJD).RegularChart := c.mapFlowIsometry iso.symm
  let ψ : X.slabPair.flow.RegularChart := c'.liftTimeRestrictionOfLeftAccumulation hopen hleft
  have hsc : s ∈ c.times := hsJ
  have hcn : c.times ∈ 𝓝[Icc X.shiftStart 0] s :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hsJ.1 hsJ.2)
  have hsψ : s ∈ ψ.openTimes := ⟨hsc, hcn⟩
  have hacc : IsLeftAccumulationTime (Icc X.shiftStart 0) s :=
    _root_.Bamler.MetricFlow.isLeftAccumulationTime_of_ordConnected ordConnected_Icc b.time
      ⟨⟨X.shiftStart, left_mem_Icc.2 X.shiftStart_lt.le⟩, hs⟩
  have hKxy := X.shift_isEvolvingHeatKernelOn _ _ hlt (ordConnected_Icc.out b.time.2 a.time.2)
  have hcont : Continuous fun p : X.M => X.shiftKernel a.point.val a.time p s :=
    (continuous_of_kernelSmoothOn hKxy.smooth le_rfl hlt le_rfl).comp
      (continuous_const.prodMk continuous_id)
  have hpos : ∀ p : X.M, 0 < X.shiftKernel a.point.val a.time p s := fun p =>
    hKxy.positive _ _ le_rfl hlt le_rfl a.point.val p
  have hvol := sliceVolume_modelChanged X.shiftMetric s
  have hdens : Measure.comap (c.slice ⟨s, hsc⟩)
      (X.slabFlow.kernel ⟨s, hJD hsJ⟩ a.time hlt.le a.point.val) =
      (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric s)).withDensity
        fun p => ENNReal.ofReal (X.shiftKernel a.point.val a.time p s) := by
    refine (Measure.comap_id _).trans ?_
    refine (metricFlowOfRicciFlowOn_kernel ordConnected_Icc X.shift_isRicciFlowOn
      X.shift_isEvolvingHeatKernelOn
      (show (⟨s, hJD hsJ⟩ : Icc X.shiftStart 0) ≤ a.time from hlt.le) a.point.val).trans ?_
    refine (ite_eq_right_iff.2 fun h => absurd h hlt.ne).trans ?_
    exact congrArg (fun m => m.withDensity
      fun p => ENNReal.ofReal (X.shiftKernel a.point.val a.time p s)) hvol.symm
  have hwμ : Measure.comap (ψ.slice ⟨s, hsψ.1⟩)
      (X.slabPair.flow.kernel ⟨s, ψ.times_subset hsψ.1⟩ a.time hlt.le a.point) =
      (riemannianVolumeMeasure (𝓡 ψ.dim) ψ.Carrier (ψ.metric s)).withDensity
        fun p => ENNReal.ofReal (X.shiftKernel a.point.val a.time p s) := by
    let e := (iso.symm.slice ⟨s, hsc⟩).toHomeomorph.toMeasurableEquiv
    have hmapk := X.slabConjugate.restrictSupport_map_kernel ⟨s, hJD hsJ⟩ a.time hlt.le
      a.point
    have hcomp := Measure.comap_comap
      (fun A hA => (c.measurableEmbedding_slice_of_sigmaCompact hsc).measurableSet_image.mpr hA)
      e.injective (fun A hA => e.measurableSet_image.mpr hA)
      (X.slabPair.flow.kernel ⟨s, hJD hsJ⟩ a.time hlt.le a.point)
    refine hcomp.symm.trans ?_
    refine (congrArg (Measure.comap (c.slice ⟨s, hsc⟩))
      (MeasurableEquiv.map_symm e).symm).trans ?_
    exact (congrArg (Measure.comap (c.slice ⟨s, hsc⟩)) hmapk).trans hdens
  have key := eq_regularPartHeatKernel_of_comap_eq_withDensity_of_leftAccumulation
    ordConnected_Icc ψ a hsψ hlt hacc hcont (fun p => (hpos p).le) hwμ b.point.val
  calc X.slabPair.flow.regularPartHeatKernel a b
      = X.shiftKernel a.point.val a.time b.point.val s := key.symm
    _ = _ := X.shiftKernel_apply _ _ _ _

end LimitRow

variable (E) in
/-- **Child: the heat kernel on the regular part of a limit row's slab pair is the row kernel.**
For points `a, b` of the slab pair with `shiftStart < 𝔱(b) < 𝔱(a)`,
`K(a; b) = K_row(a, T + 𝔱a; b, T + 𝔱b)`.

*Why true.* On `(shiftStart, 0)` the pole kernel has full support, so the support pair is the
slab flow there (`ofConjugateHeatFlowSupportFlowIsometry`); the identity chart of the row over
`(shiftStart, 0)` lifts to a regular chart of the slab pair through `b`, in which
`ν_{a;𝔱b} = K_row(a, ·) dg` with a positive continuous density; by uniqueness of densities
(`eq_regularPartHeatKernel_of_comap_eq_withDensity_of_leftAccumulation`) it is the heat kernel
on the regular part. -/
def LimitRowSlabKernelIdentityStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (X : LimitRow.{u} E Y)
    (a b : X.slabPair.flow.SpaceTime),
    X.shiftStart < (b.time : ℝ) → (b.time : ℝ) < (a.time : ℝ) →
    X.slabPair.flow.regularPartHeatKernel a b =
      X.K a.point.val (X.T + a.time) b.point.val (X.T + b.time)

/-- **`LimitRowSlabGaussianStatement` over the kernel identity child**, with
`C = gaussianKernelBound n (-n/2) 1 · e^{H_n}`. -/
theorem limitRowSlabGaussian_of_kernelIdentity
    (hker : LimitRowSlabKernelIdentityStatement.{u} E) :
    LimitRowSlabGaussianStatement.{u} E := by
  intro _
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  refine ⟨gaussianKernelBound (Module.finrank ℝ E) (-(Module.finrank ℝ E : ℝ) / 2) 1 *
    Real.exp (Hn (Module.finrank ℝ E)),
    mul_nonneg (gaussianKernelBound_pos hn _ _).le (Real.exp_pos _).le, ?_⟩
  intro Y X a b hba hs hlt d hd hdW
  have hs0 := X.shiftStart_lt
  have hsS : X.shiftStart < (b.time : ℝ) := by linarith
  have ha0 : (a.time : ℝ) ≤ 0 := a.time.2.2
  have hτ : 0 < (a.time : ℝ) - b.time := sub_pos.2 hlt
  have hstart := X.start_lt_of_half_le hs
  obtain ⟨c, hc⟩ := X.heatKernel.exists_isHnCenter X.locallySmooth X.slab_superRicci
    hstart.le (by linarith : X.T + (b.time : ℝ) ≤ X.T + a.time)
    (by linarith : X.T + (a.time : ℝ) ≤ X.T) a.point.val
  have hG := X.kernel_le_gaussian_at_center hs hlt ha0 a.point.val c b.point.val hc
  have hW := X.slab_wassersteinOnePrimal_le a b hba hs c hc
  have hHτ : 0 ≤ Hn (Module.finrank ℝ E) * ((a.time : ℝ) - b.time) :=
    mul_nonneg (Hn_pos _).le hτ.le
  have hdD : d ≤ (riemannianEDistOf (X.S.base.metric (X.T + b.time)) c b.point.val).toReal +
      Real.sqrt (Hn (Module.finrank ℝ E) * ((a.time : ℝ) - b.time)) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hdW.trans hW)
  have habs := exp_neg_sq_div_nine_le hτ hd hdD (Real.sq_sqrt hHτ).le
  rw [hker Y X a b hsS hlt, LimitRow.slab_limitPointedNash_eq X a hsS hlt]
  have hP : ((a.time : ℝ) - b.time) ^ (-(Module.finrank ℝ E : ℝ) / 2) =
      ((a.time : ℝ) - b.time) ^ (-((Module.finrank ℝ E : ℝ) / 2)) := by
    rw [neg_div]
  have h0 : 0 ≤ gaussianKernelBound (Module.finrank ℝ E) (-(Module.finrank ℝ E : ℝ) / 2) 1 *
      ((a.time : ℝ) - b.time) ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
      Real.exp (-pointedNashEntropy X.S.base.metric X.K (X.T + b.time) (X.T + a.time)
        a.point.val) :=
    mul_nonneg (mul_nonneg (gaussianKernelBound_pos hn _ _).le
      (Real.rpow_nonneg hτ.le _)) (Real.exp_pos _).le
  calc X.K a.point.val (X.T + a.time) b.point.val (X.T + b.time)
      ≤ _ := hG
    _ ≤ gaussianKernelBound (Module.finrank ℝ E) (-(Module.finrank ℝ E : ℝ) / 2) 1 *
          ((a.time : ℝ) - b.time) ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
          Real.exp (-pointedNashEntropy X.S.base.metric X.K (X.T + b.time) (X.T + a.time)
            a.point.val) *
          (Real.exp (Hn (Module.finrank ℝ E)) *
            Real.exp (-(d ^ 2 / (10 * ((a.time : ℝ) - b.time))))) :=
        mul_le_mul_of_nonneg_left habs h0
    _ = _ := by rw [hP]; ring

/-- **`LimitRowSlabGaussianStatement`, proved.** -/
theorem limitRowSlabGaussian : LimitRowSlabGaussianStatement.{u} E :=
  limitRowSlabGaussian_of_kernelIdentity fun _ X a b hs hlt =>
    LimitRow.slab_regularPartHeatKernel_eq X a b hs hlt

end RicciFlow.Bamler.Structure
