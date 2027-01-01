/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCurvPastWideSlabSplit
import RicciFlow.Geometry.Flow.RicciFlow.ForwardMovingBall
import RicciFlow.Geometry.Flow.RicciFlow.InitialBallCurvature

/-! # (S3) `WeakBckwdsDevWideSlabCaptureStatement` over three children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`, lines
7284–7288; Perelman's pseudolocality (arXiv:math/0211159, §10) and distance distortion
(Lemma 8.3); Bamler HK (arXiv:2008.07093v3), `P*` versus `P`.

(S3) is closed here (`weakBckwdsDevWideSlabCapture_of_children`) over

* **(Cap-P)** `WeakBckwdsDevWideSlabCapturePseudoStatement`: pseudolocality from the slice
  `T - 130` on the *moving* balls `B_s(c, e r)`, `s ∈ [T - 124, T]`, with `|Rm| ≤ 1` there;
  proved here (`weakBckwdsDevWideSlabCapturePseudo`, from `closed_pseudolocality`, `a = 1/2`,
  duration `ε = √130 / r`);
* **(Cap-L)** `WeakBckwdsDevWideSlabCentreLocateStatement`: the conventional location of
  `(x, T)` relative to `c` from the `W₁` bound at `T - 124` and the curvature bound
  (Perelman 8.3(a) integrated against the conjugate heat kernel, or HK `Cor_P_sub_Pvar`);
* **(Cap-D)** `WeakBckwdsDevWideSlabBackwardDistortionStatement`: backward ball inclusion
  under `|Rm| ≤ 1` on moving balls about `c`; proved here
  (`weakBckwdsDevWideSlabBackwardDistortion`, from `curvature_bound_on_initial_ball_of_moving_
  bound` and `moving_ball_subset_initial_ball_of_curvature_bound`).

So (S3) rests on (Cap-L) only: `weakBckwdsDevWideSlabCapture_of_locate`. Closer arithmetic:
`d_T(c, z) ≤ d_T(c, x) + d_T(x, z) ≤ ρ = D₁⁺ + (2ϱ)⁺`, then with `q = e^{-121 K}` and
`q² e r / 2 > ρ`, `d_{T - 121}(c, z) < q e r / 2 ≤ r / 2`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Geometry.ModelChange
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The children -/

variable (E) in
/-- **Child (Cap-P): pseudolocality on the moving balls about the centre.** There are universal
`δ₀, e > 0` such that for every closed row regular on `[T - 130, T]`, every `c` and every `r` with
`(e r)² ≥ 130`: if the time-`(T - 130)` ball of radius `r` about `c` is `δ₀`-almost Euclidean
with scalar curvature `≥ -1/r²`, then `|Rm| ≤ 1` on `B_s(c, e r)` for every `s ∈ [T - 124, T]`.

*Why true.* `closed_pseudolocality` (Perelman 10.1) with `a = 1/2` and duration `ε = √130 / r ≤ e`
gives `|Rm| ≤ a / t + 1/(e r)²` on `B_{T - 130 + t}(c, e r)` for `t ∈ (0, 130]`; for `t ≥ 6` this is
`≤ 1/12 + 1/130 ≤ 1`. -/
def WeakBckwdsDevWideSlabCapturePseudoStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧
  ∀ (X : ClosedUnitRicciSource.{u} E) (c : X.data.M) (r : ℝ), 0 < r → 130 ≤ (e * r) ^ 2 →
    Icc (X.time - 130) X.time ⊆ X.domain.regular →
    RicciFlow.Pseudolocality.InitialGeometry
      (modelChangedMetric (X.data.S.base.metric (X.time - 130)))
      (c : ModelChanged E X.data.M) r δ₀ →
    ∀ s ∈ Icc (X.time - 124) X.time, ∀ w : X.data.M,
      riemannianEDistOf (X.data.S.base.metric s) c w < ENNReal.ofReal (e * r) →
      RicciFlow.Pseudolocality.curvatureNorm (X.data.S.base.metric s) w ≤ 1

variable (E) in
/-- **Child (Cap-L): conventional location of the base point** (Bamler III line 7286; Bamler HK
`Cor_P_sub_Pvar`, `P*` versus `P`). For every `C₀` there are `D₁, R₀` such that for every
closed row regular on its kernel slab reaching back to `T - 124`, and points `x, c`: if `|Rm| ≤ 1`
on the moving balls `B_s(c, R)`, `s ∈ [T - 124, T]`, `R ≥ R₀`, and
`∫ d_{T - 124}(c, ·) dν_{x, T; T - 124} ≤ C₀`, then `d_T(c, x) ≤ D₁`.

*Why true.* Perelman's Lemma 8.3(a): `|Rm| ≤ 1` on `B_s(c, 1)` gives `□ d_s(c, ·) ≥ -C(n)` in the
barrier sense outside `B_s(c, 1)`; with `f = φ(d_s(c, ·))`, `φ(d) = d` for `d ≥ 1` and smoothed
inside, `□ f ≥ -C(n)` everywhere. Integrating against the conjugate heat kernel
(`d/ds ∫ f dν_s = ∫ □ f dν_s`) from `T - 124` to `T` gives
`d_T(c, x) ≤ C₀ + 1 + 124 C(n) =: D₁` (`R₀ = 1`). Flat `ℝⁿ`: `|c - x| ≤ ∫ |c - ·| dν_x ≤ C₀`.

*Lean route (existing lemmas, HK `Cor_P_sub_Pvar`(b)).* (1) `curvature_bound_on_initial_ball_
of_moving_bound` caps `|Rm|` on the fixed ball `B_{T-124}(c, L)` over `[T - 124, T]`;
(2) `moving_ball_subset_initial_ball_of_curvature_bound` gives `B_T(c, L') ⊆ B_{T-124}(c, L)`,
so `|Ric| ≤ n²` on the conventional cylinder about `(c, T)` (as in
`weakBckwdsDevWideSlabBackwardDistortion`); (3) `kernel_worldline_moment_le_on_subinterval`
bounds `W₁(ν_{c, T; T-124}, δ_c)`; with the hypothesis `W₁(δ_c, ν_{x, T; T-124}) ≤ C₀` this puts
`(x, T)` in the transport neighbourhood of `(c, T)` (`r = 1`, `T^- = 124`, `T^+ = 0`,
`A = C₀ + C(n) + 1`); (4) `transport_subset_ordinary_on_of_continuous_threshold` then gives
`d_T(c, x) < A'`. `R₀` must make `L' ≥ A'` and the kernel-location radius fit. -/
def WeakBckwdsDevWideSlabCentreLocateStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ C₀ : ℝ, ∃ D₁ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
  ∀ (X : ClosedUnitRicciSource.{u} E) (x c : X.data.M),
    X.kernelStart ≤ X.time - 124 → Icc X.kernelStart X.time ⊆ X.domain.regular →
    (∀ s ∈ Icc (X.time - 124) X.time, ∀ w : X.data.M,
      riemannianEDistOf (X.data.S.base.metric s) c w < ENNReal.ofReal R →
      RicciFlow.Pseudolocality.curvatureNorm (X.data.S.base.metric s) w ≤ 1) →
    ∫ w, weakBckwdsDevDist X (X.time - 124) c w
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x (X.time - 124)) ≤ C₀ →
    riemannianEDistOf (X.data.S.base.metric X.time) c x ≤ ENNReal.ofReal D₁

variable (E) in
/-- **Child (Cap-D): backward ball inclusion on moving balls** (Hamilton's length distortion,
Perelman Lemma 8.3 type). There is `K = K(n) ≥ 0` such that for every closed row regular on
`[a, b]`, `c, z` and `R > 0`: if `|Rm| ≤ 1` on `B_s(c, R)` for all `s ∈ [a, b]` and
`d_b(c, z) < q² R / 2` with `q = e^{-K (b - a)}`, then `d_a(c, z) < q R / 2`.

*Proof.* `curvature_bound_on_initial_ball_of_moving_bound` (`Q = 1`) caps `|Rm|` on the fixed
ball `B_a(c, q R / 2)` for all `s ∈ [a, b]`, and
`moving_ball_subset_initial_ball_of_curvature_bound` puts `B_b(c, q · q R / 2)` inside it;
`K = n²`. -/
def WeakBckwdsDevWideSlabBackwardDistortionStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (X : ClosedUnitRicciSource.{u} E) (a b R : ℝ) (c z : X.data.M),
    a ≤ b → 0 < R → Icc a b ⊆ X.domain.regular →
    (∀ s ∈ Icc a b, ∀ w : X.data.M,
      riemannianEDistOf (X.data.S.base.metric s) c w < ENNReal.ofReal R →
      RicciFlow.Pseudolocality.curvatureNorm (X.data.S.base.metric s) w ≤ 1) →
    riemannianEDistOf (X.data.S.base.metric b) c z <
      ENNReal.ofReal (Real.exp (-(K * (b - a))) * (Real.exp (-(K * (b - a))) * (R / 2))) →
    riemannianEDistOf (X.data.S.base.metric a) c z <
      ENNReal.ofReal (Real.exp (-(K * (b - a))) * (R / 2))

/-- **(Cap-D) is proved** from the moving/fixed ball comparisons with `Q = 1`, `K = n²`. -/
theorem weakBckwdsDevWideSlabBackwardDistortion :
    WeakBckwdsDevWideSlabBackwardDistortionStatement.{u} E := by
  intro n hdim h2n
  refine ⟨(Module.finrank ℝ E : ℝ) ^ 2 * 1, by positivity,
    fun X a b R c z hab hR hreg hmov hz => ?_⟩
  have hslab : Icc a b ⊆ X.domain.carrier := hreg.trans X.domain.regular_subset
  have hreg' : Ioo a b ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hreg
  have hcn : ∀ t (y : X.data.M), RicciFlow.Pseudolocality.curvatureNorm
      (X.data.S.base.metric t) y =
        Real.sqrt (normSq0S (X.data.S.base.metric t) y 4 (X.data.S.base.rm04 t y)) := by
    intro t y
    simp only [RicciFlow.Pseudolocality.curvatureNorm, SolutionFamily.rm04, metricRm04_apply]
  have hcapInit := curvature_bound_on_initial_ball_of_moving_bound X.data.S X.data.isSolution
    (Q := 1) zero_le_one hR c hslab hreg' (fun t ht y hy => by
      rw [← hcn]; exact hmov t ht y hy)
  have hsub := moving_ball_subset_initial_ball_of_curvature_bound X.data.S X.data.isSolution
    (Q := 1) zero_le_one c hslab hreg' (fun r hr x hx => by
      rw [hcn]; exact hcapInit r hr x hx) (right_mem_Icc.mpr hab)
  exact hsub hz

/-! ## (S3) over the children -/

/-- **(S3) over (Cap-P), (Cap-L), (Cap-D).** `δ₀` is the pseudolocality constant; with
`ρ = max D₁ 0 + max (2ϱ) 0` and `q = e^{-121 K}`, the radius
`r₁ = max (R₀ / e) (max (12 / e) ((2ρ + 1) / q² / e))` gives `e r ≥ R₀`, `(e r)² ≥ 130` and
`q² e r / 2 > ρ`; the conclusion `d_{T - 121}(c, z) < q e r / 2 ≤ r / 2` uses `e ≤ 1`. -/
theorem weakBckwdsDevWideSlabCapture_of_children
    (hP : WeakBckwdsDevWideSlabCapturePseudoStatement.{u} E)
    (hL : WeakBckwdsDevWideSlabCentreLocateStatement.{u} E)
    (hD : WeakBckwdsDevWideSlabBackwardDistortionStatement.{u} E) :
    WeakBckwdsDevWideSlabCaptureStatement.{u} E := by
  intro n hdim h2n
  obtain ⟨δ₀, hδ₀, e, he, he1, hPs⟩ := hP n hdim h2n
  obtain ⟨K, hK, hDs⟩ := hD n hdim h2n
  refine ⟨δ₀, hδ₀, fun C₀ ϱ => ?_⟩
  obtain ⟨D₁, R₀, hLs⟩ := hL n hdim h2n C₀
  set ρ : ℝ := max D₁ 0 + max (2 * ϱ) 0 with hρ_def
  have hρ : 0 ≤ ρ := add_nonneg (le_max_right _ _) (le_max_right _ _)
  set q : ℝ := Real.exp (-(K * 121)) with hq_def
  have hq : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  refine ⟨max (R₀ / e) (max (12 / e) ((2 * ρ + 1) / (q * q) / e)),
    fun r hr X x c hks hreg hH z hz => ?_⟩
  have hr1 : R₀ / e ≤ r := (le_max_left _ _).trans hr
  have hr2 : 12 / e ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
  have hr3 : (2 * ρ + 1) / (q * q) / e ≤ r :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hr
  have heR₀ : R₀ ≤ e * r := by
    have := (div_le_iff₀ he).mp hr1
    linarith
  have he12 : 12 ≤ e * r := by
    have := (div_le_iff₀ he).mp hr2
    linarith
  have heq : 2 * ρ + 1 ≤ q * q * (e * r) := by
    have h1 := (div_le_iff₀ he).mp hr3
    have h2 := (div_le_iff₀ (mul_pos hq hq)).mp (h1.trans_eq (mul_comm r e))
    linarith
  have hr0 : 0 < r := by
    by_contra h
    have : e * r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he.le (not_lt.mp h)
    linarith
  have h130 : 130 ≤ (e * r) ^ 2 := by nlinarith
  have hcurv := hPs X c r hr0 h130 ((Icc_subset_Icc_left hks).trans hreg)
    (hH 130 ⟨by norm_num, le_rfl⟩).1
  have hx := hLs (e * r) heR₀ X x c (by linarith) hreg hcurv (hH 124 ⟨by norm_num, by norm_num⟩).2
  -- `d_T(c, z) ≤ ρ`
  have hxz : riemannianEDistOf (X.data.S.base.metric X.time) x z ≤
      ENNReal.ofReal (max (2 * ϱ) 0) := by
    have hne := DifferentialGeometry.Geometry.riemannianEDistOf_ne_top_of_preconnected
      (X.data.S.base.metric X.time) x z
    refine (ENNReal.le_ofReal_iff_toReal_le hne (le_max_right _ _)).mpr ?_
    exact (le_of_lt hz).trans (le_max_left _ _)
  have hcz : riemannianEDistOf (X.data.S.base.metric X.time) c z ≤ ENNReal.ofReal ρ := by
    calc _ ≤ riemannianEDistOf (X.data.S.base.metric X.time) c x +
          riemannianEDistOf (X.data.S.base.metric X.time) x z :=
          riemannianEDistOf_triangle _ _ _ _
      _ ≤ ENNReal.ofReal (max D₁ 0) + ENNReal.ofReal (max (2 * ϱ) 0) :=
          add_le_add (hx.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) hxz
      _ = ENNReal.ofReal ρ :=
          (ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)).symm
  -- backward inclusion on `[T - 121, T]`
  have h121 : X.time - (X.time - 121) = 121 := by ring
  have hzD := hDs X (X.time - 121) X.time (e * r) c z (by linarith) (by linarith)
    ((Icc_subset_Icc_left (by linarith)).trans hreg)
    (fun s hs w hw => hcurv s ⟨by linarith [hs.1], hs.2⟩ w hw)
    (by
      rw [h121, ← hq_def]
      refine hcz.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_)
      nlinarith)
  rw [h121, ← hq_def] at hzD
  refine hzD.trans_le (ENNReal.ofReal_le_ofReal ?_)
  have her : 0 ≤ e * r / 2 := by positivity
  calc q * (e * r / 2) ≤ 1 * (e * r / 2) := mul_le_mul_of_nonneg_right hq1 her
    _ = e * r / 2 := one_mul _
    _ ≤ r / 2 := by nlinarith

/-! ## (Cap-P) from `closed_pseudolocality` -/

/-- **(Cap-P) is proved**: `closed_pseudolocality` with `a = 1/2` and duration `ε = √130 / r`. -/
theorem weakBckwdsDevWideSlabCapturePseudo :
    WeakBckwdsDevWideSlabCapturePseudoStatement.{u} E := by
  intro n hdim h2n
  obtain ⟨δ, e, hδ, -, he, he1, hPl⟩ :=
    RicciFlow.Pseudolocality.closed_pseudolocality.{u} (Module.finrank ℝ E) (by omega) (1 / 2)
      (by norm_num)
  refine ⟨δ, hδ, e, he, he1, fun X c r hr h130 hwin hinit s hs w hw => ?_⟩
  set T0 : ℝ := X.time - 130 with hT0
  set ε : ℝ := Real.sqrt 130 / r with hε_def
  have her : 0 < e * r := mul_pos he hr
  have hεr : ε * r = Real.sqrt 130 := by rw [hε_def]; field_simp
  have hεr2 : (ε * r) ^ 2 = 130 := by rw [hεr]; exact Real.sq_sqrt (by norm_num)
  have hε : 0 < ε := by positivity
  have hεe : ε ≤ e := by
    have h1 : Real.sqrt 130 ≤ e * r := by
      rw [← Real.sqrt_sq her.le]; exact Real.sqrt_le_sqrt h130
    rw [hε_def, div_le_iff₀ hr]; linarith
  have hS' := isSolutionOn_timeShift X.data.isSolution T0
  have hJo : IsOpen ((fun σ : ℝ => σ + T0) ⁻¹' X.domain.regular) :=
    X.domain.regular_isOpen.preimage (continuous_id.add continuous_const)
  have hflowE : RicciFlow.Geometry.Flow.IsRicciFlowOn
      (fun σ => X.data.S.base.metric (σ + T0)) ((fun σ : ℝ => σ + T0) ⁻¹' X.domain.regular) :=
    isRicciFlowOn_of_isOpen_subset_regular hS' hJo (fun σ hσ => hσ)
  have hpos : 0 < (ε * r) ^ 2 := by positivity
  have hflowR : RicciFlow.Geometry.Flow.IsRicciFlowOn
      (fun σ => modelChangedMetric (X.data.S.base.metric (σ + T0))) (Icc 0 ((ε * r) ^ 2)) :=
    isRicciFlowOn_modelChanged hpos
      (hflowE.mono (fun σ hσ => hwin ⟨by rw [hT0]; linarith [hσ.1],
        by rw [hT0]; linarith [hσ.2, hεr2]⟩))
  have hinit' : RicciFlow.Pseudolocality.InitialGeometry
      ((fun σ => modelChangedMetric (X.data.S.base.metric (σ + T0))) 0)
      (c : ModelChanged E X.data.M) r δ := by
    simpa only [zero_add] using hinit
  have hEst := hPl (ModelChanged E X.data.M)
    (fun σ => modelChangedMetric (X.data.S.base.metric (σ + T0))) c r ε hr hε hεe
    hflowR hinit'
  have hst : s - T0 + T0 = s := by ring
  have ht : s - T0 ∈ Ioc (0 : ℝ) ((ε * r) ^ 2) :=
    ⟨by rw [hT0]; linarith [hs.1], by rw [hεr2, hT0]; linarith [hs.2]⟩
  have hwball : (w : ModelChanged E X.data.M) ∈ riemannianBallOf
      (modelChangedMetric (X.data.S.base.metric (s - T0 + T0))) (c : ModelChanged E X.data.M)
        (e * r) := by
    have hw' : riemannianEDistOf (X.data.S.base.metric (s - T0 + T0)) c w <
        ENNReal.ofReal (e * r) := by
      rw [hst]; exact hw
    exact lt_of_eq_of_lt (modelChangedMetric_edist _ _ _) hw'
  have hbound := hEst (s - T0) ht w hwball
  have hcn := curvatureNorm_modelChanged (X.data.S.base.metric (s - T0 + T0))
    (w : ModelChanged E X.data.M)
  simp only at hbound
  rw [hcn, hst] at hbound
  refine hbound.trans ?_
  have h6 : 6 ≤ s - T0 := by rw [hT0]; linarith [hs.1]
  have h1 : 1 / 2 / (s - T0) ≤ 1 / 12 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have h2 : 1 / (e * r) ^ 2 ≤ 1 / 130 :=
    one_div_le_one_div_of_le (by norm_num) h130
  linarith

/-- **(S3) over (Cap-L) alone**, with (Cap-P) and (Cap-D) discharged. -/
theorem weakBckwdsDevWideSlabCapture_of_locate
    (hL : WeakBckwdsDevWideSlabCentreLocateStatement.{u} E) :
    WeakBckwdsDevWideSlabCaptureStatement.{u} E :=
  weakBckwdsDevWideSlabCapture_of_children weakBckwdsDevWideSlabCapturePseudo hL
    weakBckwdsDevWideSlabBackwardDistortion

end RicciFlow.Bamler.Structure
