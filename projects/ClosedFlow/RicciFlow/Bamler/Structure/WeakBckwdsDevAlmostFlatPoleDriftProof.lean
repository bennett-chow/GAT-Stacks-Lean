/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevOffAxisPoleDriftProof
import RicciFlow.Geometry.Flow.RicciFlow.ForwardMovingBall
import RicciFlow.Geometry.Flow.RicciFlow.InitialBallCurvature
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonTime
import RicciFlow.Bamler.Transport.KernelLocation
import RicciFlow.Analysis.Heat.Evolving.TransportDistance
import RicciFlow.Geometry.Metric.DiracMoment

/-! # (OA-H) `WeakBckwdsDevAlmostFlatPoleDriftStatement`, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, l.7270–7277 (row form); Bamler HK,
arXiv:2008.07093v3, `Prop_Var_location_Ric_bound` (the worldline first-moment bound under a
local Ricci bound); Perelman, arXiv:math/0211159, Lemma 8.3 type ball distortion.

The target (OA-H) (`WeakBckwdsDevOffAxisPoleDriftProof.lean:163`) is one closed flow, no limits.
J567 suggested a route through Perelman's reduced-distance Harnack (mass `≥ 3/4` on
`B(q, r√τ)`) and an `H_n`-centre. That route is **not needed**: the curvature half of the
almost flat hypothesis already gives the conclusion, with `η = 1`, and the volume clause is
unused.

* **Moving to fixed balls** (generic, proved): `|Rm| ≤ 1` on the moving balls `B_s(q, ρ)`,
  `s ∈ [s₀, t]`, gives `|Rm| ≤ 1` on the fixed ball `B_{s₀}(q, e^{-n²(t-s₀)} ρ / 2)` for every
  `s ∈ [s₀, t]` (`curvature_bound_on_initial_ball_of_moving_bound`), and
  `B_t(q, e^{-n²(t-s₀)} · e^{-n²(t-s₀)} ρ / 2)` lies in that ball
  (`moving_ball_subset_initial_ball_of_curvature_bound`). With `ρ = 2 e^{262 n²}` and
  `t - s₀ ≤ 131`, `|Rm| ≤ 1`, hence `|Ric| ≤ n²`, on `B_t(q, 1) × [s₀, t]`.
* **Worldline first moment** (proved, `kernel_worldline_moment_le_on_subinterval`, Bamler HK
  `Prop_Var_location_Ric_bound`): with `r = √(t - s₀) < 12`, `α = 1/12`, `K = 131 n²`:
  `d_{W₁}^{s₀}(ν_{q,t; s₀}, δ_q) ≤ L(n) r ≤ 12 L(n)`. The integral is that `W₁` distance.
* **Dimension zero**: a closed connected `0`-manifold is one point, `d ≡ 0`.

The argument copies the (Cap-D) computation and the worldline step of the proved (D-R-P); it
cites only generic lemmas. No proof here uses `LemWeakBckwdsPseudoStatement`, (SC), (FX),
(WC1), (WC2), (PW-*), (K′), (D), (D-K), (K1)/(K1-a), `hstar`, `hessTensorAt`,
`Box216BridgeTransport`, hDevWA, hLim-Gen, CSR, Prop 17.1 or any spine box.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Transport
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **Dimension zero.** A closed connected row modelled on a zero-dimensional `E` is one point:
charts are injective into a subsingleton, so points are open, and a connected discrete space is
a subsingleton. Hence `d_s(q, w) = 0`. -/
theorem weakBckwdsDevDist_eq_zero_of_finrank_eq_zero (X : ClosedUnitRicciSource.{u} E)
    (h0 : Module.finrank ℝ E = 0) (s : ℝ) (q w : X.data.M) :
    weakBckwdsDevDist X s q w = 0 := by
  have hE : Subsingleton E := Module.finrank_zero_iff.mp h0
  have hopen : ∀ x : X.data.M, IsOpen ({x} : Set X.data.M) := by
    intro x
    have hsrc : (chartAt E x).source = {x} := by
      ext y
      constructor
      · intro hy
        exact (chartAt E x).injOn hy (mem_chart_source E x) (Subsingleton.elim _ _)
      · rintro rfl
        exact mem_chart_source E _
    rw [← hsrc]
    exact (chartAt E x).open_source
  have : DiscreteTopology X.data.M := discreteTopology_iff_isOpen_singleton.mpr hopen
  have hw : w = q := isPreconnected_univ.subsingleton (mem_univ w) (mem_univ q)
  subst hw
  simp only [weakBckwdsDevDist, riemannianEDistOf_self, ENNReal.toReal_zero]

/-- **(OA-H) is proved** with `η = 1`, `ρ = 2 e^{262 n²}`, `B₀ = 12 L(n)`. -/
theorem weakBckwdsDevAlmostFlatPoleDrift :
    WeakBckwdsDevAlmostFlatPoleDriftStatement.{u} E := by
  intro n hdim
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · refine ⟨1, 1, 0, one_pos, fun X _ t s₀ q _ _ _ _ _ => ?_⟩
    have h0 : Module.finrank ℝ E = 0 := hdim.trans hn0
    simp only [weakBckwdsDevDist_eq_zero_of_finrank_eq_zero X h0, integral_zero, le_refl]
  have hn : 0 < Module.finrank ℝ E := hdim ▸ hnpos
  have : NeZero (Module.finrank ℝ E) := ⟨hn.ne'⟩
  have hN0 : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) ^ 2 := by positivity
  set L : ℝ := localKernelLocationConstant (Module.finrank ℝ E) (1 / 12)
    (131 * (Module.finrank ℝ E : ℝ) ^ 2) with hL
  have hL0 : 0 ≤ L := (localKernelLocationConstant_pos _ (by norm_num)).le
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : ℝ, q₀ = Real.exp (-((Module.finrank ℝ E : ℝ) ^ 2 * 131)) :=
    ⟨_, rfl⟩
  have hq0 : 0 < q₀ := hq₀ ▸ Real.exp_pos _
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 2 / (q₀ * q₀) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ by positivity
  have hqqρ : q₀ * q₀ * (ρ / 2) = 1 := by rw [hρ]; field_simp
  refine ⟨1, ρ, L * 12, one_pos, fun X hreg t s₀ q has hst htT h131 hflat => ?_⟩
  have hcarrier : Icc X.kernelStart X.time ⊆ X.domain.carrier :=
    hreg.trans X.domain.regular_subset
  have hreg' : Ioo X.kernelStart X.time ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hreg
  have hg : MetricFamilyLocallySmoothOn X.data.S.base.metric X.kernelStart X.time :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hcn : ∀ s (y : X.data.M), RicciFlow.Pseudolocality.curvatureNorm
      (X.data.S.base.metric s) y =
        Real.sqrt (normSq0S (X.data.S.base.metric s) y 4 (X.data.S.base.rm04 s y)) := by
    intro s y
    simp only [RicciFlow.Pseudolocality.curvatureNorm, SolutionFamily.rm04, metricRm04_apply]
  have hslab : Icc s₀ t ⊆ X.domain.carrier := (Icc_subset_Icc has htT).trans hcarrier
  have hregst : Ioo s₀ t ⊆ X.domain.regular :=
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc has htT)).trans hreg
  have hts : t - s₀ ≤ 131 := by linarith
  -- Step 1: the moving-ball bound, then `|Rm| ≤ 1` on `B_t(q, 1) × [s₀, t]`.
  have hmov : ∀ s ∈ Icc s₀ t, ∀ y ∈ riemannianBallOf (X.data.S.base.metric s) q ρ,
      Real.sqrt (normSq0S (X.data.S.base.metric s) y 4 (X.data.S.base.rm04 s y)) ≤ 1 := by
    intro s hs y hy
    exact (hflat s ⟨h131.trans hs.1, hs.2⟩).1 y (ENNReal.toReal_lt_of_lt_ofReal hy)
  have hcap := curvature_bound_on_initial_ball_of_moving_bound X.data.S X.data.isSolution
    (Q := 1) zero_le_one hρ0 q hslab hregst hmov
  have hsub := moving_ball_subset_initial_ball_of_curvature_bound X.data.S X.data.isSolution
    (Q := 1) zero_le_one q hslab hregst (fun r hr x hx => by rw [hcn]; exact hcap r hr x hx)
    (right_mem_Icc.mpr hst)
  have hqe : q₀ ≤ Real.exp (-((Module.finrank ℝ E : ℝ) ^ 2 * 1 * (t - s₀))) := by
    rw [hq₀]
    exact Real.exp_le_exp.mpr (neg_le_neg (by nlinarith))
  have hcurv : ∀ s ∈ Icc s₀ t, ∀ y : X.data.M,
      riemannianEDistOf (X.data.S.base.metric t) q y < ENNReal.ofReal 1 →
      Real.sqrt (normSq0S (X.data.S.base.metric s) y 4 (X.data.S.base.rm04 s y)) ≤ 1 := by
    intro s hs y hy
    refine hcap s hs y (hsub ?_)
    change riemannianEDistOf _ q y < ENNReal.ofReal _
    refine hy.trans_le (ENNReal.ofReal_le_ofReal ?_)
    have hsq := mul_le_mul_of_nonneg_right (mul_le_mul hqe hqe hq0.le (hq0.le.trans hqe))
      (show 0 ≤ ρ / 2 by positivity)
    nlinarith
  have hric : ∀ s ∈ Icc s₀ t, ∀ y : X.data.M,
      riemannianEDistOf (X.data.S.base.metric t) q y < ENNReal.ofReal 1 →
      Real.sqrt (normSq0S (X.data.S.base.metric s) y 2 (X.data.S.ricciAt s y)) ≤
        (Module.finrank ℝ E : ℝ) ^ 2 := by
    intro s hs y hy
    have h3 : Real.sqrt (normSq0S (X.data.S.base.metric s) y 2 (X.data.S.ricciAt s y)) ≤
        (Module.finrank ℝ E : ℝ) ^ 2 *
          Real.sqrt (normSq0S (X.data.S.base.metric s) y 4 (X.data.S.base.rm04 s y)) :=
      RicciFlow.Geometry.ChartCutoff.sqrt_normSq0S_ricciAt_le_curvDerivNorm
        X.data.S.base.metric X.domain s y
    calc _ ≤ _ := h3
      _ ≤ (Module.finrank ℝ E : ℝ) ^ 2 * 1 := mul_le_mul_of_nonneg_left (hcurv s hs y hy) hN0
      _ = _ := mul_one _
  -- Step 2: the worldline first moment of `ν_{q, t; s₀}`.
  have hloc : (riemannianWassersteinOne (X.data.S.base.metric s₀)
      (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has hst htT q)
      (Measure.dirac q).toProbabilityMeasure).toReal ≤ L * 12 := by
    rcases hst.eq_or_lt with heq | hlt
    · subst heq
      rw [conjugateKernelProbability_self, riemannianWassersteinOne_dirac_dirac,
        riemannianEDistOf_self, ENNReal.toReal_zero]
      positivity
    · have hpos : 0 < t - s₀ := sub_pos.mpr hlt
      set r : ℝ := Real.sqrt (t - s₀) with hr
      have hr0 : 0 < r := Real.sqrt_pos.2 hpos
      have hr2 : r ^ 2 = t - s₀ := Real.sq_sqrt hpos.le
      have hr12 : r ≤ 12 := by nlinarith
      have hRicK : ∀ s' ∈ Icc (t - r ^ 2) t, ∀ y : X.data.M,
          riemannianEDistOf (X.data.S.base.metric t) q y < ENNReal.ofReal (1 / 12 * r) →
            Real.sqrt (normSq0S (X.data.S.base.metric s') y 2 (X.data.S.ricciAt s' y)) ≤
              131 * (Module.finrank ℝ E : ℝ) ^ 2 / r ^ 2 := by
        intro s' hs' y hy
        rw [hr2] at hs' ⊢
        refine (hric s' ⟨by linarith [hs'.1], hs'.2⟩ y
          (hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))).trans ?_
        rw [le_div_iff₀ hpos]
        nlinarith
      have key : ∀ (s' : ℝ) (has' : X.kernelStart ≤ s') (hsb' : s' ≤ t), s' = t - r ^ 2 →
          (riemannianWassersteinOne (X.data.S.base.metric s')
            (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has' hsb' htT q)
            (Measure.dirac q).toProbabilityMeasure).toReal ≤ L * r := by
        intro s' has' hsb' hs'
        subst hs'
        exact kernel_worldline_moment_le_on_subinterval X.data.S X.data.isSolution hr0
          (by norm_num) (by positivity) hcarrier hreg' hg has' htT q hRicK X.kernel X.isKernel
      exact (key s₀ has hst (by linarith)).trans (mul_le_mul_of_nonneg_left hr12 hL0)
  -- Step 3: the integral is that `W₁` distance.
  have hI : ∫ w, weakBckwdsDevDist X s₀ q w
      ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel t q s₀) =
      (riemannianWassersteinOne (X.data.S.base.metric s₀)
        (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has hst htT q)
        (Measure.dirac q).toProbabilityMeasure).toReal := by
    rw [riemannianWassersteinOne_comm, riemannianWassersteinOne_dirac_toReal_eq_integral,
      coe_conjugateKernelProbability]
    rfl
  rw [hI]
  exact hloc

/-! ## Closures over (OA-G) alone -/

/-- **Shared (OA-PD) over (OA-G) alone.** -/
theorem weakBckwdsDevOffAxisPoleDrift_of_almostFlat
    (hG : WeakBckwdsDevOffAxisAlmostFlatStatement.{u} E) :
    WeakBckwdsDevOffAxisPoleDriftStatement.{u} E :=
  weakBckwdsDevOffAxisPoleDrift_of_children hG weakBckwdsDevAlmostFlatPoleDrift

/-- **(PD) over (OA-G) alone.** -/
theorem weakBckwdsDevStaticConeFarPoleDrift_of_almostFlat
    (hG : WeakBckwdsDevOffAxisAlmostFlatStatement.{u} E) :
    WeakBckwdsDevStaticConeFarPoleDriftStatement.{u} E :=
  weakBckwdsDevStaticConeFarPoleDrift_of_children hG weakBckwdsDevAlmostFlatPoleDrift

/-- **(PD-b) over (OA-G) alone.** -/
theorem weakBckwdsDevStaticConeBasePoleDrift_of_almostFlat
    (hG : WeakBckwdsDevOffAxisAlmostFlatStatement.{u} E) :
    WeakBckwdsDevStaticConeBasePoleDriftStatement.{u} E :=
  weakBckwdsDevStaticConeBasePoleDrift_of_children hG weakBckwdsDevAlmostFlatPoleDrift

end RicciFlow.Bamler.Structure
