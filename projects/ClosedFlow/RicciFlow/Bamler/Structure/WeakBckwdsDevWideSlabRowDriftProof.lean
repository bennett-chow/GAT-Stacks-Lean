/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevWideSlabCentreDriftProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevWideSlabCentreLocateProof
import RicciFlow.Bamler.Variance.CenterTransport
import RicciFlow.Analysis.Heat.Evolving.TransportDistance

/-! # (D-R) `WeakBckwdsDevWideSlabRowDriftStatement` over its two time ranges

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`, line 7268;
Bamler HK (arXiv:2008.07093v3), `Prop_Var_location_Ric_bound`, `Cor_P_sub_Pvar`(b).

Target: `WeakBckwdsDevWideSlabRowDriftStatement` (`WeakBckwdsDevWideSlabCentreDriftProof.lean`).
It is closed here (`weakBckwdsDevWideSlabRowDrift_of_children`) over the two ranges of `τ`:

* **(D-R-P)** `WeakBckwdsDevWideSlabRowDriftPastStatement`: `τ ∈ [125, 130]`, slices at or before
  the centre time `T - 125` (worldline moment bound + `W₁` monotonicity, no comparison);
* **(D-R-F)** `WeakBckwdsDevWideSlabRowDriftFutureStatement`: `τ ∈ [120, 125]`, slices at or after
  the centre time (monotonicity down to `T - 130`, then the reverse transport/ordinary
  comparison as in (Cap-L) `weakBckwdsDevWideSlabCentreLocate`).

The glue takes the larger constant and the larger curvature radius. (D-R-P) is proved here
(`weakBckwdsDevWideSlabRowDriftPast`), so (D-R) rests on (D-R-F) only
(`weakBckwdsDevWideSlabRowDrift_of_future`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange RicciFlow.Bamler.Transport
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
/-- **Child (D-R-P): drift at slices before the centre time**, `τ ∈ [125, 130]`, `s = T - τ`.

*Why true.* (Cap-D) `weakBckwdsDevWideSlabBackwardDistortion` on `[s, T - 125]` with
`R₀ ≥ 2 ρ / q² + 1`, `q = e^{-5 K}`, `ρ = 12`, turns the moving-ball bound into `|Rm| ≤ 1`, hence
`|Ric| ≤ n²`, on `B_{T-125}(c, ρ) × [s, T - 125]`. `kernel_worldline_moment_le_on_subinterval`
(`t₀ = T - 125`, `r² = T - 125 - s ≤ 5`, `α = 1`, `K = 5 n²`) gives
`W₁^s(ν_{c, T-125; s}, δ_c) ≤ L(n) √5` (and `= 0` when `s = T - 125`). `W₁` monotonicity
(`IsEvolvingHeatKernel.wassersteinOne_mixture_le` on `ν_{x, T; T-125}` and `δ_c`, with
`conjugateKernelMixture_conjugate`) gives `W₁^s(ν_{c, T-125; s}, ν_{x, T; s}) ≤
W₁^{T-125}(δ_c, ν_{x, T; T-125}) ≤ √(125 H_n)` (`IsHnCenter.wassersteinOne_dirac_le`), and
`W₁^s(ν_{x, T; s}, δ_z) ≤ √(130 H_n)`. The `W₁` triangle gives
`d_s(c, z) ≤ L √5 + √(125 H_n) + √(130 H_n)`.

*Refute note.* Static flat `ℝⁿ`: `c, z` lie within `√(125 H_n)`, `√(130 H_n)` of `x`. -/
def WeakBckwdsDevWideSlabRowDriftPastStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∃ C₁ R₀ : ℝ, 0 < R₀ ∧ ∀ (X : ClosedUnitRicciSource.{u} E) (x c : X.data.M),
    X.kernelStart ≤ X.time - 130 → Icc X.kernelStart X.time ⊆ X.domain.regular →
    (∀ s ∈ Icc (X.time - 130) (X.time - 120), ∀ w : X.data.M,
      riemannianEDistOf (X.data.S.base.metric s) c w < ENNReal.ofReal R₀ →
      RicciFlow.Pseudolocality.curvatureNorm (X.data.S.base.metric s) w ≤ 1) →
    IsHnCenter X.data.S.base.metric X.kernel x X.time (X.time - 125) c →
    ∀ τ ∈ Icc (125 : ℝ) 130, ∀ z : X.data.M,
      IsHnCenter X.data.S.base.metric X.kernel x X.time (X.time - τ) z →
      weakBckwdsDevDist X (X.time - τ) c z ≤ C₁

variable (E) in
/-- **Child (D-R-F): drift at slices after the centre time**, `τ ∈ [120, 125]`, `s = T - τ`.

*Why true.* Put `s⁻ = s - 5 ∈ [T - 130, T - 125]`. As in (D-R-P) at `s⁻`:
`W₁^{s⁻}(δ_c, ν_{c, T-125; s⁻}) ≤ L √5`, `W₁^{s⁻}(ν_{c, T-125; s⁻}, ν_{x, T; s⁻}) ≤ √(125 H_n)`, and
by monotonicity from `s`, `W₁^{s⁻}(ν_{x, T; s⁻}, ν_{z, s; s⁻}) ≤ W₁^s(ν_{x, T; s}, δ_z) ≤
√(130 H_n)`. The worldline bound at `(c, s)` (`r = √5`, `|Ric| ≤ n²` on `B_s(c, 12) × [s⁻, s]`
by (Cap-D)) adds `W₁^{s⁻}(ν_{c, s; s⁻}, δ_c) ≤ L √5`, so `(z, s)` lies in the transport
neighbourhood `P*(c, s; A, 5, 0)`, `A = 2 L √5 + √(125 H_n) + √(130 H_n) + 1`.
`ordinary_transport_neighborhoods_of_continuous_threshold` (reverse inclusion, `r = 1`,
`K = n²`, `T⁻ = 5`, `T⁺ = 0`), with `|Ric| ≤ n²` on `B_s(c, A') × [s⁻, s]` from (Cap-D) at
`R₀ ≥ 2 max(A', 12) / q² + 1`, gives `d_s(c, z) < A'(n)`.

*Refute note.* Static flat `ℝⁿ`: as for (D-R-P). -/
def WeakBckwdsDevWideSlabRowDriftFutureStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∃ C₁ R₀ : ℝ, 0 < R₀ ∧ ∀ (X : ClosedUnitRicciSource.{u} E) (x c : X.data.M),
    X.kernelStart ≤ X.time - 130 → Icc X.kernelStart X.time ⊆ X.domain.regular →
    (∀ s ∈ Icc (X.time - 130) (X.time - 120), ∀ w : X.data.M,
      riemannianEDistOf (X.data.S.base.metric s) c w < ENNReal.ofReal R₀ →
      RicciFlow.Pseudolocality.curvatureNorm (X.data.S.base.metric s) w ≤ 1) →
    IsHnCenter X.data.S.base.metric X.kernel x X.time (X.time - 125) c →
    ∀ τ ∈ Icc (120 : ℝ) 125, ∀ z : X.data.M,
      IsHnCenter X.data.S.base.metric X.kernel x X.time (X.time - τ) z →
      weakBckwdsDevDist X (X.time - τ) c z ≤ C₁

/-! ## (D-R) over the children -/

/-- **(D-R) over (D-R-P) and (D-R-F).** `C₁` and `R₀` are the larger of the two; the curvature
hypothesis on the larger ball gives it on each smaller one. -/
theorem weakBckwdsDevWideSlabRowDrift_of_children
    (hP : WeakBckwdsDevWideSlabRowDriftPastStatement.{u} E)
    (hF : WeakBckwdsDevWideSlabRowDriftFutureStatement.{u} E) :
    WeakBckwdsDevWideSlabRowDriftStatement.{u} E := by
  intro n hdim h2n
  obtain ⟨C₁, R₁, hR₁, h₁⟩ := hP n hdim h2n
  obtain ⟨C₂, R₂, -, h₂⟩ := hF n hdim h2n
  refine ⟨max C₁ C₂, max R₁ R₂, lt_max_of_lt_left hR₁, ?_⟩
  intro X x c hks hreg hcurv hc τ hτ z hz
  have hmono : ∀ R ≤ max R₁ R₂, ∀ s ∈ Icc (X.time - 130) (X.time - 120), ∀ w : X.data.M,
      riemannianEDistOf (X.data.S.base.metric s) c w < ENNReal.ofReal R →
      RicciFlow.Pseudolocality.curvatureNorm (X.data.S.base.metric s) w ≤ 1 :=
    fun R hR s hs w hw => hcurv s hs w (hw.trans_le (ENNReal.ofReal_le_ofReal hR))
  rcases le_total 125 τ with h | h
  · exact (h₁ X x c hks hreg (hmono R₁ (le_max_left _ _)) hc τ ⟨h, hτ.2⟩ z hz).trans
      (le_max_left _ _)
  · exact (h₂ X x c hks hreg (hmono R₂ (le_max_right _ _)) hc τ ⟨hτ.1, h⟩ z hz).trans
      (le_max_right _ _)

/-! ## (D-R-P) is proved -/

/-- **(D-R-P) is proved**: (Cap-D) caps `|Ric|` on `B_{T-125}(c, 3) × [s, T - 125]`, the
worldline moment bound locates `ν_{c, T-125; s}` near `c`, `W₁` monotonicity moves the
`H_n`-centre bound of `c` down to `s`, and the `W₁` triangle closes. -/
theorem weakBckwdsDevWideSlabRowDriftPast :
    WeakBckwdsDevWideSlabRowDriftPastStatement.{u} E := by
  intro n hdim h2n
  have hn : 0 < Module.finrank ℝ E := by omega
  have : NeZero (Module.finrank ℝ E) := ⟨hn.ne'⟩
  obtain ⟨KD, hKD, hDs⟩ := weakBckwdsDevWideSlabBackwardDistortion.{u} (E := E) n hdim h2n
  set N : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 with hN
  have hN0 : 0 ≤ N := by positivity
  set L : ℝ := localKernelLocationConstant (Module.finrank ℝ E) 1 (5 * N) with hL
  have hL0 : 0 ≤ L := (localKernelLocationConstant_pos _ one_pos).le
  set q : ℝ := Real.exp (-(KD * 5)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  set R₀ : ℝ := 2 * 3 / (q * q) + 1 with hR₀
  have hR₀0 : 0 < R₀ := by positivity
  have hqq : 2 * 3 ≤ q * q * R₀ := by
    have : q * q * (2 * 3 / (q * q)) = 2 * 3 := by field_simp
    nlinarith [mul_pos hq0 hq0]
  have hH0 : 0 ≤ Hn (Module.finrank ℝ E) := (Hn_pos _).le
  refine ⟨L * 3 + Real.sqrt (Hn (Module.finrank ℝ E) * 125) +
    Real.sqrt (Hn (Module.finrank ℝ E) * 130), R₀, hR₀0,
    fun X x c hks hreg hmov hc τ hτ z hz => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = X.time - 125 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = X.time - τ := ⟨_, rfl⟩
  rw [← hb] at hc
  rw [← hs] at hz ⊢
  have hsb : s ≤ b := by linarith [hτ.1]
  have h5 : b - s ≤ 5 := by linarith [hτ.2]
  have has : X.kernelStart ≤ s := hks.trans (by linarith [hτ.2])
  have hbT : b ≤ X.time := by linarith
  have hreg' : Ioo X.kernelStart X.time ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hreg
  have hcarrier : Icc X.kernelStart X.time ⊆ X.domain.carrier :=
    hreg.trans X.domain.regular_subset
  have hg : MetricFamilyLocallySmoothOn X.data.S.base.metric X.kernelStart X.time :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  -- Step 1: `|Rm| ≤ 1`, hence `|Ric| ≤ N`, on `B_b(c, 3) × [s, b]`, by (Cap-D).
  have hcurv : ∀ s' ∈ Icc s b, ∀ y : X.data.M,
      riemannianEDistOf (X.data.S.base.metric b) c y < ENNReal.ofReal 3 →
      RicciFlow.Pseudolocality.curvatureNorm (X.data.S.base.metric s') y ≤ 1 := by
    intro s' hs' y hy
    have he1 : Real.exp (-(KD * (b - s'))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hKD (by linarith [hs'.2])))
    have hqe : q ≤ Real.exp (-(KD * (b - s'))) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith [hs'.1]) hKD))
    have hsq := mul_le_mul_of_nonneg_right (mul_le_mul hqe hqe hq0.le (hq0.le.trans hqe))
      hR₀0.le
    have hin : (3 : ℝ) ≤ Real.exp (-(KD * (b - s'))) *
        (Real.exp (-(KD * (b - s'))) * (R₀ / 2)) := by nlinarith
    have hout : Real.exp (-(KD * (b - s'))) * (R₀ / 2) ≤ R₀ := by
      nlinarith [mul_le_mul_of_nonneg_right he1 hR₀0.le]
    have hys := hDs X s' b R₀ c y hs'.2 hR₀0
      ((Icc_subset_Icc (has.trans hs'.1) hbT).trans hreg)
      (fun s'' hs'' w hw => hmov s'' ⟨by linarith [hs''.1, hs'.1], by linarith [hs''.2]⟩ w hw)
      (hy.trans_le (ENNReal.ofReal_le_ofReal hin))
    exact hmov s' ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ y
      (hys.trans_le (ENNReal.ofReal_le_ofReal hout))
  have hcn : ∀ t (y : X.data.M), RicciFlow.Pseudolocality.curvatureNorm
      (X.data.S.base.metric t) y =
        Real.sqrt (normSq0S (X.data.S.base.metric t) y 4 (X.data.S.base.rm04 t y)) := by
    intro t y
    simp only [RicciFlow.Pseudolocality.curvatureNorm, SolutionFamily.rm04, metricRm04_apply]
  have hric : ∀ s' ∈ Icc s b, ∀ y : X.data.M,
      riemannianEDistOf (X.data.S.base.metric b) c y < ENNReal.ofReal 3 →
      Real.sqrt (normSq0S (X.data.S.base.metric s') y 2 (X.data.S.ricciAt s' y)) ≤ N := by
    intro s' hs' y hy
    have h3 : Real.sqrt (normSq0S (X.data.S.base.metric s') y 2 (X.data.S.ricciAt s' y)) ≤
        N * Real.sqrt (normSq0S (X.data.S.base.metric s') y 4 (X.data.S.base.rm04 s' y)) :=
      RicciFlow.Geometry.ChartCutoff.sqrt_normSq0S_ricciAt_le_curvDerivNorm
        X.data.S.base.metric X.domain s' y
    have h4 := hcurv s' hs' y hy
    rw [hcn] at h4
    calc _ ≤ _ := h3
      _ ≤ N * 1 := mul_le_mul_of_nonneg_left h4 hN0
      _ = N := mul_one N
  -- Step 2: the kernel based at `(c, b)` is located near `c` at time `s`.
  have hloc : (riemannianWassersteinOne (X.data.S.base.metric s)
      (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has hsb hbT c)
      (Measure.dirac c).toProbabilityMeasure).toReal ≤ L * 3 := by
    rcases hsb.eq_or_lt with heq | hlt
    · subst heq
      rw [conjugateKernelProbability_self, riemannianWassersteinOne_dirac_dirac,
        riemannianEDistOf_self, ENNReal.toReal_zero]
      positivity
    · have hpos : 0 < b - s := sub_pos.mpr hlt
      set r : ℝ := Real.sqrt (b - s) with hr
      have hr0 : 0 < r := Real.sqrt_pos.mpr hpos
      have hr2 : r ^ 2 = b - s := Real.sq_sqrt hpos.le
      have hr3 : r ≤ 3 := by nlinarith
      have hRicK : ∀ s' ∈ Icc (b - r ^ 2) b, ∀ y : X.data.M,
          riemannianEDistOf (X.data.S.base.metric b) c y < ENNReal.ofReal (1 * r) →
            Real.sqrt (normSq0S (X.data.S.base.metric s') y 2 (X.data.S.ricciAt s' y)) ≤
              5 * N / r ^ 2 := by
        intro s' hs' y hy
        rw [hr2] at hs' ⊢
        refine (hric s' ⟨by linarith [hs'.1], hs'.2⟩ y
          (hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))).trans ?_
        rw [le_div_iff₀ hpos]
        nlinarith [mul_le_mul_of_nonneg_left h5 hN0]
      have key : ∀ (s' : ℝ) (has' : X.kernelStart ≤ s') (hsb' : s' ≤ b), s' = b - r ^ 2 →
          (riemannianWassersteinOne (X.data.S.base.metric s')
            (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has' hsb' hbT c)
            (Measure.dirac c).toProbabilityMeasure).toReal ≤ L * r := by
        intro s' has' hsb' hs'
        subst hs'
        exact kernel_worldline_moment_le_on_subinterval X.data.S X.data.isSolution hr0 one_pos
          (mul_nonneg (by norm_num) hN0) hcarrier hreg' hg has' hbT c hRicK X.kernel X.isKernel
      exact (key s has hsb (by linarith)).trans (mul_le_mul_of_nonneg_left hr3 hL0)
  -- Step 3: `W₁` monotonicity from `b` down to `s`.
  have hSR : ∀ v ∈ Ioo s b, ∀ (y : X.data.M) (w : TangentSpace 𝓘(ℝ, E) y),
      -2 * ricciTensor (X.data.S.base.metric v) y w w ≤
        deriv (fun u => (X.data.S.base.metric u).inner y w w) v := by
    intro v hv y w
    have hh := (metricDerivAt X.data.S X.data.isSolution
      ⟨v, hreg' ⟨has.trans_lt hv.1, hv.2.trans_le hbT⟩⟩ y w w).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  have hm := X.isKernel.wassersteinOne_mixture_le hg has hsb hbT hSR
    (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel (has.trans hsb) hbT
      le_rfl x) (Measure.dirac c).toProbabilityMeasure
  rw [show conjugateKernelMixture X.data.S.base.metric X.kernel X.isKernel has hsb hbT
      (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel (has.trans hsb) hbT
        le_rfl x) =
      conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has (hsb.trans hbT)
        le_rfl x from X.isKernel.conjugateKernelMixture_conjugate has hsb hbT le_rfl x,
    conjugateKernelMixture_dirac] at hm
  have hm' := ENNReal.toReal_mono (riemannianWassersteinOne_ne_top _ _ _) hm
  have hcb := hc.wassersteinOne_dirac_le X.isKernel (has.trans hsb) le_rfl
  rw [riemannianWassersteinOne_comm] at hcb
  have hTb : Real.sqrt (Hn (Module.finrank ℝ E) * (X.time - b)) =
      Real.sqrt (Hn (Module.finrank ℝ E) * 125) := by
    rw [show X.time - b = 125 by linarith]
  have hzs := hz.wassersteinOne_dirac_le X.isKernel has le_rfl
  have hzs' : Real.sqrt (Hn (Module.finrank ℝ E) * (X.time - s)) ≤
      Real.sqrt (Hn (Module.finrank ℝ E) * 130) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hH0)
  -- Step 4: the `W₁` triangle.
  have t1 := riemannianWassersteinOne_toReal_triangle (X.data.S.base.metric s)
    (Measure.dirac c).toProbabilityMeasure
    (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has hsb hbT c)
    (Measure.dirac z).toProbabilityMeasure
  have t2 := riemannianWassersteinOne_toReal_triangle (X.data.S.base.metric s)
    (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has hsb hbT c)
    (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has (hsb.trans hbT)
      le_rfl x)
    (Measure.dirac z).toProbabilityMeasure
  rw [riemannianWassersteinOne_dirac_dirac, riemannianWassersteinOne_comm
    (X.data.S.base.metric s) (Measure.dirac c).toProbabilityMeasure] at t1
  have c1 := congrArg ENNReal.toReal (riemannianWassersteinOne_comm (X.data.S.base.metric s)
    (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has (hsb.trans hbT)
      le_rfl x)
    (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has hsb hbT c))
  have c2 := congrArg ENNReal.toReal (riemannianWassersteinOne_comm (X.data.S.base.metric s)
    (Measure.dirac z).toProbabilityMeasure
    (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel has (hsb.trans hbT)
      le_rfl x))
  change (riemannianEDistOf (X.data.S.base.metric s) c z).toReal ≤ _
  linarith

/-- **(D-R) over (D-R-F)**: (D-R-P) is proved. -/
theorem weakBckwdsDevWideSlabRowDrift_of_future
    (hF : WeakBckwdsDevWideSlabRowDriftFutureStatement.{u} E) :
    WeakBckwdsDevWideSlabRowDriftStatement.{u} E :=
  weakBckwdsDevWideSlabRowDrift_of_children weakBckwdsDevWideSlabRowDriftPast hF

end RicciFlow.Bamler.Structure
