/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevAlmostFlatPoleDriftProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarCentreEarlyChartProof

/-! # (OA-G′): curvature-only off-axis flatness, rewired consumers, and a chart split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`,
lines 7240–7277 (`|Rm| ≤ ε'ᵢ → 0` on `P(x'ᵢ, 0; 10)`).

J575 (`WeakBckwdsDevAlmostFlatPoleDriftProof.lean`) proved (OA-H) using only the curvature
half of `WeakBckwdsDevAlmostFlatAt`. This file drops the volume half throughout.

* **(OA-G′)** `WeakBckwdsDevOffAxisCurvFlatStatement`: (OA-G) with the conclusion
  `WeakBckwdsDevCurvFlatAt` (`|Rm|_{g_s} ≤ η` on `B_{g_s}(q, ρ)`, `s ∈ [T - 131, t]`); same
  quantifiers and constants. (OA-G) ⇒ (OA-G′) is `weakBckwdsDevOffAxisCurvFlat_of_almostFlat`.
* **(OA-H′)** `WeakBckwdsDevCurvFlatPoleDriftStatement`, **proved**
  (`weakBckwdsDevCurvFlatPoleDrift`): J575's argument, verbatim, with the curvature hypothesis.
* **(PD), (PD-b) over (OA-G′) alone**: `weakBckwdsDevStaticConeFarPoleDrift_of_curvFlat`,
  `weakBckwdsDevStaticConeBasePoleDrift_of_curvFlat`.
* **(OA-G′) over one chart child** (`weakBckwdsDevOffAxisCurvFlat_of_earlyChart`):
  (OA-C) `WeakBckwdsDevOffAxisEarlyChartStatement`, a small `δ`-controlled flat chart centred
  at the off-axis point over `[T - 131, t]` (`δ ≤ 1`), is upgraded to `|Rm| ≤ η` on every
  `B_{g_s}(q, ρ)` by the proved pseudolocality (SC-P) `weakBckwdsDevPseudolocalFlatBall`, after
  the proved rescaling (RS) `wideSlabChartRescale'` (J581) when (SC-P)'s precision exceeds `1`.
  (OA-C) is true whenever (OA-G) is: at `q`, `|Rm| ≤ η` and volume ratio `≥ 1 - η` on
  `B_t(q, ρ)` give an injectivity radius bound (Cheeger–Gromov–Taylor), hence a nearly
  Euclidean `g_t`-exponential chart, and `|Ric| ≤ n² η` keeps it controlled for `g_s`.

*Route note (not used here).* (E12) `WeakBckwdsDevFarCentreEarlyChartStatement` does not give
(OA-G′): it charts centres of time-`T` poles with `y = 0`, while (PD-b) has the pole `(q, t)`.
It does give (PD) directly: chart at a centre `z` of `(x', T)`, (SC-P) at `z`,
`d_t(q, z) ≤ C₀ + √(2Hₙ)`, `moving_ball_subset_initial_ball_of_curvature_bound` for `d_s(q, z)`,
then (OA-H′) at `q` (about 120 lines).

No proof here uses `LemWeakBckwdsPseudoStatement`, (SC), (SC-a), (FX), (WC1), (WC2), (PW-*),
(K′), (D), (D-K), (K1)/(K1-a), `CurvBall` lemmas, `hstar`, `hessTensorAt`,
`Box216BridgeTransport`, hDevWA, hLim-Gen, CSR, Prop 17.1 or any spine box.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Transport RicciFlow.Geometry.ModelChange
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## Statements -/

/-- **Curvature-flat backward neighbourhood** of `(q, t)`: for `s ∈ [T - 131, t]`,
`|Rm|_{g_s} ≤ η` on `B_{g_s}(q, ρ)` (the curvature half of `WeakBckwdsDevAlmostFlatAt`). -/
def WeakBckwdsDevCurvFlatAt (X : ClosedUnitRicciSource.{u} E) (t : ℝ) (q : X.data.M)
    (η ρ : ℝ) : Prop :=
  ∀ s ∈ Icc (X.time - 131) t, ∀ w, weakBckwdsDevDist X s q w < ρ →
    Real.sqrt (normSq0S (X.data.S.base.metric s) w 4 (X.data.S.base.rm04 s w)) ≤ η

theorem WeakBckwdsDevAlmostFlatAt.curvFlat {X : ClosedUnitRicciSource.{u} E} {t : ℝ}
    {q : X.data.M} {η ρ : ℝ} (h : WeakBckwdsDevAlmostFlatAt X t q η ρ) :
    WeakBckwdsDevCurvFlatAt X t q η ρ :=
  fun s hs => (h s hs).1

variable (E) in
/-- **(OA-G′): off-axis row points have curvature-flat backward neighbourhoods** (Bamler III,
Claim `Cl_x_pp_no_expansion`, l.7240–7277). (OA-G) `WeakBckwdsDevOffAxisAlmostFlatStatement`
with the conclusion weakened to `WeakBckwdsDevCurvFlatAt`; same quantifiers and constants.

*Why true.* (OA-G) implies it (`weakBckwdsDevOffAxisCurvFlat_of_almostFlat`); its own route is
(OA-C) + (SC-P) (`weakBckwdsDevOffAxisCurvFlat_of_earlyChart`). -/
def WeakBckwdsDevOffAxisCurvFlatStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ Cy η ρ : ℝ, 0 < η → ∃ A₀ : ℝ, ∀ D' : ℝ, ∀ᶠ k in atTop,
    ∀ q : (X (L.subsequence k)).data.M,
      WeakBckwdsDevOffAxisAt (X (L.subsequence k)) (y (L.subsequence k))
        (t (L.subsequence k)) A₀ D' Cy q →
      WeakBckwdsDevCurvFlatAt (X (L.subsequence k)) (t (L.subsequence k)) q η ρ

variable (E) in
/-- **(OA-H′): pole drift on a curvature-flat neighbourhood** (one closed flow, no limits).
(OA-H) `WeakBckwdsDevAlmostFlatPoleDriftStatement` with the hypothesis weakened to
`WeakBckwdsDevCurvFlatAt`. Proved below (`weakBckwdsDevCurvFlatPoleDrift`). -/
def WeakBckwdsDevCurvFlatPoleDriftStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → ∃ η ρ B₀ : ℝ, 0 < η ∧
  ∀ (X : ClosedUnitRicciSource.{u} E), Icc X.kernelStart X.time ⊆ X.domain.regular →
  ∀ (t s₀ : ℝ) (q : X.data.M), X.kernelStart ≤ s₀ → s₀ ≤ t → t ≤ X.time →
    X.time - 131 ≤ s₀ → WeakBckwdsDevCurvFlatAt X t q η ρ →
    (∫ w, weakBckwdsDevDist X s₀ q w
      ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel t q s₀)) ≤ B₀

variable (E) in
/-- **Child (OA-C): a small flat chart at every off-axis row point** (Bamler III, Claim
`Cl_x_pp_no_expansion`, l.7240–7277; Bamler II Thm 9.31). For a row-maximal cone limit `L`,
every `C_y`, `δ ∈ (0, 1]` and `r₀ > 0` there is `A₀` such that for every `D'`, eventually along
`L`, every row point `q` off-axis (with `A₀, D', C_y`) carries a chart `Φ : B(0, r₀) → M`,
`Φ 0 = q`, which for every `s ∈ [T - 131, t]` is `δ`-controlled for `g_s` with `|Rm|(g_s) ≤ δ`
on `Φ(B(0, r₀))`.

*Why true.* As (OA-G)'s docstring: by contradiction along a sub-subsequence, the rows
`𝔽`-converge on `[-131, -1]` (relative to `Tₖ`) to the static split cone, `qₖ → q∞`, and the
off-axis moment bounds place `q∞` at cone radius `≥ √((A₀ - C)² - (2 C_y + C)²)`, so a
neighbourhood of `q∞` is flat, static and regular; smooth convergence on it, uniform on the
slab, gives the charts (`Ψₖ = ψₖ ∘ exp_{wₖ}`). This is the chart half of (FP)
`WeakBckwdsDevStaticConeFarPointLimitStatement` at `s₀ = t`, `z = q`, except that (FP) asks
`|yⱼ(t, q)| ≤ C` while (OA-C) has a pole `(p, T')` with `|y(T', p)| ≤ C_y` and `W₁` distance
`≤ C_y` (the "y-offset", as (CB-y) for (E12)). No ball-containment clause is needed: (SC-P)
does that. *Size:* (OA-y) `|yⱼ(t, q)| ≤ C(C_y)` eventually at off-axis `q` (100–180) +
sub-subsequence glue over (FP) as in J581's `weakBckwdsDevFarCentreEarlyChart_of_children`
(60–90).

*Refute note.* Static flat rows `ℝⁿ`: `Φ = q + ·`, `Rm ≡ 0`, exact control. The range
`δ ≤ 1` is needed (for `δ ≥ 2` an isometric chart is not `δ`-controlled). -/
def WeakBckwdsDevOffAxisEarlyChartStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ Cy δ r₀ : ℝ, 0 < δ → δ ≤ 1 → 0 < r₀ → ∃ A₀ : ℝ, ∀ D' : ℝ, ∀ᶠ k in atTop,
    ∀ q : (X (L.subsequence k)).data.M,
      WeakBckwdsDevOffAxisAt (X (L.subsequence k)) (y (L.subsequence k))
        (t (L.subsequence k)) A₀ D' Cy q →
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E (X (L.subsequence k)).data.M) ∞,
        Φ.source = Metric.ball 0 r₀ ∧
        Φ 0 = (q : ModelChanged E (X (L.subsequence k)).data.M) ∧
        ∀ s ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
          WideSlabChartControlled (X (L.subsequence k)) s δ Φ ∧
          ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r₀,
            Real.sqrt (normSq0S ((X (L.subsequence k)).data.S.base.metric s) (Φ v) 4
              ((X (L.subsequence k)).data.S.base.rm04 s (Φ v))) ≤ δ

/-! ## (OA-G) ⇒ (OA-G′) -/

/-- **Sanity: (OA-G) ⇒ (OA-G′).** Project to the curvature half. -/
theorem weakBckwdsDevOffAxisCurvFlat_of_almostFlat
    (hG : WeakBckwdsDevOffAxisAlmostFlatStatement.{u} E) :
    WeakBckwdsDevOffAxisCurvFlatStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy η ρ hη
  obtain ⟨A₀, hA⟩ := hG n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy η ρ hη
  exact ⟨A₀, fun D' => (hA D').mono fun _ hk q hq => (hk q hq).curvFlat⟩

/-! ## (OA-H′), proved -/

/-- **(OA-H′) is proved** with `η = 1`, `ρ = 2 e^{262 n²}`, `B₀ = 12 L(n)`: J575's proof of
(OA-H) (`weakBckwdsDevAlmostFlatPoleDrift`), which reads only the curvature half. -/
theorem weakBckwdsDevCurvFlatPoleDrift :
    WeakBckwdsDevCurvFlatPoleDriftStatement.{u} E := by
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
    exact hflat s ⟨h131.trans hs.1, hs.2⟩ y (ENNReal.toReal_lt_of_lt_ofReal hy)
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

/-! ## (PD) and (PD-b) over (OA-G′) alone -/

/-- **Shared (OA-PD) over (OA-G′) alone.** Take `η, ρ, B₀` from (OA-H′) and `A₀` from (OA-G′)
at `(C_y, η, ρ)`; eventually `Dᵢ ≥ 131`, so `kernelStart ≤ T - 131 ≤ s₀`. -/
theorem weakBckwdsDevOffAxisPoleDrift_of_curvFlat
    (hG : WeakBckwdsDevOffAxisCurvFlatStatement.{u} E) :
    WeakBckwdsDevOffAxisPoleDriftStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  obtain ⟨η, ρ, B₀, hη, hH'⟩ := weakBckwdsDevCurvFlatPoleDrift (E := E) n hdim
  obtain ⟨A₀, hG'⟩ := hG n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy η ρ hη
  refine ⟨B₀, A₀, fun D' => ?_⟩
  filter_upwards [hG' D',
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop 131)]
    with k hk hwin s₀ hs₀ q hq
  have has : (X (L.subsequence k)).kernelStart ≤ s₀ := by
    linarith [hrows.kernel_start (L.subsequence k), hs₀.1]
  exact hH' (X (L.subsequence k)) (hrows.regular _) (t (L.subsequence k)) s₀ q has hs₀.2
    (by linarith [(ht (L.subsequence k)).1]) hs₀.1 (hk q hq)

/-- **(PD) over (OA-G′) alone.** -/
theorem weakBckwdsDevStaticConeFarPoleDrift_of_curvFlat
    (hG : WeakBckwdsDevOffAxisCurvFlatStatement.{u} E) :
    WeakBckwdsDevStaticConeFarPoleDriftStatement.{u} E :=
  weakBckwdsDevStaticConeFarPoleDrift_of_offAxis (weakBckwdsDevOffAxisPoleDrift_of_curvFlat hG)

/-- **(PD-b) over (OA-G′) alone.** -/
theorem weakBckwdsDevStaticConeBasePoleDrift_of_curvFlat
    (hG : WeakBckwdsDevOffAxisCurvFlatStatement.{u} E) :
    WeakBckwdsDevStaticConeBasePoleDriftStatement.{u} E :=
  weakBckwdsDevStaticConeBasePoleDrift_of_offAxis (weakBckwdsDevOffAxisPoleDrift_of_curvFlat hG)

/-! ## (OA-G′) over (OA-C) and the proved pseudolocality (SC-P) -/

/-- **(OA-G′) over (OA-C).** (SC-P) at `(η, max ρ 1)` asks for an `η₀`-controlled flat chart of
radius `r₀`; (OA-C) at `(δ, λ r₀)` (`λ, δ` from `exists_wideSlabRescaleParams'`) gives a
`δ`-chart at `q`, rescaled by `λ` (`wideSlabChartRescale'`) it is `η₀`-controlled with
`|Rm| ≤ δ ≤ η₀`; (SC-P) at `t₀ = t`, `s = s'` gives `|Rm|_{g_s} ≤ η` on `B_{g_s}(q, ρ)`. -/
theorem weakBckwdsDevOffAxisCurvFlat_of_earlyChart
    (hC : WeakBckwdsDevOffAxisEarlyChartStatement.{u} E) :
    WeakBckwdsDevOffAxisCurvFlatStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy η ρ hη
  obtain ⟨r₀, η₀, hr₀, hη₀, hP⟩ :=
    weakBckwdsDevPseudolocalFlatBall (E := E) η hη (max ρ 1) (by positivity)
  obtain ⟨lam, δ, hlam, hδ, hδ1, hδη, hblo, hbhi⟩ := exists_wideSlabRescaleParams' hη₀
  obtain ⟨A₀, hA⟩ :=
    hC n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy δ (lam * r₀) hδ hδ1 (mul_pos hlam hr₀)
  refine ⟨A₀, fun D' => ?_⟩
  filter_upwards [hA D',
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop 131)]
    with k hk hwin q hq
  obtain ⟨Ψ, hsrc, h0, hctl⟩ := hk q hq
  obtain ⟨Φ, hΦsrc, hΦ, hband⟩ := wideSlabChartRescale' (X (L.subsequence k))
    (Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)))
    lam r₀ δ hlam Ψ hsrc fun s hs => (hctl s hs).1
  have hts := ht (L.subsequence k)
  have hreg : Icc ((X (L.subsequence k)).time - 131) (X (L.subsequence k)).time ⊆
      (X (L.subsequence k)).domain.regular := fun s hs =>
    hrows.regular _ ⟨by linarith [hrows.kernel_start (L.subsequence k), hs.1], hs.2⟩
  have hchart : ∀ s ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
      WideSlabChartControlled (X (L.subsequence k)) s η₀ Φ ∧
      ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r₀,
        Real.sqrt (normSq0S ((X (L.subsequence k)).data.S.base.metric s) (Φ v) 4
          ((X (L.subsequence k)).data.S.base.rm04 s (Φ v))) ≤ η₀ := by
    intro s hs
    refine ⟨fun w hw v => ?_, fun v hv => ?_⟩
    · obtain ⟨h1, h2⟩ := hband s hs w hw v
      have hv : 0 ≤ ‖v‖ ^ 2 := by positivity
      exact ⟨(mul_le_mul_of_nonneg_right hblo hv).trans h1,
        h2.trans (mul_le_mul_of_nonneg_right hbhi hv)⟩
    · have hlv : lam • v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (lam * r₀) := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hlam.le]
        exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hv) hlam
      rw [hΦ]
      exact ((hctl s hs).2 _ hlv).trans hδη
  have hcurv := hP (X (L.subsequence k)) hreg (t (L.subsequence k))
    ⟨by linarith [hts.2], by linarith [hts.1]⟩ q Φ hΦsrc (by rw [hΦ, smul_zero, h0]) hchart
  intro s hs w hw
  have hs' : s ∈ Icc ((X (L.subsequence k)).time - 131) (X (L.subsequence k)).time :=
    ⟨hs.1, by linarith [hs.2, hts.1]⟩
  exact hcurv s hs' s hs' w (hw.trans_le (le_max_left _ _))

/-- **(PD) over (OA-C) alone.** -/
theorem weakBckwdsDevStaticConeFarPoleDrift_of_earlyChart
    (hC : WeakBckwdsDevOffAxisEarlyChartStatement.{u} E) :
    WeakBckwdsDevStaticConeFarPoleDriftStatement.{u} E :=
  weakBckwdsDevStaticConeFarPoleDrift_of_curvFlat (weakBckwdsDevOffAxisCurvFlat_of_earlyChart hC)

/-- **(PD-b) over (OA-C) alone.** -/
theorem weakBckwdsDevStaticConeBasePoleDrift_of_earlyChart
    (hC : WeakBckwdsDevOffAxisEarlyChartStatement.{u} E) :
    WeakBckwdsDevStaticConeBasePoleDriftStatement.{u} E :=
  weakBckwdsDevStaticConeBasePoleDrift_of_curvFlat (weakBckwdsDevOffAxisCurvFlat_of_earlyChart hC)

end RicciFlow.Bamler.Structure
