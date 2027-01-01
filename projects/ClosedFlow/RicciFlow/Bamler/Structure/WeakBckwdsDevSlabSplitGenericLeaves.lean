/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabSplitParabolicLeaves
import RicciFlow.Geometry.Flow.RicciFlow.HeatGradientCompactBall

/-! # The three generic leaves of (Q2a-bd): (GR-chain), (GR-gen) and (MV-gen)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: proof of `Lem_weak_bckwds_pseudo`,
l.7186–7199. The leaves are stated in `WeakBckwdsDevSlabSplitParabolicLeaves.lean` (J708).

* (GR-chain) `ChartGradientChainBoundStatement`: PROVED (`chartGradientChainBound`), by the chain
  rule for `mvfderiv`, `inner_gradientFun` and Cauchy–Schwarz for `g`.
* (GR-gen) `HeatLocalGradientStatement` over one generic child (GR-gen-lim, open)
  `HeatGradNormSqLeftLimitStatement` (left continuity in time of `|∇u|²_{g(s)}(z)` at the top
  time of a closed window). The library estimate `heat_gradNormSq_le_of_compactBall` needs the
  two-sided heat equation (`IsHeatOn`) on a neighbourhood of its whole window, while the leaf has
  the equation only within `[t₀ - ρ², t₀]`. So it is applied at times `q < t₀` close to `t₀` at
  scale `ρ / 2` (window inside `(t₀ - ρ², t₀)`), and the bound passes to `q = t₀` by (GR-gen-lim).
  Glue `heatLocalGradient_of_leftLimit` (PROVED), `C = 4 C(n, 1)`.
* (MV-gen) `HeatKernelLocalMeanValueStatement` over one generic child (MV-vol):
  - (MV-vol) `HeatLocalMeanValueVolumeStatement` (open): the mean value inequality for `u²` in
    the volume form `u(x₀, t₀)² |B_q(x₀, r)| ≤ C(n) B` when `∫_{B_q(x₀, 2r)} u(s)² dg_s ≤ B` on
    the window (`geometric_local_mean_value` for the subsolution `u²`).
  - (MV-kfl) `ConjugateKernelFloorBallL2Statement`: a floor `K ≥ c₀` of the conjugate kernel on
    a set `B` gives `c₀ ∫_B f² dg_s ≤ ∫ f² dν_s`. PROVED (`conjugateKernelFloorBallL2`).
  - Glue `heatKernelLocalMeanValue_of_children` (PROVED), `C = max C(n) 0`;
    `heatKernelLocalMeanValue_of_volume`: (MV-gen) over (MV-vol) alone.

Guard: generic statements only (one closed Ricci flow, no limit). No `hstar`,
`NashRowOriginalRadius*`, `hessTensorAt`, (g) statement, SC, SC-a, FX, WC1, WC2, PW-*, K′, D, D-K,
K1, K1-a, `LemWeakBckwdsPseudo` or `CurvBall` lemma, the Box 2.16 bridge transport module, hDevWA,
spine box, `d_s|ℛ = d_g`, single-circle link or time-shift invariance is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.HeatGradient
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## (GR-chain) -/

/-- **(GR-chain) PROVED.** `d(f ∘ F)(v) w = df(dF(v) w) = g(∇f, dF(v) w)` and Cauchy–Schwarz. -/
theorem chartGradientChainBound : ChartGradientChainBoundStatement.{u} E := by
  intro M _ _ _ g m f F v Λ hΛ hf hF hbd
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hΛ (Real.sqrt_nonneg _)) fun w => ?_
  set W := mfderiv (𝓡 m) 𝓘(ℝ, E) F v w with hWdef
  have hchain : fderiv ℝ (fun w => f (F w)) v w =
      g.inner (F v) (gradientFun g f (F v)) W := by
    rw [inner_gradientFun]
    have h := mvfderiv_comp_apply v hf hF w
    simp only [mvfderiv_eq_fderiv, Function.comp_def] at h
    exact h
  have hW : Real.sqrt (g.inner (F v) W W) ≤ Λ * ‖w‖ := by
    rw [← Real.sqrt_sq (mul_nonneg hΛ (norm_nonneg w)), mul_pow]
    exact Real.sqrt_le_sqrt (hbd w)
  rw [Real.norm_eq_abs, hchain]
  calc |g.inner (F v) (gradientFun g f (F v)) W|
      ≤ Real.sqrt (gradNormSq g f (F v)) * Real.sqrt (g.inner (F v) W W) :=
        Geometry.Riemannian.abs_inner_le_sqrt_mul_sqrt g (F v) _ _
    _ ≤ Real.sqrt (gradNormSq g f (F v)) * (Λ * ‖w‖) :=
        mul_le_mul_of_nonneg_left hW (Real.sqrt_nonneg _)
    _ = Λ * Real.sqrt (gradNormSq g f (F v)) * ‖w‖ := by ring

/-! ## (GR-gen) -/

variable (E) in
/-- **(GR-gen-lim) Left continuity of the squared gradient at the top time** (generic). For a
row `X`, a closed window `[a, b] ⊆ X.domain.regular` (`a < b`) and `u` jointly smooth on
`[a, b] × M`, the map `s ↦ |∇u(s)|²_{g(s)}(z)` is continuous within `[a, b]` at `b`.

*Why true.* In a chart at `z` the squared gradient is `Σ g^{ij}(s) ∂ᵢu(s) ∂ⱼu(s)`. The inverse Gram
matrix of `g(s)` at `z` is continuous in `s` on the regular times (smooth Ricci flow,
`continuous_family_inner_gradientFun` pattern), and the spatial partial derivatives of `u` at
`(s, z)` are restrictions of the derivative within `[a, b] × M` of the jointly smooth `u`
(`[a, b] × E` has unique derivatives since `a < b`), which is continuous on `[a, b] × M`
(`ContDiffOn.continuousOn_fderivWithin`). Size: 80–150. -/
def HeatGradNormSqLeftLimitStatement : Prop :=
  ∀ (X : ClosedUnitRicciSource.{u} E) (u : ℝ → X.data.M → ℝ) (a b : ℝ), a < b →
    Icc a b ⊆ X.domain.regular →
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Icc a b ×ˢ univ) →
    ∀ z : X.data.M,
      ContinuousWithinAt (fun s => gradNormSq (X.data.S.base.metric s) (u s) z) (Icc a b) b

/-- A function jointly smooth on `[a, b] × M` with `∂ₜu = Δu` within `[a, b]` is a heat solution
on the closed interval (regular times `(a, b)`). -/
private theorem isHeatOn_closed_of_hasDerivWithinAt {D : RealTimeInterval}
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) {a b : ℝ} (hab : a < b) {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Icc a b ×ˢ univ))
    (hdu : ∀ s ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s' => u s' x)
      (sliceLaplacian S.base.metric s (u s) x) (Icc a b) s) :
    IsHeatOn (RealTimeInterval.closed a b hab.le) (flowG S) u where
  jointSmooth := hu.mono (prod_mono Ioo_subset_Icc_self subset_rfl)
  jointCont := hu.continuousOn
  sliceSmooth _ ht :=
    hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨ht, mem_univ y⟩)
  equation t ht x := by
    have ht' : t ∈ Ioo a b := ht
    have h := (hdu t (Ioo_subset_Icc_self ht') x).hasDerivAt (Icc_mem_nhds ht'.1 ht'.2)
    refine h.congr_deriv ?_
    simp only [zero_mul, add_zero]
    rfl

/-- **(GR-gen) over (GR-gen-lim).** For `q ∈ [t₀ - ρ²/2, t₀)` the compact-ball estimate at scale
`ρ/2` with `H₁ = 1` gives `ρ² |∇u|²(z, q) ≤ 4 C(n, 1) A²`; let `q → t₀⁻`. -/
theorem heatLocalGradient_of_leftLimit (hlim : HeatGradNormSqLeftLimitStatement.{u} E) :
    HeatLocalGradientStatement.{u} E := by
  intro hn
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  refine ⟨4 * compactBallConst (Module.finrank ℝ E) 1, ?_⟩
  intro X u z t₀ ρ A hρ hreg hu hdu hball
  obtain ⟨hθ0, hθ1, -⟩ := compactBallTheta_spec (Module.finrank ℝ E) (H₁ := 1) zero_le_one
  set θ := compactBallTheta (Module.finrank ℝ E) 1 with hθ
  set ρ' := ρ / 2 with hρ'
  have hρ'0 : 0 < ρ' := by positivity
  have hρ'ρ : ρ' ≤ ρ := by linarith
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have ht₀ : t₀ ∈ Icc (t₀ - ρ ^ 2) t₀ := ⟨by linarith, le_rfl⟩
  have hA : 0 ≤ A := (abs_nonneg _).trans (hball t₀ ht₀ t₀ ht₀ z (by
    change riemannianEDistOf _ z z ≤ ENNReal.ofReal ρ
    rw [riemannianEDistOf_self]
    exact bot_le)).2.2
  have hheat := isHeatOn_closed_of_hasDerivWithinAt X.data.S
    (show t₀ - ρ ^ 2 < t₀ by linarith) hu hdu
  have hint : ∀ q ∈ Ico (t₀ - ρ ^ 2 / 2) t₀,
      ρ ^ 2 * gradNormSq (X.data.S.base.metric q) (u q) z ≤
        4 * compactBallConst (Module.finrank ℝ E) 1 * A ^ 2 := by
    intro q hq
    have hθρ : θ * ρ' ^ 2 ≤ ρ ^ 2 / 4 := by
      have : θ * ρ' ^ 2 ≤ ρ' ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hθ1
      rw [hρ'] at this ⊢
      linarith
    have hθρ0 : 0 ≤ θ * ρ' ^ 2 := by positivity
    have hwin : Icc (q - θ * ρ' ^ 2) q ⊆ Ioo (t₀ - ρ ^ 2) t₀ := fun s hs =>
      ⟨by linarith [hs.1, hq.1], lt_of_le_of_lt hs.2 hq.2⟩
    have hwin' : Icc (q - θ * ρ' ^ 2) q ⊆ Icc (t₀ - ρ ^ 2) t₀ :=
      hwin.trans Ioo_subset_Icc_self
    have hs' : q - θ * ρ' ^ 2 ∈ Icc (t₀ - ρ ^ 2) t₀ := hwin' ⟨le_rfl, by linarith⟩
    have hsub : riemannianClosedBallOf (X.data.S.base.metric (q - θ * ρ' ^ 2)) z ρ' ⊆
        riemannianClosedBallOf (X.data.S.base.metric (q - θ * ρ' ^ 2)) z ρ :=
      riemannianClosedBallOf_mono _ _ hρ'ρ
    have hinv2 : (ρ ^ 2)⁻¹ ≤ (ρ' ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ hρ'0.le hρ'ρ 2)
    have hinv3 : (ρ ^ 3)⁻¹ ≤ 1 / ρ' ^ 3 := by
      rw [one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hρ'0.le hρ'ρ 3)
    have h := heat_gradNormSq_le_of_compactBall X.data.isSolution hρ'0 zero_le_one
      (hwin'.trans hreg) z
      ((Geometry.Metric.isClosed_riemannianClosedBallOf _ z ρ').isCompact)
      (fun s hs y hy => (hball s (hwin' hs) _ hs' y (hsub hy)).1.trans hinv2)
      (fun s hs y hy => (hball s (hwin' hs) _ hs' y (hsub hy)).2.1.trans hinv3)
      hheat hwin hA (fun s hs y hy => (hball s (hwin' hs) _ hs' y (hsub hy)).2.2)
    have he : ρ ^ 2 * gradNormSq (X.data.S.base.metric q) (u q) z =
        4 * (ρ' ^ 2 * gradNormSq (X.data.S.base.metric q) (u q) z) := by
      rw [hρ']; ring
    rw [he, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have hc : ContinuousWithinAt (fun s => gradNormSq (X.data.S.base.metric s) (u s) z)
      (Ico (t₀ - ρ ^ 2 / 2) t₀) t₀ :=
    (hlim X u (t₀ - ρ ^ 2) t₀ (by linarith) hreg hu z).mono
      (Ico_subset_Icc_self.trans (Icc_subset_Icc_left (by linarith)))
  have hne : (𝓝[Ico (t₀ - ρ ^ 2 / 2) t₀] t₀).NeBot := right_nhdsWithin_Ico_neBot (by linarith)
  exact le_of_tendsto (hc.const_mul (ρ ^ 2)) (eventually_nhdsWithin_of_forall hint)

/-! ## (MV-gen) -/

variable (E) in
/-- **(MV-vol) The local mean value inequality for `u²` in volume form** (generic). There is
`C = C(n)` such that for every row `X`, every heat solution `u` on `[t₀ - 4r², t₀]` (regular
times), with `q = g(t₀ - 4r²)`, `|Rm| ≤ r⁻²` on `B̄_q(x₀, 4r) × [t₀ - 4r², t₀]` and
`∫_{B_q(x₀, 2r)} u(s)² dg_s ≤ B` for `s ∈ [t₀ - 4r², t₀]`, in dimension `n ≥ 2`:
`u(x₀, t₀)² |B_q(x₀, r)|_q ≤ C B`.

*Why true.* `u²` is jointly smooth with `∂_t u² - Δ u² = -2|∇u|² ≤ 0` on `(t₀ - 4r², t₀)`. Apply
`RicciFlow.Analysis.Parabolic.CompactBall.geometric_local_mean_value` to `u²` with `b = t₀`,
`H₀ = r²`, `v = Q = 0`: `B̄_q(x₀, 4r)` is compact (closed manifold); `Ric_q ≥ -c(n) r⁻²` on
`B_q(x₀, 4r)` (`κ H₀ = c(n)`); pointwise on `B_q(x₀, 2r)`, `|∂_t g| = 2|Ric| ≤ 2c(n) r⁻²` over
time `4r²` gives `Λ = e^{8 c(n)}`; `|½ tr ∂_t g| = |R| ≤ c(n) r⁻²` (`θ H₀ = c(n)`). The result is
`u(x₀, t₀)² ≤ C'(n) / (r² |B_q(x₀, r)|) ∫_{t₀-4r²}^{t₀} ∫_{B_q(x₀, 2r)} u² dg_s ds ≤
4 C'(n) B / |B_q(x₀, r)|` (inner integrals finite: `u(s)` is continuous on the closed manifold).
`C = 4 C'(n)`. Size: 120–180. -/
def HeatLocalMeanValueVolumeStatement : Prop :=
  2 ≤ Module.finrank ℝ E → ∃ C : ℝ, ∀ (X : ClosedUnitRicciSource.{u} E)
    (u : ℝ → X.data.M → ℝ) (x₀ : X.data.M) (t₀ r B : ℝ), 0 < r →
    Icc (t₀ - 4 * r ^ 2) t₀ ⊆ X.domain.regular →
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Icc (t₀ - 4 * r ^ 2) t₀ ×ˢ univ) →
    (∀ s ∈ Icc (t₀ - 4 * r ^ 2) t₀, ∀ x,
      HasDerivWithinAt (fun s => u s x) (sliceLaplacian X.data.S.base.metric s (u s) x)
        (Icc (t₀ - 4 * r ^ 2) t₀) s) →
    (∀ s ∈ Icc (t₀ - 4 * r ^ 2) t₀,
      ∀ z ∈ riemannianClosedBallOf (X.data.S.base.metric (t₀ - 4 * r ^ 2)) x₀ (4 * r),
        curvDerivNorm 0 (X.data.S.base.metric s) z ≤ (r ^ 2)⁻¹) →
    (∀ s ∈ Icc (t₀ - 4 * r ^ 2) t₀,
      ∫ z in riemannianBallOf (X.data.S.base.metric (t₀ - 4 * r ^ 2)) x₀ (2 * r), u s z ^ 2
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M (X.data.S.base.metric s) ≤ B) →
    u t₀ x₀ ^ 2 *
        (riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M (X.data.S.base.metric (t₀ - 4 * r ^ 2))).real
          (riemannianBallOf (X.data.S.base.metric (t₀ - 4 * r ^ 2)) x₀ r) ≤ C * B

variable (E) in
/-- **(MV-kfl) A conjugate kernel floor bounds the ball `L²` norm** (generic). For a row `X`,
`kernelStart ≤ s < time`, a continuous `f`, a measurable set `B` and `0 ≤ c₀ ≤ K(x₀, T; ·, s)` on
`B` (`x₀` the basepoint, `T` the row's time), `c₀ ∫_B f² dg_s ≤ ∫ f² dν_s`.

*Why true.* For `s < T`, `ν_s = (dg_s).withDensity (K⁺)` (`conjugateKernelMeasure_of_lt`), so
`ν_s ≥ c₀ (dg_s)|_B` as measures (`withDensity_apply` and `setLIntegral_mono`); `ν_s` is a
probability measure (`IsEvolvingHeatKernel.isProbabilityMeasure_conjugate`), `f²` is bounded and
continuous on the closed manifold, hence integrable for both; then `∫_B f² d(c₀ dg_s) ≤
∫_B f² dν_s ≤ ∫ f² dν_s` (`integral_mono_measure`, `setIntegral_le_integral`). Size: 40–70. -/
def ConjugateKernelFloorBallL2Statement : Prop :=
  ∀ (X : ClosedUnitRicciSource.{u} E) (f : X.data.M → ℝ) (s c₀ : ℝ) (B : Set X.data.M),
    X.kernelStart ≤ s → s < X.time → Continuous f → MeasurableSet B → 0 ≤ c₀ →
    (∀ z ∈ B, c₀ ≤ X.kernel X.data.basepoint X.time z s) →
    c₀ * ∫ z in B, f z ^ 2
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M (X.data.S.base.metric s) ≤
      ∫ z, f z ^ 2 ∂conjugateKernelMeasure X.data.S.base.metric X.kernel X.time
        X.data.basepoint s

/-- **(MV-kfl) PROVED.** `ν_s ≥ c₀ (dg_s)|_B` as measures, and `f²` is bounded, continuous and
nonnegative. -/
theorem conjugateKernelFloorBallL2 : ConjugateKernelFloorBallL2Statement.{u} E := by
  intro X f s c₀ B hks hst hf hB hc₀ hK
  set μ := riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M (X.data.S.base.metric s) with hμ
  set ν := conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint s
    with hνdef
  have hν : ν = μ.withDensity
      (fun y => ENNReal.ofReal (X.kernel X.data.basepoint X.time y s)) :=
    conjugateKernelMeasure_of_lt _ _ hst _
  have : IsProbabilityMeasure ν :=
    X.isKernel.isProbabilityMeasure_conjugate hks hst.le le_rfl _
  have hf2 : Continuous fun z => f z ^ 2 := hf.pow 2
  obtain ⟨Cb, hCb⟩ := isCompact_univ.exists_bound_of_continuousOn hf2.continuousOn
  have hint : Integrable (fun z => f z ^ 2) ν :=
    Integrable.of_bound hf2.aestronglyMeasurable Cb
      (Eventually.of_forall fun z => hCb z (mem_univ z))
  have h0 : ∀ ρ : Measure X.data.M, 0 ≤ᵐ[ρ] fun z => f z ^ 2 :=
    fun ρ => Eventually.of_forall fun z => sq_nonneg (f z)
  have hle : ENNReal.ofReal c₀ • μ.restrict B ≤ ν.restrict B := by
    refine Measure.le_iff.2 fun A hA => ?_
    rw [Measure.smul_apply, Measure.restrict_apply hA, Measure.restrict_apply hA, hν,
      withDensity_apply _ (hA.inter hB), smul_eq_mul, ← setLIntegral_const]
    exact setLIntegral_mono' (hA.inter hB) fun y hy => ENNReal.ofReal_le_ofReal (hK y hy.2)
  have h1 : c₀ * ∫ z in B, f z ^ 2 ∂μ =
      ∫ z, f z ^ 2 ∂(ENNReal.ofReal c₀ • μ.restrict B) := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal hc₀, smul_eq_mul]
  rw [h1]
  exact (integral_mono_measure hle (h0 _) hint.restrict).trans
    (setIntegral_le_integral hint (h0 _))

/-- **(MV-gen) over (MV-vol) and (MV-kfl).** On the window, (MV-kfl) on `B_q(x₀, 2r)` gives
`∫_{B_q(x₀, 2r)} u(s)² dg_s ≤ A / c₀`; (MV-vol) gives `u(x₀, t₀)² |B_q(x₀, r)| ≤ C A / c₀`, and
`|B_q(x₀, r)| ≥ V rⁿ`. -/
theorem heatKernelLocalMeanValue_of_children (hvol : HeatLocalMeanValueVolumeStatement.{u} E)
    (hkfl : ConjugateKernelFloorBallL2Statement.{u} E) :
    HeatKernelLocalMeanValueStatement.{u} E := by
  intro hn
  obtain ⟨C, hC⟩ := hvol hn
  refine ⟨max C 0, ?_⟩
  intro X u x₀ t₀ r V c₀ A hks htime hreg hu hdu hcyl hL2
  obtain ⟨hr, hV, hc₀, hcurv, hvolV, hfloor⟩ := hcyl
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  have ht₀ : t₀ ∈ Icc (t₀ - 4 * r ^ 2) t₀ := ⟨by linarith, le_rfl⟩
  have hball : ∀ s ∈ Icc (t₀ - 4 * r ^ 2) t₀,
      ∫ z in riemannianBallOf (X.data.S.base.metric (t₀ - 4 * r ^ 2)) x₀ (2 * r), u s z ^ 2
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M (X.data.S.base.metric s) ≤ A / c₀ := by
    intro s hs
    have hcont : Continuous (u s) :=
      (hu.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun y => ⟨hs, mem_univ y⟩)).continuous
    have hmeas : MeasurableSet
        (riemannianBallOf (X.data.S.base.metric (t₀ - 4 * r ^ 2)) x₀ (2 * r)) :=
      (isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist _ x₀)
        continuous_const).measurableSet
    have h := hkfl X (u s) s c₀ _ (hks.trans hs.1) (hs.2.trans_lt htime) hcont hmeas hc₀.le
      (fun z hz => hfloor s hs z hz)
    rw [le_div_iff₀ hc₀, mul_comm]
    exact h.trans (hL2 s hs)
  have hmain := hC X u x₀ t₀ r (A / c₀) hr hreg hu hdu hcurv hball
  have hA : 0 ≤ A := (integral_nonneg fun z => sq_nonneg (u t₀ z)).trans (hL2 t₀ ht₀)
  have hu2 : 0 ≤ u t₀ x₀ ^ 2 := sq_nonneg _
  rw [le_div_iff₀ (by positivity)]
  calc u t₀ x₀ ^ 2 * (c₀ * V * r ^ Module.finrank ℝ E)
      = c₀ * (u t₀ x₀ ^ 2 * (V * r ^ Module.finrank ℝ E)) := by ring
    _ ≤ c₀ * (u t₀ x₀ ^ 2 *
        (riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M (X.data.S.base.metric (t₀ - 4 * r ^ 2))).real
          (riemannianBallOf (X.data.S.base.metric (t₀ - 4 * r ^ 2)) x₀ r)) := by gcongr
    _ ≤ c₀ * (C * (A / c₀)) := by gcongr
    _ = C * A := by field_simp
    _ ≤ max C 0 * A := by gcongr; exact le_max_left _ _

/-- **(MV-gen) over (MV-vol) alone** ((MV-kfl) is `conjugateKernelFloorBallL2`). -/
theorem heatKernelLocalMeanValue_of_volume (hvol : HeatLocalMeanValueVolumeStatement.{u} E) :
    HeatKernelLocalMeanValueStatement.{u} E :=
  heatKernelLocalMeanValue_of_children hvol conjugateKernelFloorBallL2

end RicciFlow.Bamler.Structure
