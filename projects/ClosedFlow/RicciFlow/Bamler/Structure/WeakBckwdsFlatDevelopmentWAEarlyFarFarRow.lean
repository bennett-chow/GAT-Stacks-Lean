/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsFlatDevelopmentWAEarlyFarK1aSweep
import RicciFlow.Bamler.Structure.WeakBckwdsFlatDevelopmentWAEarlyFarKPloDK
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowGaussianCentreProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarPStarContainmentProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionFarEarlyChartProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarWorldlineCurvProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarSliceGradBoundProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeFarPoleSecondMomentProof
import RicciFlow.Analysis.Manifold.RiemannianLocalLipGradProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCaptureSingularRowProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCaptureProofFloor

/-! # (FarPot‴-s) and (FarCoord‴-s) PROVED (job J709)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`
(lines 7240–7298), with the far points `x'` far at `T - 133` (`Cl_x_p_i_existence` with
`t* = T - 133`, lines 7213–7238).

Targets: the two children of J690's (FarLim‴-s)
(`WeakBckwdsFlatDevelopmentWAEarlyFarK1aSweep.lean`):

* (FarPot‴-s) `WeakBckwdsDevNoExpansionFarPotentialLowerEarlyOfFlatBallStatement`, proved by
  `weakBckwdsDevNoExpansionFarPotentialLowerEarlyOfFlatBall`: ‴ copies of
  `weakBckwdsDevFarKernelMassBall_of_children` (with the proved (K1-b)
  `weakBckwdsDevFarPStarContainment`), `weakBckwdsDevNoExpansionFarKernelConcentration_of_children`
  (with the proved (K2) `weakBckwdsDevKernelMassBallBound`) and
  `weakBckwdsDevNoExpansionFarPotentialLower_of_children` (with the proved
  `weakBckwdsDevRowGaussianCentre`; far-ness at `t` from
  `weakBckwdsDev_eventually_far_of_earlyFar`).
* (FarCoord‴-s) `WeakBckwdsDevNoExpansionFarCoordBoundEarlyOfCentreChartStatement`, proved by
  `weakBckwdsDevNoExpansionFarCoordBoundEarlyOfCentreChart`: ‴ copies of
  `weakBckwdsDevNoExpansionFarEarlyChart_of_centreChart` (SC-E),
  `weakBckwdsDevFarWorldlineCurv_of_farEarlyChart` (WC-x′),
  `weakBckwdsDevNoExpansionFarKernelConcentration_of_worldlineCurv'`,
  `weakBckwdsDevNoExpansionFarCoordLocalLip_of_children` and
  `weakBckwdsDevNoExpansionFarCoordBound_of_children`, with the proved hypothesis-free leaves
  `weakBckwdsDevPseudolocalFlatBall`, `weakBckwdsDevCentre_mass_ball`,
  `weakBckwdsDevFarPStarContainment`, `weakBckwdsDevRowBallDistortion`,
  `weakBckwdsDevRowWorldlineKernelLocation_of_regularSlab`, `weakBckwdsDevFarSliceGradBound`,
  `riemannianLocalLipOfGradBound` and the closed second moment.

With J685's proved (KP-lo‴-s), (D-K‴-s), `weakBckwdsDevEarlyFarTerminalRewiring_of_curvCap`
closes (T‴) over (Curv‴-s) [J702] and (Cap‴-s) alone.

(Cap‴-s) `WeakBckwdsDevNoExpansionCaptureEarlyOfProducersStatement` is SPLIT here:
`weakBckwdsDevNoExpansionCaptureEarlyOfProducers_of_potential` proves it over the one open child
(CapP‴-s) `WeakBckwdsDevNoExpansionCapturePotentialEarlyOfProducersStatement` by ‴ copies of
`weakBckwdsDevNoExpansionCapture'_of_bounds` and `weakBckwdsDevNoExpansionCaptureBounds_of_curv`;
(CapP‴-s) needs the (PW-P‴) copy that J702's (Curv‴-s) split also needs. Hence
`weakBckwdsDevEarlyFarTerminalRewiring_of_curvCapPot`: (T‴) over (Curv‴-s) and (CapP‴-s).

Each copy only passes `x'` with its early far-ness through to the ‴ producer; the frozen
statements are unchanged. Nothing here uses hstar, `NashRow*`, `hessTensorAt`,
`Box216BridgeTransport`, hDevWA, a spine box, `d_s|ℛ = d_g`, a single-circle link or time-shift
invariance.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The ‴ statements -/

variable (E) in
/-- **(K1‴)** The frozen (K1) `WeakBckwdsDevFarKernelMassBallStatement`
(`WeakBckwdsDevFarKernelConcentrationProof.lean:73`) with `x'` far at `T - 133`. -/
def WeakBckwdsDevFarKernelMassBallEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ A₀ A' : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧
        ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ i in atTop, ∃ z : (X (L.subsequence i)).data.M,
      weakBckwdsDevDist (X (L.subsequence i)) (t (L.subsequence i))
          (x' (L.subsequence i)) z ≤ A' ∧
      1 / 2 < (conjugateKernelMeasure (X (L.subsequence i)).data.S.base.metric
          (X (L.subsequence i)).kernel (X (L.subsequence i)).time (x' (L.subsequence i))
          (t (L.subsequence i))).real
        {w | weakBckwdsDevDist (X (L.subsequence i)) (t (L.subsequence i)) z w < A'}

variable (E) in
/-- **(conc‴)** The frozen `WeakBckwdsDevNoExpansionFarKernelConcentrationStatement`
(`WeakBckwdsDevNoExpansionFarPotentialLowerProof.lean:76`) with `x'` far at `T - 133`. -/
def WeakBckwdsDevNoExpansionFarKernelConcentrationEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ A₀ C₁ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧
        ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ i in atTop, ∀ h : (X (L.subsequence i)).data.M → ℝ,
      (∀ a b, |h a - h b| ≤
        weakBckwdsDevDist (X (L.subsequence i)) (t (L.subsequence i)) a b) →
      ∫ z, h z ∂(conjugateKernelMeasure (X (L.subsequence i)).data.S.base.metric
          (X (L.subsequence i)).kernel (X (L.subsequence i)).time (x' (L.subsequence i))
          (t (L.subsequence i))) ≤ h (x' (L.subsequence i)) + C₁

/-! ## (FarPot‴-s) -/

/-- **(K1‴) over (K1-a‴).** Copy of `weakBckwdsDevFarKernelMassBall_of_children` with the
proved (K1-b) `weakBckwdsDevFarPStarContainment`. -/
theorem weakBckwdsDevFarKernelMassBallEarly_of_flatBallEarly
    (ha : WeakBckwdsDevFarKernelFlatBallEarlyStatement.{u} E) :
    WeakBckwdsDevFarKernelMassBallEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have hn : 0 < Module.finrank ℝ E := by rw [hdim]; omega
  obtain ⟨A'₀, hB⟩ := weakBckwdsDevFarPStarContainment (E := E) hn
  obtain ⟨A'₁, hA⟩ := ha n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have h0 : A'₀ ≤ max (max A'₀ A'₁) 1 := (le_max_left _ _).trans (le_max_left _ _)
  have h1 : A'₁ ≤ max (max A'₀ A'₁) 1 := (le_max_right _ _).trans (le_max_left _ _)
  have hpos : (1 : ℝ) ≤ max (max A'₀ A'₁) 1 := le_max_right _ _
  obtain ⟨A₀, hC⟩ := hA _ h1
  have hσ : Tendsto L.subsequence atTop atTop := L.strictMono.tendsto_atTop
  refine ⟨A₀, max (max A'₀ A'₁) 1, fun A hAA R x' hx' => ?_⟩
  filter_upwards [hC A hAA R x' hx', hσ.eventually (hrows.eventually_slice ht)] with i hi hsl
  obtain ⟨z, hm, hcurv⟩ := hi
  have hd := hB _ h0 (X (L.subsequence i)) (hrows.regular _) (t (L.subsequence i)) hsl.1
    (ht _) (x' (L.subsequence i)) z hcurv hm
  refine ⟨z, by linarith, ?_⟩
  have := (X (L.subsequence i)).isKernel.isProbabilityMeasure_conjugate hsl.1
    (by linarith [(ht (L.subsequence i)).1]) le_rfl (x' (L.subsequence i))
  have hsub : {w | weakBckwdsDevDist (X (L.subsequence i)) (t (L.subsequence i)) z w <
      max (max A'₀ A'₁) 1 / 4} ⊆ {w | weakBckwdsDevDist (X (L.subsequence i))
        (t (L.subsequence i)) z w < max (max A'₀ A'₁) 1} := fun w hw => by
    simp only [mem_ofPred_eq] at hw ⊢
    linarith
  have hle := measureReal_mono (μ := conjugateKernelMeasure
    (X (L.subsequence i)).data.S.base.metric (X (L.subsequence i)).kernel
    (X (L.subsequence i)).time (x' (L.subsequence i)) (t (L.subsequence i))) hsub
  linarith

/-- **(conc‴) over (K1‴).** Copy of `weakBckwdsDevNoExpansionFarKernelConcentration_of_children`
with the proved (K2) `weakBckwdsDevKernelMassBallBound`; `C₁ = 2A' + 3√(2H_n)`. -/
theorem weakBckwdsDevNoExpansionFarKernelConcentrationEarly_of_massBallEarly
    (hK1 : WeakBckwdsDevFarKernelMassBallEarlyStatement.{u} E) :
    WeakBckwdsDevNoExpansionFarKernelConcentrationEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have hn : 0 < Module.finrank ℝ E := by rw [hdim]; omega
  obtain ⟨A₀, A', hC⟩ := hK1 n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have hσ : Tendsto L.subsequence atTop atTop := L.strictMono.tendsto_atTop
  refine ⟨A₀, 2 * A' + 3 * Real.sqrt (Hn (Module.finrank ℝ E) * 2),
    fun A hA R x' hx' => ?_⟩
  filter_upwards [hC A hA R x' hx', hσ.eventually (hrows.eventually_slice ht)] with i hi hsl
  obtain ⟨z, hz, hm⟩ := hi
  intro h hh
  have hτ := ht (L.subsequence i)
  have hb := weakBckwdsDevKernelMassBallBound (X (L.subsequence i)) hn (hrows.regular _)
    (t (L.subsequence i)) hsl.1 (by linarith [hτ.1]) (x' (L.subsequence i)) z A' hm h hh
  have hq : Real.sqrt (Hn (Module.finrank ℝ E) * ((X (L.subsequence i)).time -
      t (L.subsequence i))) ≤ Real.sqrt (Hn (Module.finrank ℝ E) * 2) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hτ.2 (Hn_pos _).le)
  linarith

/-- **(FarPot‴) over (conc‴).** Copy of `weakBckwdsDevNoExpansionFarPotentialLower_of_children`
with the proved `weakBckwdsDevRowGaussianCentre`; the far witness at `t` comes from the early
far-ness by `weakBckwdsDev_eventually_far_of_earlyFar`. -/
theorem weakBckwdsDevNoExpansionFarPotentialLowerEarly_of_concentrationEarly
    (hconc : WeakBckwdsDevNoExpansionFarKernelConcentrationEarlyStatement.{u} E) :
    WeakBckwdsDevNoExpansionFarPotentialLowerEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₀, C₁, hC⟩ := hconc n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨C₂, hC₂, hG⟩ := weakBckwdsDevRowGaussianCentre (E := E) n hdim h2n Y X D ε y U ψ
    hrows t ht
  have hσ : Tendsto L.subsequence atTop atTop := L.strictMono.tendsto_atTop
  refine ⟨max (max A₀ (C₁ + C₂)) C₂, 1 / C₂, one_div_pos.mpr hC₂, fun A hA R x' hx' => ?_⟩
  have hA₀ : A₀ ≤ A := (le_max_left _ _).trans ((le_max_left _ _).trans hA)
  have hA₁ : C₁ + C₂ ≤ A := (le_max_right _ _).trans ((le_max_left _ _).trans hA)
  have hCC₂ : C₂ ≤ max (max A₀ (C₁ + C₂)) C₂ := le_max_right _ _
  have hCC₁ : C₁ + C₂ ≤ max (max A₀ (C₁ + C₂)) C₂ :=
    (le_max_right _ _).trans (le_max_left _ _)
  filter_upwards [hC A hA₀ R x' hx',
    hσ.eventually (weakBckwdsDev_eventually_far_of_earlyFar hrows ht hx'),
    hσ.eventually hG] with i hi hfar hgi
  obtain ⟨-, ⟨h, hLip, hAh⟩, -⟩ := hfar
  obtain ⟨c, hc, hpot⟩ := hgi
  have h1 := hi h hLip
  have h2 := hc h hLip
  have h3 := le_abs_self (h (x' (L.subsequence i)) - h c)
  have h4 := hLip (x' (L.subsequence i)) c
  have h5 := hpot (x' (L.subsequence i))
  set C := max (max A₀ (C₁ + C₂)) C₂ with hCdef
  set d := weakBckwdsDevDist (X (L.subsequence i)) (t (L.subsequence i))
    (x' (L.subsequence i)) c with hd
  have hAd : A - C ≤ d := by linarith
  have h0 : 0 ≤ A - C := by linarith
  have hsq : (A - C) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ h0 hAd 2
  have hκ : 1 / C₂ * (A - C) ^ 2 ≤ d ^ 2 / C₂ := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hsq hC₂.le
  linarith

/-- **(FarPot‴-s) PROVED.** -/
theorem weakBckwdsDevNoExpansionFarPotentialLowerEarlyOfFlatBall :
    WeakBckwdsDevNoExpansionFarPotentialLowerEarlyOfFlatBallStatement.{u} E := fun hK1a =>
  weakBckwdsDevNoExpansionFarPotentialLowerEarly_of_concentrationEarly
    (weakBckwdsDevNoExpansionFarKernelConcentrationEarly_of_massBallEarly
      (weakBckwdsDevFarKernelMassBallEarly_of_flatBallEarly hK1a))

/-! ## (FarCoord‴-s) -/

variable (E) in
/-- **(SC-E‴)** The frozen (SC-E) `WeakBckwdsDevNoExpansionFarEarlyChartStatement`
(`WeakBckwdsDevNoExpansionCurvBallSliceChartProof.lean:81`) with `x'` far at `T - 133`. -/
def WeakBckwdsDevNoExpansionFarEarlyChartEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ C₀ : ℝ, ∀ η₀ : ℝ, 0 < η₀ → ∀ r₁ : ℝ, 0 < r₁ →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧
        ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ i in atTop, ∃ (z' : (X (L.subsequence i)).data.M)
      (Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (ModelChanged E (X (L.subsequence i)).data.M) ∞),
      Φ.source = Metric.ball 0 r₁ ∧
      Φ 0 = (z' : ModelChanged E (X (L.subsequence i)).data.M) ∧
      (∀ s ∈ Icc ((X (L.subsequence i)).time - 131) (t (L.subsequence i)),
        WideSlabChartControlled (X (L.subsequence i)) s η₀ Φ ∧
        ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r₁,
          Real.sqrt (normSq0S ((X (L.subsequence i)).data.S.base.metric s) (Φ v) 4
            ((X (L.subsequence i)).data.S.base.rm04 s (Φ v))) ≤ η₀) ∧
      weakBckwdsDevDist (X (L.subsequence i)) (t (L.subsequence i)) z'
        (x' (L.subsequence i)) ≤ C₀

variable (E) in
/-- **(WC-x′‴)** The frozen (WC-x′) `WeakBckwdsDevFarWorldlineCurvStatement`
(`WeakBckwdsDevNoExpansionFarCoordBoundProof.lean:81`) with `x'` far at `T - 133`. -/
def WeakBckwdsDevFarWorldlineCurvEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ A₀ K : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧
        ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ i in atTop, ∀ σ ∈ Icc (t (L.subsequence i)) (X (L.subsequence i)).time,
      ∀ z : (X (L.subsequence i)).data.M,
        weakBckwdsDevDist (X (L.subsequence i)) (X (L.subsequence i)).time
          (x' (L.subsequence i)) z < 1 →
        Real.sqrt (normSq0S ((X (L.subsequence i)).data.S.base.metric σ) z 4
          ((X (L.subsequence i)).data.S.base.rm04 σ z)) ≤ K

variable (E) in
/-- **(lip‴)** The frozen (lip) `WeakBckwdsDevNoExpansionFarCoordLocalLipStatement`
(`WeakBckwdsDevNoExpansionFarCoordSplit.lean:106`) with `x'` far at `T - 133`. -/
def WeakBckwdsDevNoExpansionFarCoordLocalLipEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧
        ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ ρ : ℝ, ∀ᶠ i in atTop, ∀ (a : Fin (n - 2)) (w : (X (L.subsequence i)).data.M),
      weakBckwdsDevDist (X (L.subsequence i)) (t (L.subsequence i)) (x' (L.subsequence i)) w ≤
          ρ →
        |y (L.subsequence i) a (t (L.subsequence i)) w -
            y (L.subsequence i) a (t (L.subsequence i)) (x' (L.subsequence i))| ≤
          2 * weakBckwdsDevDist (X (L.subsequence i)) (t (L.subsequence i))
            (x' (L.subsequence i)) w

/-- **(SC-E‴) over (e12‴).** Copy of `weakBckwdsDevNoExpansionFarEarlyChart_of_centreChart`:
`C₀ = A'/2`; (SC-P), Chebyshev at the centre and (K1-b) give `d_{tᵢ}(z, x'ᵢ) < A'/2`. -/
theorem weakBckwdsDevNoExpansionFarEarlyChartEarly_of_centreChartEarly
    (hC : WeakBckwdsDevFarCentreEarlyChartEarlyStatement.{u} E) :
    WeakBckwdsDevNoExpansionFarEarlyChartEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ h t ht L hL
  have hn : 0 < Module.finrank ℝ E := by rw [hdim]; omega
  obtain ⟨A'₀, hB⟩ := weakBckwdsDevFarPStarContainment (E := E) hn
  set A' : ℝ := max A'₀ (160 * Hn (Module.finrank ℝ E) + 1) with hA'def
  have hA'₀ : A'₀ ≤ A' := le_max_left _ _
  have hA'H : 160 * Hn (Module.finrank ℝ E) + 1 ≤ A' := le_max_right _ _
  have hA'pos : 0 < A' := by linarith [Hn_pos (Module.finrank ℝ E)]
  refine ⟨A' / 2, fun η₀ hη₀ r₁ hr₁ => ?_⟩
  obtain ⟨rP, ηP, hrP, hηP, hP⟩ := weakBckwdsDevPseudolocalFlatBall (E := E) 1 one_pos A' hA'pos
  obtain ⟨A₁, hA₁⟩ := hC n hdim h2n Y X D ε y U ψ h t ht L hL η₀ hη₀ r₁ hr₁
  obtain ⟨A₂, hA₂⟩ := hC n hdim h2n Y X D ε y U ψ h t ht L hL ηP hηP rP hrP
  refine ⟨max A₁ A₂, fun A hA R x' hx' => ?_⟩
  have hσ : Tendsto L.subsequence atTop atTop := L.strictMono.tendsto_atTop
  filter_upwards [hA₁ A (le_trans (le_max_left _ _) hA) R x' hx',
    hA₂ A (le_trans (le_max_right _ _) hA) R x' hx',
    hσ.eventually (h.eventually_slice ht),
    hσ.eventually (h.window_tendsto.eventually_ge_atTop 131)] with i hi₁ hi₂ hsl hwin
  obtain ⟨z, hz⟩ := (X (L.subsequence i)).exists_isHnCenter_of_regular hn (h.regular _) hsl.1
    hsl.2 (x' (L.subsequence i))
  obtain ⟨Φ, hs, h0, hctl⟩ := hi₁ z hz
  obtain ⟨Φ₂, hs₂, h0₂, hctl₂⟩ := hi₂ z hz
  have hts := ht (L.subsequence i)
  have hreg : Icc ((X (L.subsequence i)).time - 131) (X (L.subsequence i)).time ⊆
      (X (L.subsequence i)).domain.regular := fun s hs' =>
    h.regular _ ⟨by linarith [h.kernel_start (L.subsequence i), hs'.1], hs'.2⟩
  have ht₀ : t (L.subsequence i) ∈
      Icc ((X (L.subsequence i)).time - 2) ((X (L.subsequence i)).time - 1) :=
    ⟨by linarith [hts.2], by linarith [hts.1]⟩
  have hcurv := hP (X (L.subsequence i)) hreg (t (L.subsequence i)) ht₀ z Φ₂ hs₂ h0₂ hctl₂
  have hcurv' : ∀ s' ∈ Icc (t (L.subsequence i)) (X (L.subsequence i)).time,
      ∀ w : (X (L.subsequence i)).data.M,
        weakBckwdsDevDist (X (L.subsequence i)) (t (L.subsequence i)) z w < A' →
        Real.sqrt (normSq0S ((X (L.subsequence i)).data.S.base.metric s') w 4
          ((X (L.subsequence i)).data.S.base.rm04 s' w)) ≤ 1 := fun s' hs' w hw =>
    hcurv s' ⟨by linarith [hs'.1, hts.2], hs'.2⟩ (t (L.subsequence i))
      ⟨by linarith [hts.2], by linarith [hts.1]⟩ w hw
  have hmass := weakBckwdsDevCentre_mass_ball (X (L.subsequence i)) hsl.1 hts.2 hA'H hz
  have hd := hB A' hA'₀ (X (L.subsequence i)) (h.regular _) (t (L.subsequence i)) hsl.1 hts
    (x' (L.subsequence i)) z hcurv' hmass
  refine ⟨z, Φ, hs, h0, hctl, ?_⟩
  rw [weakBckwdsDevDist_comm]
  exact hd.le

/-- **(WC-x′‴) over (SC-E‴).** Copy of `weakBckwdsDevFarWorldlineCurv_of_farEarlyChart`: (SC-P)
and the distance distortion (R-D) give `|Rm| ≤ κ` on `B_{Tᵢ}(x'ᵢ, 1) × [tᵢ, Tᵢ]`. -/
theorem weakBckwdsDevFarWorldlineCurvEarly_of_farEarlyChartEarly
    (hE : WeakBckwdsDevNoExpansionFarEarlyChartEarlyStatement.{u} E) :
    WeakBckwdsDevFarWorldlineCurvEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨κ, hκ, hRD⟩ := weakBckwdsDevRowBallDistortion (E := E)
  obtain ⟨C₀, hC₀⟩ := hE n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have hC0 : 0 ≤ max C₀ 0 := le_max_right _ _
  have hCC : C₀ ≤ max C₀ 0 := le_max_left _ _
  obtain ⟨r₀, η₀, hr₀, hη₀, hP⟩ :=
    weakBckwdsDevPseudolocalFlatBall (E := E) κ hκ (2 * max C₀ 0 + 3) (by linarith)
  obtain ⟨A₀, hA₀⟩ := hC₀ η₀ hη₀ r₀ hr₀
  refine ⟨A₀, κ, fun A hA R x' hx' => ?_⟩
  filter_upwards [hA₀ A hA R x' hx',
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop 131)]
    with i hi hwin σ hσ w hw
  obtain ⟨z', Φ, hsrc, h0, hctl, hdz⟩ := hi
  have hts := ht (L.subsequence i)
  have hks := hrows.kernel_start (L.subsequence i)
  have hreg : Icc ((X (L.subsequence i)).time - 131) (X (L.subsequence i)).time ⊆
      (X (L.subsequence i)).domain.regular := fun s hs =>
    hrows.regular _ ⟨by linarith [hs.1], hs.2⟩
  have ht₀ : t (L.subsequence i) ∈
      Icc ((X (L.subsequence i)).time - 2) ((X (L.subsequence i)).time - 1) :=
    ⟨by linarith [hts.2], by linarith [hts.1]⟩
  have hPk := hP (X (L.subsequence i)) hreg (t (L.subsequence i)) ht₀ z' Φ hsrc h0 hctl
  have hmin : min (t (L.subsequence i)) (X (L.subsequence i)).time = t (L.subsequence i) :=
    min_eq_left (by linarith [hts.1])
  have hmax : max (t (L.subsequence i)) (X (L.subsequence i)).time =
      (X (L.subsequence i)).time := max_eq_right (by linarith [hts.1])
  have hd1 : weakBckwdsDevDist (X (L.subsequence i)) (X (L.subsequence i)).time z'
      (x' (L.subsequence i)) < 2 * (max C₀ 0 + 1) := by
    refine hRD (X (L.subsequence i)) (t (L.subsequence i)) (X (L.subsequence i)).time ?_ ?_
      z' (x' (L.subsequence i)) (max C₀ 0 + 1) ?_ (by linarith)
    · rw [abs_le]; constructor <;> linarith [hts.1, hts.2]
    · rw [hmin, hmax]
      exact fun s hs => hreg ⟨by linarith [hs.1, hts.2], hs.2⟩
    · intro s hs w' hw'
      rw [hmin, hmax] at hs
      exact hPk s ⟨by linarith [hs.1, hts.2], hs.2⟩ (t (L.subsequence i))
        ⟨by linarith [hts.2], by linarith [hts.1]⟩ w' (by linarith)
  have hd2 : weakBckwdsDevDist (X (L.subsequence i)) (X (L.subsequence i)).time z' w <
      2 * max C₀ 0 + 3 := by
    have := weakBckwdsDevDist_triangle (X (L.subsequence i)) (X (L.subsequence i)).time z'
      (x' (L.subsequence i)) w
    linarith
  exact hPk σ ⟨by linarith [hσ.1, hts.2], hσ.2⟩ (X (L.subsequence i)).time
    ⟨by linarith, le_rfl⟩ w hd2

/-- **(conc‴) over (WC-x′‴).** Copy of
`weakBckwdsDevNoExpansionFarKernelConcentration_of_worldlineCurv'` with the proved slab (KL)
`weakBckwdsDevRowWorldlineKernelLocation_of_regularSlab`. -/
theorem weakBckwdsDevNoExpansionFarKernelConcentrationEarly_of_worldlineCurvEarly
    (hcurv : WeakBckwdsDevFarWorldlineCurvEarlyStatement.{u} E) :
    WeakBckwdsDevNoExpansionFarKernelConcentrationEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨A₀, K, hK⟩ := hcurv n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨C₁, hC₁⟩ := weakBckwdsDevRowWorldlineKernelLocation_of_regularSlab (E := E) K
  refine ⟨A₀, C₁, fun A hA R x' hx' => ?_⟩
  have hσ : Tendsto L.subsequence atTop atTop := L.strictMono.tendsto_atTop
  filter_upwards [hK A hA R x' hx',
    hσ.eventually (hrows.window_tendsto.eventually_ge_atTop 2)] with i hi hDi
  have h1 := (ht (L.subsequence i)).1
  have h2 := (ht (L.subsequence i)).2
  have h3 := hrows.kernel_start (L.subsequence i)
  exact hC₁ (X (L.subsequence i)) (t (L.subsequence i)) (x' (L.subsequence i))
    (hrows.regular (L.subsequence i)) (by linarith) (ht (L.subsequence i)) hi

/-- **(lip‴) over (conc‴).** Copy of `weakBckwdsDevNoExpansionFarCoordLocalLip_of_children`
with the proved (lip-G) `weakBckwdsDevFarSliceGradBound` and (lip-I)
`riemannianLocalLipOfGradBound`. -/
theorem weakBckwdsDevNoExpansionFarCoordLocalLipEarly_of_concentrationEarly
    (hconc : WeakBckwdsDevNoExpansionFarKernelConcentrationEarlyStatement.{u} E) :
    WeakBckwdsDevNoExpansionFarCoordLocalLipEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₀, C₁, hC⟩ := hconc n hdim h2n Y X D ε y U ψ hrows t ht L hL
  refine ⟨A₀, fun A hA R x' hx' ρ => ?_⟩
  have hσ : Tendsto L.subsequence atTop atTop := L.strictMono.tendsto_atTop
  have hG := weakBckwdsDevFarSliceGradBound (E := E) n hdim h2n Y
    (fun i => X (L.subsequence i)) (fun i => D (L.subsequence i))
    (fun i => ε (L.subsequence i)) (fun i => y (L.subsequence i))
    (fun i => U (L.subsequence i)) (fun i => ψ (L.subsequence i)) (hrows.comp hσ)
    (fun i => t (L.subsequence i)) (fun i => ht (L.subsequence i)) R C₁
    (fun i => x' (L.subsequence i))
    (((hσ.eventually hx').and (hC A hA R x' hx')).mono fun i hi => ⟨hi.1.1, hi.2⟩) (ρ + 1)
  filter_upwards [hG, hσ.eventually (hrows.window_tendsto.eventually_ge_atTop 2)] with i hi hDi
  intro a w hw
  have hmem : t (L.subsequence i) ∈
      Icc ((X (L.subsequence i)).time - D (L.subsequence i)) (X (L.subsequence i)).time :=
    ⟨by linarith [(ht (L.subsequence i)).2], by linarith [(ht (L.subsequence i)).1]⟩
  have hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y (L.subsequence i) a (t (L.subsequence i))) :=
    (hrows.smooth (L.subsequence i) a).comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id) fun x => ⟨hmem, mem_univ x⟩
  exact RicciFlow.Analysis.Manifold.riemannianLocalLipOfGradBound (X (L.subsequence i)).data.M
    ((X (L.subsequence i)).data.S.base.metric (t (L.subsequence i)))
    (y (L.subsequence i) a (t (L.subsequence i))) hsm (x' (L.subsequence i)) (ρ + 1) 2
    (by norm_num) (fun w' hw' => (hi a w' hw').trans (by norm_num)) w
    (lt_of_le_of_lt hw (lt_add_one ρ))

/-- **(FarCoord‴) over (conc‴) and (lip‴).** Copy of
`weakBckwdsDevNoExpansionFarCoordBound_of_children` with the closed second moment
(`weakBckwdsDevNoExpansionFarCoordSecondMoment_of_children` over the proved (SM-1) and (Q-E)). -/
theorem weakBckwdsDevNoExpansionFarCoordBoundEarly_of_children
    (hconc : WeakBckwdsDevNoExpansionFarKernelConcentrationEarlyStatement.{u} E)
    (hlip : WeakBckwdsDevNoExpansionFarCoordLocalLipEarlyStatement.{u} E) :
    WeakBckwdsDevNoExpansionFarCoordBoundEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₁, C₁, hC⟩ := hconc n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₂, hLip⟩ := hlip n hdim h2n Y X D ε y U ψ hrows t ht L hL
  refine ⟨max A₁ A₂, ((n - 2 : ℕ) : ℝ) * (40 + 8 * (2 * C₁ + 1) ^ 2),
    fun A hA R x' hx' => ?_⟩
  have hσ : Tendsto L.subsequence atTop atTop := L.strictMono.tendsto_atTop
  have hM := weakBckwdsDevNoExpansionFarCoordSecondMoment_of_children
    weakBckwdsDevFarCoordPolePoincare
    (weakBckwdsDevFarCoordPoleGradEnergy_of_age weakBckwdsDevFarPoleGradEnergyAge)
    n hdim h2n Y X D ε y U ψ hrows t ht R x' (hx'.mono fun i hi => ⟨hi.1, hi.2.2⟩)
  have hwin : ∀ᶠ i in atTop, (X i).kernelStart ≤ t i ∧ t i ≤ (X i).time ∧
      ∀ a, Continuous (y i a (t i)) := by
    filter_upwards [hrows.window_tendsto.eventually_ge_atTop 2] with i hi
    have h1 := (ht i).1
    have h2 := (ht i).2
    have h3 := hrows.kernel_start i
    refine ⟨by linarith, by linarith, fun a => ?_⟩
    have hc := (hrows.smooth i a).continuousOn
    have hf : Continuous (fun z : (X i).data.M => ((t i, z) : ℝ × (X i).data.M)) := by
      fun_prop
    exact continuousOn_univ.mp
      (hc.comp hf.continuousOn fun z _ => ⟨⟨by linarith, by linarith⟩, mem_univ _⟩)
  filter_upwards [hC A ((le_max_left _ _).trans hA) R x' hx',
    hLip A ((le_max_right _ _).trans hA) R x' hx' (2 * C₁ + 1),
    hσ.eventually hM, hσ.eventually hwin] with i hci hli hmi hwi
  exact weakBckwdsDevFarCoord_sum_sq_le (X (L.subsequence i)) (y (L.subsequence i))
    hwi.1 hwi.2.1 hwi.2.2 hci hmi (hli · ·)

/-- **(FarCoord‴-s) PROVED.** -/
theorem weakBckwdsDevNoExpansionFarCoordBoundEarlyOfCentreChart :
    WeakBckwdsDevNoExpansionFarCoordBoundEarlyOfCentreChartStatement.{u} E := fun he12 =>
  let conc := weakBckwdsDevNoExpansionFarKernelConcentrationEarly_of_worldlineCurvEarly
    (weakBckwdsDevFarWorldlineCurvEarly_of_farEarlyChartEarly
      (weakBckwdsDevNoExpansionFarEarlyChartEarly_of_centreChartEarly he12))
  weakBckwdsDevNoExpansionFarCoordBoundEarly_of_children conc
    (weakBckwdsDevNoExpansionFarCoordLocalLipEarly_of_concentrationEarly conc)

/-! ## (FarLim‴-s) closed -/

/-- **(FarLim‴-s) PROVED**: J690's glue over the two children proved here. -/
theorem weakBckwdsDevNoExpansionFarLimitEarlyOfProducers :
    WeakBckwdsDevNoExpansionFarLimitEarlyOfProducersStatement.{u} E :=
  weakBckwdsDevNoExpansionFarLimitEarlyOfProducers_of_children
    weakBckwdsDevNoExpansionFarPotentialLowerEarlyOfFlatBall
    weakBckwdsDevNoExpansionFarCoordBoundEarlyOfCentreChart

/-! ## (T‴) over (Curv‴-s) and (Cap‴-s) -/

/-- **(T‴) over (Curv‴-s) and (Cap‴-s) alone.** J690's
`weakBckwdsDevEarlyFarTerminalRewiring_of_remainingChildren` with J685's proved (KP-lo‴-s)
`weakBckwdsDevStaticConeBaseMomentLowerEarlyOfFarPoint` and (D-K‴-s)
`weakBckwdsDevWideSlabCentreCurvEarlyOfStaticCone`, and (FarPot‴-s), (FarCoord‴-s) proved
here. -/
theorem weakBckwdsDevEarlyFarTerminalRewiring_of_curvCap
    (hCurv : WeakBckwdsDevNoExpansionCurvEarlyOfProducersStatement.{u} E)
    (hCap : WeakBckwdsDevNoExpansionCaptureEarlyOfProducersStatement.{u} E) :
    WeakBckwdsDevEarlyFarTerminalRewiringStatement.{u} E :=
  weakBckwdsDevEarlyFarTerminalRewiring_of_remainingChildren
    weakBckwdsDevStaticConeBaseMomentLowerEarlyOfFarPoint
    weakBckwdsDevWideSlabCentreCurvEarlyOfStaticCone hCurv hCap
    weakBckwdsDevNoExpansionFarPotentialLowerEarlyOfFlatBall
    weakBckwdsDevNoExpansionFarCoordBoundEarlyOfCentreChart

/-! ## (Cap‴-s) split: the capture copies, over the potential bound -/

variable (E) in
/-- **(CapB‴)** The frozen (b1) `WeakBckwdsDevNoExpansionCaptureBoundsStatement`
(`WeakBckwdsDevNoExpansionCaptureProof.lean:95`) with `x'` far at `T - 133`. -/
def WeakBckwdsDevNoExpansionCaptureBoundsEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧
        ∀ j, y i j (X i).time (x' i) = 0) →
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ G : ℝ, ∀ᶠ i in atTop,
      ENNReal.ofReal ρ ≤ curvatureRadius (X (L.subsequence i)).data.S (x' (L.subsequence i))
        (t (L.subsequence i)) ∧
      kernelPotential (X (L.subsequence i)).data.S.base.metric (X (L.subsequence i)).kernel
        (t (L.subsequence i)) (X (L.subsequence i)).time (X (L.subsequence i)).data.basepoint
        (x' (L.subsequence i)) ≤ G

variable (E) in
/-- **(CapP‴)** The frozen `WeakBckwdsDevNoExpansionCapturePotentialStatement`
(`WeakBckwdsDevNoExpansionCaptureProofFloor.lean:56`) with `x'` far at `T - 133`. -/
def WeakBckwdsDevNoExpansionCapturePotentialEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧
        ∀ j, y i j (X i).time (x' i) = 0) →
    ∃ G : ℝ, ∀ᶠ i in atTop,
      kernelPotential (X (L.subsequence i)).data.S.base.metric (X (L.subsequence i)).kernel
        (t (L.subsequence i)) (X (L.subsequence i)).time (X (L.subsequence i)).data.basepoint
        (x' (L.subsequence i)) ≤ G

variable (E) in
/-- **(CapP‴-s) (CapP‴) from (WC2‴), (D-K‴) and (FX‴).** Copy, with `x'` early far, of
`weakBckwdsDevNoExpansionCapturePotential_of_widePotential hPWP`
(`WeakBckwdsDevNoExpansionCurvPastWidePotentialProof.lean:186`, 60 lines, uses `hPWP` only at
`ϱ = 1`, `σ = 1/2`, passing `x'` through) with `hPWP = …CurvPastWidePotential_of_slab hPWS`,
`hPWS = …CurvPastWideSlab_of_sweep hWC hDrift weakBckwdsDevWideSlabCentreLocate`,
`hWC = …WorldlineChart_of_children (…WorldlinePoint_of_staticCone fx) (…FarChart_of_staticCone
sc)`, `hDrift = …CentreDrift_of_children (D-K‴) weakBckwdsDevWideSlabRowDrift`: the same
(PW-S‴)/(PW-P‴) copies that J702's (Curv‴-s) split needs (reuse its ‴ statements). *Why true.*
The frozen route with `x'` passed through; early far-ness gives far-ness at `t`
(`weakBckwdsDev_eventually_far_of_earlyFar`) where a proved frozen leaf needs it. Size 60–100
lines over (PW-P‴). -/
def WeakBckwdsDevNoExpansionCapturePotentialEarlyOfProducersStatement : Prop :=
  WeakBckwdsDevWideSlabFarChartEarlyStatement.{u} E →
    WeakBckwdsDevWideSlabCentreCurvEarlyStatement.{u} E →
    WeakBckwdsDevStaticConeFarKernelEarlyStatement.{u} E →
    WeakBckwdsDevNoExpansionCapturePotentialEarlyStatement.{u} E

/-- **(CapB‴) over (Curv‴) and (CapP‴).** Copy of `weakBckwdsDevNoExpansionCaptureBounds_of_curv`:
the floor from (Curv‴) at `η = 1/(6n² + 6)` through `weakBckwdsDev_radiusFloor_of_curvSmall`. -/
theorem weakBckwdsDevNoExpansionCaptureBoundsEarly_of_curvEarly
    (ha : WeakBckwdsDevNoExpansionCurvEarlyStatement.{u} E)
    (hp : WeakBckwdsDevNoExpansionCapturePotentialEarlyStatement.{u} E) :
    WeakBckwdsDevNoExpansionCaptureBoundsEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₁, h₁⟩ := ha n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₂, h₂⟩ := hp n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨ρ, hρ, hfloor⟩ := rowRadiusFloorOfCurvatureBound.{u} (E := E)
    (1 / (6 * (Module.finrank ℝ E : ℝ) ^ 2 + 6))
  refine ⟨max A₁ A₂, fun A hA R x' hx' => ?_⟩
  obtain ⟨G, hG⟩ := h₂ A ((le_max_right _ _).trans hA) R x' hx'
  have hcurv := h₁ A ((le_max_left _ _).trans hA) R x' hx'
    (1 / (6 * (Module.finrank ℝ E : ℝ) ^ 2 + 6)) (by positivity)
  have hD : ∀ᶠ i in atTop, (3 : ℝ) ≤ D (L.subsequence i) :=
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop 3)
  refine ⟨ρ, hρ, G, ?_⟩
  filter_upwards [hcurv, hG, hD] with i hc hg hd
  refine ⟨weakBckwdsDev_radiusFloor_of_curvSmall hfloor _ _ _ (ht _) ?_ hc, hg⟩
  refine (Icc_subset_Icc ?_ le_rfl).trans (hrows.regular _)
  linarith [hrows.kernel_start (L.subsequence i)]

/-- **(Cap‴) over (CapB‴).** Copy of `weakBckwdsDevNoExpansionCapture'_of_bounds`: in the time
domain every row has a point of positive radius, so the padding applies. -/
theorem weakBckwdsDevNoExpansionCaptureEarly'_of_boundsEarly
    (hb : WeakBckwdsDevNoExpansionCaptureBoundsEarlyStatement.{u} E) :
    WeakBckwdsDevNoExpansionCaptureEarlyStatement'.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL hdom
  have hpos : ∀ i, ∃ x : (X (L.subsequence i)).data.M,
      0 < curvatureRadius (X (L.subsequence i)).data.S x (t (L.subsequence i)) := fun i =>
    ⟨_, curvatureRadius_pos _ (X (L.subsequence i)).data.isSolution (hdom i)
      (X (L.subsequence i)).data.basepoint⟩
  obtain ⟨A₀, hA₀⟩ := hb n hdim h2n Y X D ε y U ψ hrows t ht L hL
  refine ⟨A₀, fun A hA R x' hx' => ?_⟩
  obtain ⟨ρ, hρ, G, hev⟩ := hA₀ A hA R x' hx'
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  choose xg hxg using hpos
  obtain ⟨ρ', hρ', hρ'le⟩ := weakBckwdsCapture_exists_pos_ofReal_le hxg N
  obtain ⟨G', hG'⟩ := weakBckwdsCapture_exists_upper_bound (fun i => kernelPotential
    (X (L.subsequence i)).data.S.base.metric (X (L.subsequence i)).kernel
    (t (L.subsequence i)) (X (L.subsequence i)).time (X (L.subsequence i)).data.basepoint
    (xg i)) N
  classical
  let x : ∀ i, (X (L.subsequence i)).data.M := fun i =>
    if N ≤ i then x' (L.subsequence i) else xg i
  have hxfl : ∀ i, ENNReal.ofReal (min ρ ρ') ≤
      curvatureRadius (X (L.subsequence i)).data.S (x i) (t (L.subsequence i)) := by
    intro i
    by_cases h : N ≤ i
    · simp only [x, h, ↓reduceIte]
      exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (hN i h).1
    · simp only [x, h, ↓reduceIte]
      exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (hρ'le i (by omega))
  have hxpot : ∀ i, kernelPotential (X (L.subsequence i)).data.S.base.metric
      (X (L.subsequence i)).kernel (t (L.subsequence i)) (X (L.subsequence i)).time
      (X (L.subsequence i)).data.basepoint (x i) ≤ max G G' := by
    intro i
    by_cases h : N ≤ i
    · simp only [x, h, ↓reduceIte]
      exact (hN i h).2.trans (le_max_left _ _)
    · simp only [x, h, ↓reduceIte]
      exact (hG' i (by omega)).trans (le_max_right _ _)
  obtain ⟨K, hK, hKev⟩ := hL.2 (min ρ ρ') (lt_min hρ hρ') (max G G') x hxfl hxpot
  refine ⟨K, hK, ?_⟩
  filter_upwards [hKev, eventually_ge_atTop N] with i hi hNi
  simpa only [x, hNi, ↓reduceIte] using hi

/-- **(Cap‴-s) over (CapP‴-s).** -/
theorem weakBckwdsDevNoExpansionCaptureEarlyOfProducers_of_potential
    (hP : WeakBckwdsDevNoExpansionCapturePotentialEarlyOfProducersStatement.{u} E) :
    WeakBckwdsDevNoExpansionCaptureEarlyOfProducersStatement.{u} E :=
  fun hCurv hWC2 hDK hFX =>
    weakBckwdsDevNoExpansionCaptureEarly'_of_boundsEarly
      (weakBckwdsDevNoExpansionCaptureBoundsEarly_of_curvEarly hCurv (hP hWC2 hDK hFX))

/-- **(T‴) over (Curv‴-s) and (CapP‴-s).** -/
theorem weakBckwdsDevEarlyFarTerminalRewiring_of_curvCapPot
    (hCurv : WeakBckwdsDevNoExpansionCurvEarlyOfProducersStatement.{u} E)
    (hP : WeakBckwdsDevNoExpansionCapturePotentialEarlyOfProducersStatement.{u} E) :
    WeakBckwdsDevEarlyFarTerminalRewiringStatement.{u} E :=
  weakBckwdsDevEarlyFarTerminalRewiring_of_curvCap hCurv
    (weakBckwdsDevNoExpansionCaptureEarlyOfProducers_of_potential hP)

end RicciFlow.Bamler.Structure
