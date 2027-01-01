/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsFlatDevelopmentWAEarlyFarSC
import RicciFlow.Bamler.Structure.WeakBckwdsFlatDevelopmentWAEarlyFarFX

/-! # (K1-a‴-s) PROVED and (sweep‴) split (job J690)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
`Cl_x_p_i_existence` with `t* = T - 133` (lines 7213–7238) and `Cl_x_pp_no_expansion`
(lines 7240–7298).

Targets: child 7 (K1-a‴-s) `WeakBckwdsDevFarKernelFlatBallEarlyOfStaticConeStatement` and child 8
(sweep‴) `WeakBckwdsDevEarlyFarSweepTerminalStatement` of J666's (T‴) glue
(`WeakBckwdsFlatDevelopmentWAEarlyFarTerminal.lean`).

* (K1-a‴-s) PROVED: `weakBckwdsDevFarKernelFlatBallEarly_of_staticConeEarly`, the copy of
  `weakBckwdsDevFarKernelFlatBall_of_staticCone` (`WeakBckwdsDevStaticConeLimitSplit.lean:276`).
  The new input of (SC‴), the early separation of the `H_n`-centre `z` of `ν_{x', T; t}`, is
  `≥ A - √(2 H_n)` by the proved bridge `weakBckwdsDevEarlyKernelSeparation_ge_of_earlyFar`.
* (sweep‴) is closed here over three named children, one for each `x'`-consumer of the frozen
  child (2″) `WeakBckwdsDevNoExpansionStatement''`:
  - (NE‴) `WeakBckwdsDevNoExpansionEarlyStatement''`: (2″) with `x'` far at `T - 133`;
  - the top closer `weakBckwdsFlatDevelopmentWA_of_children_of_captureEarly` (PROVED): the copy
    of `weakBckwdsFlatDevelopmentWA_of_children_of_capture'` with `x'` chosen by (1‴);
  - (NE‴) over (Curv‴), (Cap‴), (FarLim‴) (PROVED): the copy of
    `weakBckwdsDevNoExpansion''_of_capture'`;
  - the children (Curv‴-s), (Cap‴-s), (FarLim‴-s), each an implication from the ‴ producers to
    the frozen Curv / Capture′ / FarLimit statement with `x'` early far; (FarLim‴-s) is PROVED
    over (FarPot‴-s) and (FarCoord‴-s) by the copies of `weakBckwdsDevNoExpansionFarLimit_of_row`
    and `weakBckwdsDevNoExpansionFarRow_of_children`;
  - (3) `WeakBckwdsDevChartsDevelopStatement` from the proved leaves used by J646's terminal
    composition (`weakBckwdsDevChartsDevelop_ofProvedLeaves`).
* `weakBckwdsDevEarlyFarTerminalRewiring_of_remainingChildren`: (T‴) with the proved children of
  J666, J677, J680 and this job filled; open: (KP-lo‴-s), (D-K‴-s), (Curv‴-s), (Cap‴-s),
  (FarPot‴-s), (FarCoord‴-s).

Nothing here uses hstar, `NashRow*`, `hessTensorAt`, `Box216BridgeTransport`, hDevWA, a spine
box, `d_s|ℛ = d_g`, a single-circle link or time-shift invariance. No frozen statement changes.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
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

/-! ## (K1-a‴-s) -/

/-- **(K1-a‴-s) PROVED.** Copy of `weakBckwdsDevFarKernelFlatBall_of_staticCone`: `z` an
`H_n`-centre of `ν_{x', T; t}`, so `∫ d_t(z, ·) dν_{x'; t} ≤ √(2 H_n)`; the mass on
`B_t(z, A'/4)` is `≥ 4/5` for `A' ≥ 160 H_n + 1`; (FX‴) with `C = √(2 H_n)` and (SC‴) with
`C = B`, `η = 1`, `ρ = A'`, `D' = R + B` at the slice `s₀ = t` give the curvature on
`B_t(z, A') × [t, T]`. The early separation of `z` is `≥ A - √(2 H_n) ≥ A₀`
(`weakBckwdsDevEarlyKernelSeparation_ge_of_earlyFar`). -/
theorem weakBckwdsDevFarKernelFlatBallEarly_of_staticConeEarly :
    WeakBckwdsDevFarKernelFlatBallEarlyOfStaticConeStatement.{u} E := by
  intro hSC hFX n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have hn : 0 < Module.finrank ℝ E := by rw [hdim]; omega
  set H : ℝ := Hn (Module.finrank ℝ E) with hH
  have hH0 : 0 < H := Hn_pos _
  obtain ⟨B, A₁, hF⟩ := hFX n hdim h2n Y X D ε y U ψ hrows t ht L hL (Real.sqrt (H * 2))
  refine ⟨160 * H + 1, fun A' hA' => ?_⟩
  have hA'1 : 1 ≤ A' := by linarith
  obtain ⟨A₀, hS⟩ := hSC n hdim h2n Y X D ε y U ψ hrows t ht L hL B 1 one_pos A' (by linarith)
  refine ⟨max (max A₁ (2 * (A₀ + B))) (A₀ + Real.sqrt (H * 2)), fun A hA R x' hx' => ?_⟩
  have hA1 : A₁ ≤ A := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hA
  have hA2 : 2 * (A₀ + B) ≤ A := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hA
  have hA3 : A₀ + Real.sqrt (H * 2) ≤ A := le_trans (le_max_right _ _) hA
  filter_upwards [hF A hA1 R x' hx', hS (R + B),
    L.strictMono.tendsto_atTop.eventually (hrows.eventually_slice ht),
    L.strictMono.tendsto_atTop.eventually hx',
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop 133)]
    with k hk hsc hsl hx'k hwin
  obtain ⟨z, hz⟩ := (X (L.subsequence k)).exists_isHnCenter_of_regular hn
    (hrows.regular (L.subsequence k)) hsl.1 hsl.2 (x' (L.subsequence k))
  have hts := ht (L.subsequence k)
  have hstart := hrows.kernel_start (L.subsequence k)
  have hzC : (∫ w, weakBckwdsDevDist (X (L.subsequence k)) (t (L.subsequence k)) z w
      ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
        (X (L.subsequence k)).kernel (X (L.subsequence k)).time (x' (L.subsequence k))
        (t (L.subsequence k)))) ≤ Real.sqrt (H * 2) := by
    have h1 := weakBckwdsDevDist_integral_le_of_isHnCenter (X (L.subsequence k)) hsl.1
      (c := z) hz
    have h0 : weakBckwdsDevDist (X (L.subsequence k)) (t (L.subsequence k)) z z = 0 := by
      simp only [weakBckwdsDevDist, riemannianEDistOf_self, ENNReal.toReal_zero]
    rw [h0, zero_add] at h1
    exact h1.trans (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (by linarith [hts.2]) hH0.le))
  have hs₀ : t (L.subsequence k) ∈
      Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)) :=
    ⟨by linarith [hts.2], le_rfl⟩
  obtain ⟨hlo, hup, hy⟩ := hk _ hs₀ z hzC
  have hearly : A₀ ≤ weakBckwdsDevEarlyKernelSeparation (X (L.subsequence k))
      (t (L.subsequence k)) z := by
    have he := weakBckwdsDevEarlyKernelSeparation_ge_of_earlyFar (X (L.subsequence k))
      (hrows.regular _) (by linarith) (by linarith [hts.2]) hsl.2 hx'k.2.1 hzC
    linarith
  obtain ⟨-, hcurv⟩ := hsc _ hs₀ z (by linarith) hearly hup hy
  refine ⟨z, ?_, fun s hs w hw => hcurv s ⟨by linarith [hs.1, hts.2], hs.2⟩ _
    ⟨by linarith [hts.2], by linarith [hts.1]⟩ w hw⟩
  have hm := hz.one_sub_variance_div_le_ball_mass (X (L.subsequence k)).isKernel hsl.1 le_rfl
    (r := A' / 4) (by positivity)
  have hsub : riemannianBallOf ((X (L.subsequence k)).data.S.base.metric (t (L.subsequence k)))
      z (A' / 4) ⊆ {w | weakBckwdsDevDist (X (L.subsequence k)) (t (L.subsequence k)) z w <
        A' / 4} := fun w hw => ENNReal.toReal_lt_of_lt_ofReal hw
  have := (X (L.subsequence k)).isKernel.isProbabilityMeasure_conjugate hsl.1 hsl.2 le_rfl
    (x' (L.subsequence k))
  have hle := measureReal_mono (μ := conjugateKernelMeasure
    (X (L.subsequence k)).data.S.base.metric (X (L.subsequence k)).kernel
    (X (L.subsequence k)).time (x' (L.subsequence k)) (t (L.subsequence k))) hsub
  have hfrac : H * ((X (L.subsequence k)).time - t (L.subsequence k)) / (A' / 4) ^ 2 ≤
      1 / 5 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hts.2]
  linarith

/-! ## (sweep‴): the early-far `x'`-consumers of (2″) -/

variable (E) in
/-- **(Curv‴)** The frozen Curv `WeakBckwdsDevNoExpansionCurvStatement`
(`WeakBckwdsDevNoExpansionChildren.lean:78`) with `x'` far at `T - 133` instead of at `t`.
Weaker than Curv (`weakBckwdsDevKernelFar_of_earlier`). -/
def WeakBckwdsDevNoExpansionCurvEarlyStatement : Prop :=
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
    ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      WeakBckwdsDevCurvSmall (X (L.subsequence i)) (x' (L.subsequence i)) η

variable (E) in
/-- **(Cap‴)** The frozen Capture′ `WeakBckwdsDevNoExpansionCaptureStatement'`
(`WeakBckwdsDevNoExpansionCaptureSingularRowProof.lean:105`) with `x'` far at `T - 133` instead
of at `t`. Weaker than Capture′. -/
def WeakBckwdsDevNoExpansionCaptureEarlyStatement' : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  (∀ i, t (L.subsequence i) ∈ (X (L.subsequence i)).domain.carrier) →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧
        ∀ j, y i j (X i).time (x' i) = 0) →
    ∃ K : Set L.Limit, IsCompact K ∧
      ∀ᶠ i in atTop, ∃ z ∈ K, z ∈ L.domain i ∧ L.chart i z = x' (L.subsequence i)

variable (E) in
/-- **(FarLim‴)** The frozen FarLimit `WeakBckwdsDevNoExpansionFarLimitStatement`
(`WeakBckwdsDevNoExpansionChildren.lean:161`) with `x'` far at `T - 133` instead of at `t`.
Weaker than FarLimit. -/
def WeakBckwdsDevNoExpansionFarLimitEarlyStatement : Prop :=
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
    ∀ ξ : ℕ → ℕ, StrictMono ξ → ∀ (z : ℕ → L.Limit) (x₀ : L.Limit),
      Tendsto z atTop (𝓝 x₀) →
      (∀ᶠ j in atTop, z j ∈ L.domain (ξ j) ∧
        L.chart (ξ j) (z j) = x' (L.subsequence (ξ j))) →
      ∑ a, L.coordinate a x₀ ^ 2 < 4 * L.age * (L.potential x₀ - L.entropy)

variable (E) in
/-- **(NE‴)** The frozen child (2″) `WeakBckwdsDevNoExpansionStatement''`
(`WeakBckwdsDevNoExpansionCapturePrimeConsumer.lean`) with `x'` far at `T - 133` instead of at
`t`. Weaker than (2″). -/
def WeakBckwdsDevNoExpansionEarlyStatement'' : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  Dense (L.cone '' {p | 0 < p.2.1}) →
  (∀ i, t (L.subsequence i) ∈ (X (L.subsequence i)).domain.carrier) →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧
        ∀ j, y i j (X i).time (x' i) = 0) →
    ∃ ξ : ℕ → ℕ, StrictMono ξ ∧ ∃ (θ₀ : L.Link) (x₀ : L.Limit) (z : ℕ → L.Limit),
      x₀ ∈ L.sector θ₀ ∧ Tendsto z atTop (𝓝 x₀) ∧
      (∀ᶠ j in atTop, z j ∈ L.domain (ξ j) ∧
        L.chart (ξ j) (z j) = x' (L.subsequence (ξ j))) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
        WeakBckwdsDevCurvSmall (X (L.subsequence (ξ j))) (x' (L.subsequence (ξ j))) η

/-- **(NE‴) over (Curv‴), (Cap‴) and (FarLim‴).** Copy of
`weakBckwdsDevNoExpansion''_of_capture'`. -/
theorem weakBckwdsDevNoExpansionEarly''_of_children
    (ha : WeakBckwdsDevNoExpansionCurvEarlyStatement.{u} E)
    (hb : WeakBckwdsDevNoExpansionCaptureEarlyStatement'.{u} E)
    (hd : WeakBckwdsDevNoExpansionFarLimitEarlyStatement.{u} E) :
    WeakBckwdsDevNoExpansionEarlyStatement''.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL hdense hdom
  obtain ⟨A₁, h₁⟩ := ha n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₂, h₂⟩ := hb n hdim h2n Y X D ε y U ψ hrows t ht L hL hdom
  obtain ⟨A₃, h₃⟩ := hd n hdim h2n Y X D ε y U ψ hrows t ht L hL
  refine ⟨max A₁ (max A₂ A₃), fun A hA R x' hx' => ?_⟩
  have hA₁ : A₁ ≤ A := (le_max_left _ _).trans hA
  have hA₂ : A₂ ≤ A := ((le_max_left _ _).trans (le_max_right _ _)).trans hA
  have hA₃ : A₃ ≤ A := ((le_max_right _ _).trans (le_max_right _ _)).trans hA
  obtain ⟨K, hKc, hKev⟩ := h₂ A hA₂ R x' hx'
  obtain ⟨N, hN⟩ := eventually_atTop.mp hKev
  choose w hwK hw using fun i : ℕ => hN (i + N) (Nat.le_add_left N i)
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) L.Limit
  obtain ⟨x₀, -, φ, hφ, hφlim⟩ := hKc.tendsto_subseq hwK
  let ξ : ℕ → ℕ := fun j => φ j + N
  have hξ : StrictMono ξ := fun a b hab => Nat.add_lt_add_right (hφ hab) N
  have hch : ∀ᶠ j in atTop, (w ∘ φ) j ∈ L.domain (ξ j) ∧
      L.chart (ξ j) ((w ∘ φ) j) = x' (L.subsequence (ξ j)) :=
    Eventually.of_forall fun j => hw (φ j)
  obtain ⟨p, hp, hpx⟩ := L.exists_cone_eq_of_mem_closure (hdense x₀)
    (h₃ A hA₃ R x' hx' ξ hξ (w ∘ φ) x₀ hφlim hch)
  refine ⟨ξ, hξ, p.1, x₀, w ∘ φ, ⟨p, ⟨mem_connectedComponent, hp⟩, hpx⟩, hφlim, hch, ?_⟩
  intro η hη
  exact hξ.tendsto_atTop.eventually (h₁ A hA₁ R x' hx' η hη)

/-- **hDevWA over (0″), (1‴), (NE‴), (3), (4), (5).** Copy of
`weakBckwdsFlatDevelopmentWA_of_children_of_capture'` with `x'` chosen by (1‴) (far at
`T - 133`) instead of by (1); (3) only uses `d_T(x, x') ≤ R`. -/
theorem weakBckwdsFlatDevelopmentWA_of_children_of_captureEarly
    (h0 : WeakBckwdsDevPointedLimitStatement''.{u} E)
    (h1 : WeakBckwdsDevEarlyFarPointStatement.{u} E)
    (h2 : WeakBckwdsDevNoExpansionEarlyStatement''.{u} E)
    (h3 : WeakBckwdsDevChartsDevelopStatement.{u} E)
    (h4 : WeakBckwdsDevGlueStatement.{u})
    (h5 : WeakBckwdsDevSectorOpenStatement.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E := by
  intro hWA n hdim h2n Y X D ε y U ψ hrows t ht
  obtain ⟨L, hL, hdense, hdom⟩ := h0 hWA n hdim h2n Y X D ε y U ψ hrows t ht
  obtain ⟨A₀, hA₀⟩ := h2 n hdim h2n Y X D ε y U ψ hrows t ht L hL hdense hdom
  obtain ⟨R, hR⟩ := h1 n hdim h2n Y X D ε y U ψ hrows t ht A₀
  classical
  let P : ∀ i, (X i).data.M → Prop := fun i q =>
    weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint q ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A₀ q ∧ ∀ j, y i j (X i).time q = 0
  let x' : ∀ i, (X i).data.M := fun i =>
    if h : ∃ q, P i q then h.choose else (X i).data.basepoint
  have hx' : ∀ᶠ i in atTop, P i (x' i) := by
    filter_upwards [hR] with i hi
    change P i (if h : ∃ q, P i q then h.choose else (X i).data.basepoint)
    split
    · next h => exact h.choose_spec
    · next h => exact absurd hi h
  obtain ⟨ξ, hξ, θ₀, x₀, z, hsec, hz, hch, hcurv⟩ := hA₀ A₀ le_rfl R x' hx'
  have hdist : ∀ᶠ i in atTop,
      weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R :=
    hx'.mono fun _ h => h.1
  have hloc := h3 n hdim h2n Y X D ε y U ψ hrows t ht L R x' hdist ξ hξ θ₀ x₀ z hsec hz hch
    hcurv
  obtain ⟨F, hF⟩ := h4 n L.Limit L.metric (L.sector θ₀) (h5 n h2n X y t L θ₀)
    (L.isPreconnected_sector θ₀) x₀ hsec hloc
  exact ⟨L, θ₀, F, hF⟩

/-- **(3) from the proved leaves of J646's terminal composition.** The (3)-part of
`weakBckwdsFlatDevelopmentWA_of_remainingLeaves_of_capture'` and
`weakBckwdsFlatDevelopmentWA_of_openLeaves_of_capture'`, with the leaves `lip`, `hVol`,
`hKDTime`, `hLapTime` of `weakBckwdsFlatDevelopmentWA_of_bandSurvival'`. -/
theorem weakBckwdsDevChartsDevelop_ofProvedLeaves :
    WeakBckwdsDevChartsDevelopStatement.{u} E :=
  let hJ := weakBckwdsDevRowLocalJetBoundC3'_of_readEq (limitRowLaplacianReadEqFormula (E := E))
  let hR := limitRowScalarJetOnCompact_of_chartBall (limitRowScalarJetChartBall (E := E))
  let lip := weakBckwdsDevRowSliceLocalLip'_of_jet
    ⟨weakBckwdsDevRowSliceAtomJetScalar'_of_children hR.1 hR.2, hJ.2.1, hJ.2.2.1, hJ.2.2.2⟩
  let hMass : WeakBckwdsDevRowSliceKernelMassFloorStatement'.{u} E :=
    weakBckwdsDevRowSliceKernelMassFloor'_of_volume
    (limitRowBackwardBallVolumeFloor (E := E))
  let hC1 : WeakBckwdsDevRowRadialLocalC1Statement'.{u} E :=
    weakBckwdsDevRowRadialLocalC1'_of_jet
      (weakBckwdsDevRowRadialLocalJetBound'_of_children limitRowBackwardBallChartCapture
        (limitRowKernelJetOnCompact_of_children limitRowKernelJetChartBall)
        (weakBckwdsDevRowCoordJetOnCompact'_of_children weakBckwdsDevCoordPStarRadius
          limitRowHeatJetOnCompact))
  let hKD : WeakBckwdsDevRowRadialKernelDefectSmallAtRegularStatement'.{u} E :=
    weakBckwdsDevRowRadialKernelDefectSmallAtRegular'_of_sliceTime
      (weakBckwdsDevRowRadialKernelDefectSmallAtSlice'_of_leaves
        (weakBckwdsDevRowSliceScalarSmall'_of_local lip.1 hMass
          weakBckwdsDevRowSliceScalarWindowL1Small')
        (weakBckwdsDevRowSliceTraceSmall'_of_local lip.2.1 hMass
          weakBckwdsDevRowSliceTraceWindowL1Small')
        (weakBckwdsDevRowSliceBracketSmall'_of_local lip.2.2 hMass
          weakBckwdsDevRowSliceBracketWindowL1Small'))
      weakBckwdsDevRowRadialKernelDefectTimeShiftSmall'
  weakBckwdsDevChartsDevelop_of_openLeaves thm1560KernelIdentity
    (weakBckwdsDevRowRadialLocalSeqTime'_of_C1 hC1)
    (weakBckwdsDevRowRadialLocalSeqSpace'_of_C1 hC1) hKD
    (weakBckwdsDevRowSplitLapPairingSmallAtRegular'_of_sliceTime
      weakBckwdsDevRowSplitTimeDerivSmallAtSlice' weakBckwdsDevRowSplitLapTimeShiftSmallAtRegular')
    (weakBckwdsDevEvolvedCharts_of_varyingTarget weakBckwdsDevVaryingTargetTransfer)

/-! ## The three open children of (sweep‴) -/

variable (E) in
/-- **(Curv‴-s) (Curv‴) from (e12‴), (WC2‴), (D-K‴) and (FX‴).** Copy, with `x'` early far, of
the frozen Curv route of `weakBckwdsFlatDevelopmentWA_of_remainingLeaves_of_capture'` and
`…_of_sweep_of_capture'`: `weakBckwdsDevNoExpansionCurv_of_children
(…CurvPast_of_children (…CurvPastRadius_of_slab hPWS) (…CurvPastPotential_of_widePotential hPWP))
(…CurvBall_of_initialGeometry (…CurvBallInitialGeometry_of_children hSC (…CurvPastWide_of_slab_
widePotential hPWS hPWP)))` with `hPWS = …CurvPastWideSlab_of_sweep hWC hDrift
weakBckwdsDevWideSlabCentreLocate`, `hPWP = …CurvPastWidePotential_of_slab hPWS`,
`hWC = …WorldlineChart_of_children (…WorldlinePoint_of_staticCone fx) (…FarChart_of_staticCone
sc)` (WC1 from (FX‴), WC2 = (WC2‴)), `hDrift = …CentreDrift_of_children (D-K‴)
weakBckwdsDevWideSlabRowDrift`, `hSC = …CurvBallSliceChart_of_centreChart (e12‴)`. Each closer
passes `x'` through, so each needs a ‴ copy (split further per closer). *Why true.* The frozen
route; every use of far-ness is through the ‴ producers, and early far-ness gives far-ness at `t`
(`weakBckwdsDev_eventually_far_of_earlyFar`) wherever a proved frozen leaf needs it. Size
250–400 lines. -/
def WeakBckwdsDevNoExpansionCurvEarlyOfProducersStatement : Prop :=
  WeakBckwdsDevFarCentreEarlyChartEarlyStatement.{u} E →
    WeakBckwdsDevWideSlabFarChartEarlyStatement.{u} E →
    WeakBckwdsDevWideSlabCentreCurvEarlyStatement.{u} E →
    WeakBckwdsDevStaticConeFarKernelEarlyStatement.{u} E →
    WeakBckwdsDevNoExpansionCurvEarlyStatement.{u} E

variable (E) in
/-- **(Cap‴-s) (Cap‴) from (Curv‴), (WC2‴), (D-K‴) and (FX‴).** Copy, with `x'` early far, of
`weakBckwdsDevNoExpansionCapture'_of_bounds (weakBckwdsDevNoExpansionCaptureBounds_of_curv ha
(weakBckwdsDevNoExpansionCapturePotential_of_widePotential hPWP))`, `hPWP` as in (Curv‴-s).
*Why true.* The frozen route with `x'` passed through. Size 150–300 lines. -/
def WeakBckwdsDevNoExpansionCaptureEarlyOfProducersStatement : Prop :=
  WeakBckwdsDevNoExpansionCurvEarlyStatement.{u} E →
    WeakBckwdsDevWideSlabFarChartEarlyStatement.{u} E →
    WeakBckwdsDevWideSlabCentreCurvEarlyStatement.{u} E →
    WeakBckwdsDevStaticConeFarKernelEarlyStatement.{u} E →
    WeakBckwdsDevNoExpansionCaptureEarlyStatement'.{u} E

variable (E) in
/-- **(FarLim‴-s) (FarLim‴) from (e12‴) and (K1-a‴).** Copy, with `x'` early far, of
`weakBckwdsDevNoExpansionFarLimit_of_row (weakBckwdsDevNoExpansionFarRow_of_children hFarPot
hFarCoord)`. PROVED below over (FarPot‴-s) and (FarCoord‴-s). -/
def WeakBckwdsDevNoExpansionFarLimitEarlyOfProducersStatement : Prop :=
  WeakBckwdsDevFarCentreEarlyChartEarlyStatement.{u} E →
    WeakBckwdsDevFarKernelFlatBallEarlyStatement.{u} E →
    WeakBckwdsDevNoExpansionFarLimitEarlyStatement.{u} E

variable (E) in
/-- **(FarRow‴)** The frozen `WeakBckwdsDevNoExpansionFarRowStatement`
(`WeakBckwdsDevNoExpansionFarLimitProof.lean:159`) with `x'` far at `T - 133` instead of at
`t`. Weaker than FarRow. -/
def WeakBckwdsDevNoExpansionFarRowEarlyStatement : Prop :=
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
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
      c ≤ 4 * ((X (L.subsequence i)).time - t (L.subsequence i)) *
          (kernelPotential (X (L.subsequence i)).data.S.base.metric
            (X (L.subsequence i)).kernel (t (L.subsequence i)) (X (L.subsequence i)).time
            (X (L.subsequence i)).data.basepoint (x' (L.subsequence i)) -
            (X (L.subsequence i)).entropy) -
        ∑ a, y (L.subsequence i) a (t (L.subsequence i)) (x' (L.subsequence i)) ^ 2

variable (E) in
/-- **(FarPot‴)** The frozen `WeakBckwdsDevNoExpansionFarPotentialLowerStatement`
(`WeakBckwdsDevNoExpansionFarRowProof.lean:69`) with `x'` far at `T - 133` instead of at `t`.
Weaker than FarPot. -/
def WeakBckwdsDevNoExpansionFarPotentialLowerEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ C κ : ℝ, 0 < κ ∧ ∀ A : ℝ, C ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧
        ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ i in atTop,
      κ * (A - C) ^ 2 - C ≤
        4 * ((X (L.subsequence i)).time - t (L.subsequence i)) *
          (kernelPotential (X (L.subsequence i)).data.S.base.metric
            (X (L.subsequence i)).kernel (t (L.subsequence i)) (X (L.subsequence i)).time
            (X (L.subsequence i)).data.basepoint (x' (L.subsequence i)) -
            (X (L.subsequence i)).entropy)

variable (E) in
/-- **(FarCoord‴)** The frozen `WeakBckwdsDevNoExpansionFarCoordBoundStatement`
(`WeakBckwdsDevNoExpansionFarRowProof.lean:113`) with `x'` far at `T - 133` instead of at
`t`. Weaker than FarCoord. -/
def WeakBckwdsDevNoExpansionFarCoordBoundEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ A₀ C₃ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧
        ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ i in atTop,
      ∑ a, y (L.subsequence i) a (t (L.subsequence i)) (x' (L.subsequence i)) ^ 2 ≤ C₃

/-- **(FarLim‴) over (FarRow‴).** Copy of `weakBckwdsDevNoExpansionFarLimit_of_row`. -/
theorem weakBckwdsDevNoExpansionFarLimitEarly_of_row
    (h : WeakBckwdsDevNoExpansionFarRowEarlyStatement.{u} E) :
    WeakBckwdsDevNoExpansionFarLimitEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₀, hA₀⟩ := h n hdim h2n Y X D ε y U ψ hrows t ht L hL
  refine ⟨A₀, fun A hA R x' hx' ξ hξ z x₀ hz hch => ?_⟩
  obtain ⟨c, hc, hev⟩ := hA₀ A hA R x' hx'
  have hξt := hξ.tendsto_atTop
  have hage := L.age_converges.comp hξt
  have hent := L.entropy_converges.comp hξt
  have hpot := L.tendsto_rowPotential_moving hz hξt
  have hcoord : Tendsto (fun j => ∑ a, y (L.subsequence (ξ j)) a (t (L.subsequence (ξ j)))
      (L.chart (ξ j) (z j)) ^ 2) atTop (𝓝 (∑ a, L.coordinate a x₀ ^ 2)) :=
    tendsto_finsetSum _ fun a _ => (L.tendsto_rowCoordinate_moving a hz hξt).pow 2
  have hlim := ((hage.const_mul 4).mul (hpot.sub hent)).sub hcoord
  have hge : c ≤ 4 * L.age * (L.potential x₀ - L.entropy) - ∑ a, L.coordinate a x₀ ^ 2 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [hξt.eventually hev, hch] with j hj hj'
    have hj2 := hj
    rw [← hj'.2] at hj2
    exact hj2
  linarith

/-- **(FarRow‴) over (FarPot‴) and (FarCoord‴).** Copy of
`weakBckwdsDevNoExpansionFarRow_of_children`. -/
theorem weakBckwdsDevNoExpansionFarRowEarly_of_children
    (hpot : WeakBckwdsDevNoExpansionFarPotentialLowerEarlyStatement.{u} E)
    (hy : WeakBckwdsDevNoExpansionFarCoordBoundEarlyStatement.{u} E) :
    WeakBckwdsDevNoExpansionFarRowEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨C, κ, hκ, hP⟩ := hpot n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₁, C₃, hY⟩ := hy n hdim h2n Y X D ε y U ψ hrows t ht L hL
  set M : ℝ := max 1 ((C + C₃ + 1) / κ) with hM
  refine ⟨max (max C A₁) (C + M), fun A hA R x' hx' => ⟨1, one_pos, ?_⟩⟩
  have hAC : C ≤ A := (le_max_left _ _).trans ((le_max_left _ _).trans hA)
  have hA₁ : A₁ ≤ A := (le_max_right _ _).trans ((le_max_left _ _).trans hA)
  have hAM : C + M ≤ A := (le_max_right _ _).trans hA
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMκ : C + C₃ + 1 ≤ κ * M := by
    have h := le_max_right 1 ((C + C₃ + 1) / κ)
    rw [← hM, div_le_iff₀ hκ] at h
    linarith
  have hsq : M ≤ (A - C) ^ 2 := by nlinarith
  have hκsq : C + C₃ + 1 ≤ κ * (A - C) ^ 2 :=
    hMκ.trans (mul_le_mul_of_nonneg_left hsq hκ.le)
  filter_upwards [hP A hAC R x' hx', hY A hA₁ R x' hx'] with i hi hyi
  linarith

variable (E) in
/-- **(FarPot‴-s) (FarPot‴) from (K1-a‴).** Copy, with `x'` early far, of
`weakBckwdsDevNoExpansionFarPotentialLower_of_concentration
(weakBckwdsDevNoExpansionFarKernelConcentration_of_massBall
(weakBckwdsDevFarKernelMassBall_of_children (K1-a‴) weakBckwdsDevFarPStarContainment))`
(`…FarPotentialLower_of_children hconc weakBckwdsDevRowGaussianCentre`, `…Concentration_of_children
hK1 weakBckwdsDevKernelMassBallBound`): ‴ copies of the concentration statement, of (K1)
`WeakBckwdsDevFarKernelMassBallStatement` and of their three closers; the proved leaves
`weakBckwdsDevRowGaussianCentre`, `weakBckwdsDevKernelMassBallBound`,
`weakBckwdsDevFarPStarContainment` are used as they are (far-ness at `t`, where needed, from
`weakBckwdsDev_eventually_far_of_earlyFar`). *Why true.* The frozen route with `x'` passed
through. Size 100–200 lines. -/
def WeakBckwdsDevNoExpansionFarPotentialLowerEarlyOfFlatBallStatement : Prop :=
  WeakBckwdsDevFarKernelFlatBallEarlyStatement.{u} E →
    WeakBckwdsDevNoExpansionFarPotentialLowerEarlyStatement.{u} E

variable (E) in
/-- **(FarCoord‴-s) (FarCoord‴) from (e12‴).** Copy, with `x'` early far, of
`weakBckwdsDevNoExpansionFarCoordBound_of_worldlineCurv_lipI
(weakBckwdsDevFarWorldlineCurv_of_farEarlyChart
(weakBckwdsDevNoExpansionFarEarlyChart_of_centreChart (e12‴)))
RicciFlow.Analysis.Manifold.riemannianLocalLipOfGradBound`: ‴ copies of the far-early-chart and
far-worldline-curvature statements and of the three closers. *Why true.* The frozen route with
`x'` passed through. Size 150–300 lines (split per closer if needed). -/
def WeakBckwdsDevNoExpansionFarCoordBoundEarlyOfCentreChartStatement : Prop :=
  WeakBckwdsDevFarCentreEarlyChartEarlyStatement.{u} E →
    WeakBckwdsDevNoExpansionFarCoordBoundEarlyStatement.{u} E

/-- **(FarLim‴-s) over (FarPot‴-s) and (FarCoord‴-s).** -/
theorem weakBckwdsDevNoExpansionFarLimitEarlyOfProducers_of_children
    (hP : WeakBckwdsDevNoExpansionFarPotentialLowerEarlyOfFlatBallStatement.{u} E)
    (hC : WeakBckwdsDevNoExpansionFarCoordBoundEarlyOfCentreChartStatement.{u} E) :
    WeakBckwdsDevNoExpansionFarLimitEarlyOfProducersStatement.{u} E := fun he12 hK1a =>
  weakBckwdsDevNoExpansionFarLimitEarly_of_row
    (weakBckwdsDevNoExpansionFarRowEarly_of_children (hP hK1a) (hC he12))

/-- **(sweep‴) over (Curv‴-s), (Cap‴-s) and (FarLim‴-s).** (NE‴) by
`weakBckwdsDevNoExpansionEarly''_of_children`; hDevWA by the top closer with the proved (0″),
(3), (4), (5). -/
theorem weakBckwdsDevEarlyFarSweepTerminal_of_children
    (hCurv : WeakBckwdsDevNoExpansionCurvEarlyOfProducersStatement.{u} E)
    (hCap : WeakBckwdsDevNoExpansionCaptureEarlyOfProducersStatement.{u} E)
    (hFar : WeakBckwdsDevNoExpansionFarLimitEarlyOfProducersStatement.{u} E) :
    WeakBckwdsDevEarlyFarSweepTerminalStatement.{u} E := fun he12 hWC2 hDK hK1a hFX hE =>
  let curv := hCurv he12 hWC2 hDK hFX
  weakBckwdsFlatDevelopmentWA_of_children_of_captureEarly weakBckwdsDevPointedLimit'' hE
    (weakBckwdsDevNoExpansionEarly''_of_children curv (hCap curv hWC2 hDK hFX) (hFar he12 hK1a))
    weakBckwdsDevChartsDevelop_ofProvedLeaves weakBckwdsDevGlue weakBckwdsDevSectorOpen

/-- **(T‴) over its open children after J690.** J666's glue
`weakBckwdsDevEarlyFarTerminalRewiring_of_openChildren` with (K1-a‴-s) filled and (sweep‴)
over (Curv‴-s), (Cap‴-s), (FarLim‴-s). -/
theorem weakBckwdsDevEarlyFarTerminalRewiring_of_openChildrenJ690
    (hSCF : WeakBckwdsDevStaticConeFarFlatEarlyOfFarPointStatement.{u} E)
    (hKPup : WeakBckwdsDevStaticConeFarMomentUpperEarlyOfFarPointStatement.{u} E)
    (hKPlo : WeakBckwdsDevStaticConeBaseMomentLowerEarlyOfFarPointStatement.{u} E)
    (hFX : WeakBckwdsDevStaticConeFarKernelEarlyOfMomentsStatement.{u} E)
    (he12 : WeakBckwdsDevFarCentreEarlyChartEarlyOfFarPointStatement.{u} E)
    (hDK : WeakBckwdsDevWideSlabCentreCurvEarlyOfStaticConeStatement.{u} E)
    (hCurv : WeakBckwdsDevNoExpansionCurvEarlyOfProducersStatement.{u} E)
    (hCap : WeakBckwdsDevNoExpansionCaptureEarlyOfProducersStatement.{u} E)
    (hFar : WeakBckwdsDevNoExpansionFarLimitEarlyOfProducersStatement.{u} E) :
    WeakBckwdsDevEarlyFarTerminalRewiringStatement.{u} E :=
  weakBckwdsDevEarlyFarTerminalRewiring_of_openChildren hSCF hKPup hKPlo hFX he12 hDK
    weakBckwdsDevFarKernelFlatBallEarly_of_staticConeEarly
    (weakBckwdsDevEarlyFarSweepTerminal_of_children hCurv hCap hFar)

/-- **(T‴) over the children still open after J677, J680 and J690.** (SC-F‴), (KP-up‴-s)
(J677), (FX‴-s), (e12‴-s) (J680), (WC2‴-s) (J666) and (K1-a‴-s) (here) are filled; open:
(KP-lo‴-s), (D-K‴-s) (J685), (Curv‴-s), (Cap‴-s), (FarPot‴-s), (FarCoord‴-s). -/
theorem weakBckwdsDevEarlyFarTerminalRewiring_of_remainingChildren
    (hKPlo : WeakBckwdsDevStaticConeBaseMomentLowerEarlyOfFarPointStatement.{u} E)
    (hDK : WeakBckwdsDevWideSlabCentreCurvEarlyOfStaticConeStatement.{u} E)
    (hCurv : WeakBckwdsDevNoExpansionCurvEarlyOfProducersStatement.{u} E)
    (hCap : WeakBckwdsDevNoExpansionCaptureEarlyOfProducersStatement.{u} E)
    (hFarPot : WeakBckwdsDevNoExpansionFarPotentialLowerEarlyOfFlatBallStatement.{u} E)
    (hFarCoord : WeakBckwdsDevNoExpansionFarCoordBoundEarlyOfCentreChartStatement.{u} E) :
    WeakBckwdsDevEarlyFarTerminalRewiringStatement.{u} E :=
  weakBckwdsDevEarlyFarTerminalRewiring_of_openChildrenJ690
    weakBckwdsDevStaticConeFarFlatEarlyOfFarPoint
    weakBckwdsDevStaticConeFarMomentUpperEarlyOfFarPoint
    hKPlo weakBckwdsDevStaticConeFarKernelEarly_of_moments
    weakBckwdsDevFarCentreEarlyChartEarly_of_farPointEarly hDK hCurv hCap
    (weakBckwdsDevNoExpansionFarLimitEarlyOfProducers_of_children hFarPot hFarCoord)

end RicciFlow.Bamler.Structure
