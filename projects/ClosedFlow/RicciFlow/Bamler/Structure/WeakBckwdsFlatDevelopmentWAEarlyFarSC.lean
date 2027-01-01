/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsFlatDevelopmentWAEarlyFarTerminal

/-! # (SC-F‴) and (KP-up‴-s): (SC‴) and (KP-up‴) from (FP‴) (job J677)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7186–7199 (static split cone limit), 7262–7283 (`Cl_x_pp_no_expansion`; lines 7270–7277
the far limit point, 7278–7283 pseudolocality).

Child 1 of J666's split of (T‴) (`WeakBckwdsFlatDevelopmentWAEarlyFarTerminal.lean`):
(SC-F‴) `WeakBckwdsDevStaticConeFarFlatEarlyOfFarPointStatement`, i.e. (FP‴) ⇒ (SC‴).

The frozen route (SC) ⇐ (FP) is `weakBckwdsDevStaticConeFarFlat_of_farPoint`
(`WeakBckwdsDevStaticConeFarPointSplit.lean:135`):

* (SCa-C) ⇐ (FP): `weakBckwdsDevStaticConeFarChart_of_children`
  (`WeakBckwdsDevStaticConeFarChartSplit.lean:227`) with the proved rescaling
  `wideSlabChartRescale`;
* (SCa-K) ⇐ (FP): `weakBckwdsDevStaticConeFarImageCurv_of_farPoint` (`…FarPointSplit.lean:102`);
* (SC-a) ⇐ (SCa-C) ∧ (SCa-K): J163's `weakBckwdsDevStaticConeFarChartCurv_of_children`;
* (SC) ⇐ (SC-a) ∧ (SC-P): J152's `weakBckwdsDevStaticConeFarFlat_of_children`, with the proved
  hypothesis-free (SC-P) `weakBckwdsDevPseudolocalFlatBall`.

This file copies the four proofs, each statement carrying the one extra hypothesis
`A₀ ≤ weakBckwdsDevEarlyKernelSeparation X s₀ z` of (FP‴). In both contradiction arguments the
bad far points `(s₀ₖ, zₖ)` are chosen together with their early separation, so (FP‴) applies
at exactly the hypothesis points; no repointing is needed. Only the generic proved helpers
`exists_wideSlabRescaleParams`, `wideSlabChartRescale`, `weakBckwdsDevDist_lt_of_chartControlled`
and `weakBckwdsDevPseudolocalFlatBall` are cited.

Child 2 of the same split, (KP-up‴-s)
`WeakBckwdsDevStaticConeFarMomentUpperEarlyOfFarPointStatement`, is proved in the last section,
by ‴ copies of (OA-C) ⇐ (OA-y) ∧ (FP), (OA-G′) ⇐ (OA-C), (OA-PD) ⇐ (OA-G′), (PD) ⇐ (OA-PD)
and (KP-up) ⇐ (PD).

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
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## The ‴ intermediate statements -/

variable (E) in
/-- **(SCa-C‴)** The frozen (SCa-C) `WeakBckwdsDevStaticConeFarChartStatement`
(`WeakBckwdsDevStaticConeFarChartCurvSplit.lean`) with the extra hypothesis
`A₀ ≤ weakBckwdsDevEarlyKernelSeparation X s₀ z`. Weaker than (SCa-C). -/
def WeakBckwdsDevStaticConeFarChartEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C η : ℝ, 0 < η → ∀ ρ : ℝ, 0 < ρ → ∃ A₀ : ℝ, ∀ D' : ℝ,
    ∀ᶠ k in atTop,
    ∀ s₀ ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
    ∀ z : (X (L.subsequence k)).data.M,
      A₀ ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint s₀)) →
      A₀ ≤ weakBckwdsDevEarlyKernelSeparation (X (L.subsequence k)) s₀ z →
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint s₀)) ≤ D' →
      (∀ j, |y (L.subsequence k) j s₀ z| ≤ C) →
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E (X (L.subsequence k)).data.M) ∞,
        Φ.source = Metric.ball 0 ρ ∧ Φ 0 = (z : ModelChanged E (X (L.subsequence k)).data.M) ∧
        ∀ s ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
          WideSlabChartControlled (X (L.subsequence k)) s η Φ

variable (E) in
/-- **(SCa-K‴)** The frozen (SCa-K) `WeakBckwdsDevStaticConeFarImageCurvStatement`
(`WeakBckwdsDevStaticConeFarChartCurvSplit.lean`) with the extra hypothesis
`A₀ ≤ weakBckwdsDevEarlyKernelSeparation X s₀ z`. Weaker than (SCa-K). -/
def WeakBckwdsDevStaticConeFarImageCurvEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C ε' : ℝ, 0 < ε' → ∀ lam : ℝ, 0 < lam → ∀ ρ : ℝ, 0 < ρ → ∃ A₀ : ℝ, ∀ D' : ℝ,
    ∀ᶠ k in atTop,
    ∀ s₀ ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
    ∀ z : (X (L.subsequence k)).data.M,
      A₀ ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint s₀)) →
      A₀ ≤ weakBckwdsDevEarlyKernelSeparation (X (L.subsequence k)) s₀ z →
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint s₀)) ≤ D' →
      (∀ j, |y (L.subsequence k) j s₀ z| ≤ C) →
      ∀ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E (X (L.subsequence k)).data.M) ∞,
        Φ.source = Metric.ball 0 ρ → Φ 0 = (z : ModelChanged E (X (L.subsequence k)).data.M) →
        WideSlabChartControlled (X (L.subsequence k)) s₀ lam Φ →
        ∀ s ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
          ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ρ,
            Real.sqrt (normSq0S ((X (L.subsequence k)).data.S.base.metric s) (Φ v) 4
              ((X (L.subsequence k)).data.S.base.rm04 s (Φ v))) ≤ ε'

variable (E) in
/-- **(SC-a‴)** The frozen (SC-a) `WeakBckwdsDevStaticConeFarChartCurvStatement`
(`WeakBckwdsDevStaticConeFarFlatSplit.lean`) with the extra hypothesis
`A₀ ≤ weakBckwdsDevEarlyKernelSeparation X s₀ z`. Weaker than (SC-a). -/
def WeakBckwdsDevStaticConeFarChartCurvEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C η : ℝ, 0 < η → ∀ ρ : ℝ, 0 < ρ → ∃ A₀ : ℝ, ∀ D' : ℝ,
    ∀ᶠ k in atTop,
    ∀ s₀ ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
    ∀ z : (X (L.subsequence k)).data.M,
      A₀ ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint s₀)) →
      A₀ ≤ weakBckwdsDevEarlyKernelSeparation (X (L.subsequence k)) s₀ z →
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint s₀)) ≤ D' →
      (∀ j, |y (L.subsequence k) j s₀ z| ≤ C) →
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E (X (L.subsequence k)).data.M) ∞,
        Φ.source = Metric.ball 0 ρ ∧ Φ 0 = (z : ModelChanged E (X (L.subsequence k)).data.M) ∧
        ∀ s ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
          WideSlabChartControlled (X (L.subsequence k)) s η Φ ∧
          ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ρ,
            Real.sqrt (normSq0S ((X (L.subsequence k)).data.S.base.metric s) (Φ v) 4
              ((X (L.subsequence k)).data.S.base.rm04 s (Φ v))) ≤ η

/-! ## The four copied proofs -/

/-- **(SCa-C‴) from (FP‴).** Copy of `weakBckwdsDevStaticConeFarChart_of_children` with the
proved (RS) `wideSlabChartRescale`: bad far points are chosen with their early separation and fed
to (FP‴) at radius `λρ` and precision `δ`; the rescaled chart is `η`-controlled. -/
theorem weakBckwdsDevStaticConeFarChartEarly_of_farPointEarly
    (hFP : WeakBckwdsDevStaticConeFarPointLimitEarlyStatement.{u} E) :
    WeakBckwdsDevStaticConeFarChartEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL C η hη ρ hρ
  obtain ⟨lam, δ, hlam, hδ, hδ1, hlo, hhi⟩ := exists_wideSlabRescaleParams hη
  obtain ⟨A₀, hA⟩ :=
    hFP n hdim h2n Y X D ε y U ψ hrows t ht L hL C (lam * ρ) (mul_pos hlam hρ)
  refine ⟨A₀, fun D' => ?_⟩
  by_contra hbad
  rw [Filter.not_eventually] at hbad
  obtain ⟨φ, hφ, hbadφ⟩ := Filter.extraction_of_frequently_atTop hbad
  simp only [not_forall, not_exists, not_and] at hbadφ
  choose s₀ hs₀ z hlo' hearly hup hy hno using hbadφ
  obtain ⟨φ', -, hconv⟩ := hA D' φ hφ s₀ z hs₀ hlo' hearly hup hy
  obtain ⟨k, Ψ, hsrc, h0, hctl, -⟩ := (hconv δ hδ hδ1).exists
  obtain ⟨Φ, hΦsrc, hΦ0, hband⟩ := wideSlabChartRescale (X (L.subsequence (φ (φ' k))))
    (Icc ((X (L.subsequence (φ (φ' k)))).time - 131) (t (L.subsequence (φ (φ' k)))))
    lam ρ δ hlam hρ Ψ hsrc fun s hs => (hctl s hs).1
  obtain ⟨s, hs, hns⟩ := hno (φ' k) Φ hΦsrc (hΦ0.trans h0)
  refine hns fun w hw v => ?_
  obtain ⟨h1, h2⟩ := hband s hs w hw v
  have hv : 0 ≤ ‖v‖ ^ 2 := by positivity
  exact ⟨(mul_le_mul_of_nonneg_right hlo hv).trans h1,
    h2.trans (mul_le_mul_of_nonneg_right hhi hv)⟩

/-- **(SCa-K‴) from (FP‴).** Copy of `weakBckwdsDevStaticConeFarImageCurv_of_farPoint`: bad far
points are chosen with their early separation; (FP‴) at radius `2 (1 + λ) ρ` and precision
`min ε 1` gives a chart with small curvature whose image contains the bad point. -/
theorem weakBckwdsDevStaticConeFarImageCurvEarly_of_farPointEarly
    (hFP : WeakBckwdsDevStaticConeFarPointLimitEarlyStatement.{u} E) :
    WeakBckwdsDevStaticConeFarImageCurvEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL C ε' hε' lam hlam ρ hρ
  obtain ⟨A₀, hA⟩ := hFP n hdim h2n Y X D ε y U ψ hrows t ht L hL C
    (2 * ((1 + lam) * ρ)) (by positivity)
  refine ⟨A₀, fun D' => ?_⟩
  by_contra hbad
  rw [Filter.not_eventually] at hbad
  obtain ⟨φ, hφ, hbadφ⟩ := Filter.extraction_of_frequently_atTop hbad
  simp only [not_forall, not_le, exists_prop] at hbadφ
  choose s₀ hs₀ z hlo hearly hup hy Φ hsrc h0 hctl s hs v hv hbig using hbadφ
  obtain ⟨φ', -, hconv⟩ := hA D' φ hφ s₀ z hs₀ hlo hearly hup hy
  obtain ⟨k, Ψ, -, -, hΨ, hcap⟩ :=
    (hconv (min ε' 1) (lt_min hε' one_pos) (min_le_right _ _)).exists
  have hd := weakBckwdsDevDist_lt_of_chartControlled hlam.le (Φ (φ' k)) (hsrc (φ' k))
    (hctl (φ' k)) (hv (φ' k))
  rw [h0 (φ' k)] at hd
  obtain ⟨u, hu, hΨu⟩ := hcap (Φ (φ' k) (v (φ' k))) (hd.trans_le (by linarith))
  have hsm := (hΨ (s (φ' k)) (hs (φ' k))).2 u hu
  rw [hΨu] at hsm
  exact (not_le.mpr (hbig (φ' k))) (hsm.trans (min_le_left _ _))

/-- **(SC-a‴) from (SCa-C‴) and (SCa-K‴).** Copy of J163's
`weakBckwdsDevStaticConeFarChartCurv_of_children`. -/
theorem weakBckwdsDevStaticConeFarChartCurvEarly_of_children
    (hC : WeakBckwdsDevStaticConeFarChartEarlyStatement.{u} E)
    (hK : WeakBckwdsDevStaticConeFarImageCurvEarlyStatement.{u} E) :
    WeakBckwdsDevStaticConeFarChartCurvEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL C η hη ρ hρ
  obtain ⟨A₁, h₁⟩ := hC n hdim h2n Y X D ε y U ψ hrows t ht L hL C η hη ρ hρ
  obtain ⟨A₂, h₂⟩ := hK n hdim h2n Y X D ε y U ψ hrows t ht L hL C η hη η hη ρ hρ
  refine ⟨max A₁ A₂, fun D' => ?_⟩
  filter_upwards [h₁ D', h₂ D'] with k hk₁ hk₂ s₀ hs₀ z hlo hearly hup hy
  obtain ⟨Φ, hsrc, h0, hctl⟩ := hk₁ s₀ hs₀ z (le_trans (le_max_left _ _) hlo)
    (le_trans (le_max_left _ _) hearly) hup hy
  exact ⟨Φ, hsrc, h0, fun s hs => ⟨hctl s hs,
    hk₂ s₀ hs₀ z (le_trans (le_max_right _ _) hlo) (le_trans (le_max_right _ _) hearly) hup hy
      Φ hsrc h0 (hctl s₀ hs₀) s hs⟩⟩

/-- **(SC‴) from (SC-a‴).** Copy of J152's `weakBckwdsDevStaticConeFarFlat_of_children` with the
proved hypothesis-free (SC-P) `weakBckwdsDevPseudolocalFlatBall`. -/
theorem weakBckwdsDevStaticConeFarFlatEarly_of_chartCurvEarly
    (hA : WeakBckwdsDevStaticConeFarChartCurvEarlyStatement.{u} E) :
    WeakBckwdsDevStaticConeFarFlatEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL C η hη ρ hρ
  obtain ⟨r₀, η₀, hr₀, hη₀, hPX⟩ := weakBckwdsDevPseudolocalFlatBall (E := E) η hη ρ hρ
  obtain ⟨A₁, h₁⟩ := hA n hdim h2n Y X D ε y U ψ hrows t ht L hL C η hη ρ hρ
  obtain ⟨A₂, h₂⟩ := hA n hdim h2n Y X D ε y U ψ hrows t ht L hL C η₀ hη₀ r₀ hr₀
  refine ⟨max A₁ A₂, fun D' => ?_⟩
  filter_upwards [h₁ D', h₂ D',
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop 131)]
    with k hk₁ hk₂ hwin s₀ hs₀ z hlo hearly hup hy
  obtain ⟨Φ, hsrc, h0, hctl⟩ := hk₁ s₀ hs₀ z (le_trans (le_max_left _ _) hlo)
    (le_trans (le_max_left _ _) hearly) hup hy
  obtain ⟨Φ', hsrc', h0', hctl'⟩ := hk₂ s₀ hs₀ z (le_trans (le_max_right _ _) hlo)
    (le_trans (le_max_right _ _) hearly) hup hy
  have hts := ht (L.subsequence k)
  have hreg : Icc ((X (L.subsequence k)).time - 131) (X (L.subsequence k)).time ⊆
      (X (L.subsequence k)).domain.regular := fun s hs =>
    hrows.regular _ ⟨by linarith [hrows.kernel_start (L.subsequence k), hs.1], hs.2⟩
  exact ⟨⟨Φ, hsrc, h0, fun s hs => (hctl s hs).1⟩,
    hPX (X (L.subsequence k)) hreg (t (L.subsequence k))
      ⟨by linarith [hts.2], by linarith [hts.1]⟩ z Φ' hsrc' h0' hctl'⟩

/-! ## (SC-F‴) -/

/-- **(SC-F‴) `WeakBckwdsDevStaticConeFarFlatEarlyOfFarPointStatement`, PROVED**: (SCa-C‴) and
(SCa-K‴) from (FP‴), glued to (SC-a‴), then (SC‴) with the proved (SC-P). -/
theorem weakBckwdsDevStaticConeFarFlatEarlyOfFarPoint :
    WeakBckwdsDevStaticConeFarFlatEarlyOfFarPointStatement.{u} E := fun hFP =>
  weakBckwdsDevStaticConeFarFlatEarly_of_chartCurvEarly
    (weakBckwdsDevStaticConeFarChartCurvEarly_of_children
      (weakBckwdsDevStaticConeFarChartEarly_of_farPointEarly hFP)
      (weakBckwdsDevStaticConeFarImageCurvEarly_of_farPointEarly hFP))

/-! ## (KP-up‴-s): (KP-up‴) from (FP‴)

The frozen route is `weakBckwdsDevStaticConeFarMomentUpper_of_poleDrift` ∘
`weakBckwdsDevStaticConeFarPoleDrift_of_secondMoment weakBckwdsDevOffAxisPoleSecondMoment`, i.e.
(KP-up) ⇐ (PD) ⇐ (OA-PD) ⇐ (OA-G′) ⇐ (OA-C) ⇐ (OA-y) ∧ (FP). Each ‴ statement below is the frozen
one with the extra hypothesis `A₀ ≤ weakBckwdsDevEarlyKernelSeparation X t q` at the off-axis
point `q` (or, for (PD‴), with `x'` far at `T - 133`). In (PD‴) ⇐ (OA-PD‴) the point `q` has
`∫ d_t(q, ·) dν_{x', T; t} ≤ C₀`, so its early separation is `≥ A - C₀` by
`weakBckwdsDevEarlyKernelSeparation_ge_of_earlyFar`, and `x'` is far at `t` by
`weakBckwdsDevKernelFar_of_earlier`. (OA-y) is the proved
`weakBckwdsDevOffAxisCoordBound_of_goodPoint (weakBckwdsDevOffAxisGoodPoint_of_secondMoment
weakBckwdsDevOffAxisPoleSecondMoment)`. -/

variable (E) in
/-- **(OA-C‴)** The frozen (OA-C) `WeakBckwdsDevOffAxisEarlyChartStatement`
(`WeakBckwdsDevOffAxisCurvFlatProof.lean`) with the extra hypothesis
`A₀ ≤ weakBckwdsDevEarlyKernelSeparation X t q`. Weaker than (OA-C). -/
def WeakBckwdsDevOffAxisEarlyChartEarlyStatement : Prop :=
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
      A₀ ≤ weakBckwdsDevEarlyKernelSeparation (X (L.subsequence k)) (t (L.subsequence k)) q →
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

variable (E) in
/-- **(OA-G′‴)** The frozen (OA-G′) `WeakBckwdsDevOffAxisCurvFlatStatement` with the extra
hypothesis `A₀ ≤ weakBckwdsDevEarlyKernelSeparation X t q`. Weaker than (OA-G′). -/
def WeakBckwdsDevOffAxisCurvFlatEarlyStatement : Prop :=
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
      A₀ ≤ weakBckwdsDevEarlyKernelSeparation (X (L.subsequence k)) (t (L.subsequence k)) q →
      WeakBckwdsDevCurvFlatAt (X (L.subsequence k)) (t (L.subsequence k)) q η ρ

variable (E) in
/-- **(OA-PD‴)** The frozen (OA-PD) `WeakBckwdsDevOffAxisPoleDriftStatement` with the extra
hypothesis `A₀ ≤ weakBckwdsDevEarlyKernelSeparation X t q`. Weaker than (OA-PD). -/
def WeakBckwdsDevOffAxisPoleDriftEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ Cy : ℝ, ∃ B A₀ : ℝ, ∀ D' : ℝ, ∀ᶠ k in atTop,
    ∀ s₀ ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
    ∀ q : (X (L.subsequence k)).data.M,
      WeakBckwdsDevOffAxisAt (X (L.subsequence k)) (y (L.subsequence k))
        (t (L.subsequence k)) A₀ D' Cy q →
      A₀ ≤ weakBckwdsDevEarlyKernelSeparation (X (L.subsequence k)) (t (L.subsequence k)) q →
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (t (L.subsequence k)) q s₀)) ≤ B

variable (E) in
/-- **(PD‴)** The frozen (PD) `WeakBckwdsDevStaticConeFarPoleDriftStatement`
(`WeakBckwdsDevStaticConeFarMomentUpperProof.lean`) with `x'` far at `T - 133` instead of at
`t`. Weaker than (PD) on rows with `D ≥ 133` (`weakBckwdsDevKernelFar_of_earlier`). -/
def WeakBckwdsDevStaticConeFarPoleDriftEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C₀ : ℝ, ∃ B A₁ : ℝ, ∀ A : ℝ, A₁ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧ ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ᶠ k in atTop,
    ∀ s₀ ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
    ∀ q : (X (L.subsequence k)).data.M,
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) (t (L.subsequence k)) q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (x' (L.subsequence k)) (t (L.subsequence k)))) ≤ C₀ →
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (t (L.subsequence k)) q s₀)) ≤ B

/-- **(OA-C‴) from (FP‴).** Copy of `weakBckwdsDevOffAxisEarlyChart_of_children` with the proved
(OA-y): bad off-axis points are chosen with their early separation and fed to (FP‴) at
`s₀ = t`. -/
theorem weakBckwdsDevOffAxisEarlyChartEarly_of_farPointEarly
    (hFP : WeakBckwdsDevStaticConeFarPointLimitEarlyStatement.{u} E) :
    WeakBckwdsDevOffAxisEarlyChartEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ h t ht L hL Cy δ r₀ hδ hδ1 hr₀
  obtain ⟨C, hC⟩ := weakBckwdsDevOffAxisCoordBound_of_goodPoint
    (weakBckwdsDevOffAxisGoodPoint_of_secondMoment weakBckwdsDevOffAxisPoleSecondMoment)
    n hdim h2n Y X D ε y U ψ h t ht Cy
  obtain ⟨A₀, hA₀⟩ := hFP n hdim h2n Y X D ε y U ψ h t ht L hL C r₀ hr₀
  refine ⟨A₀, fun D' => ?_⟩
  have hσ : Tendsto L.subsequence atTop atTop := L.strictMono.tendsto_atTop
  by_contra hbad
  rw [Filter.not_eventually] at hbad
  obtain ⟨φ, hφ, hφP⟩ :=
    Filter.extraction_of_frequently_atTop ((hσ.eventually (hC A₀ D')).and_frequently hbad)
  choose q hq using fun k => not_forall.mp (hφP k).2
  have hqo : ∀ k, WeakBckwdsDevOffAxisAt (X (L.subsequence (φ k))) (y (L.subsequence (φ k)))
      (t (L.subsequence (φ k))) A₀ D' Cy (q k) := fun k => (not_imp.mp (hq k)).1
  have hqe : ∀ k, A₀ ≤ weakBckwdsDevEarlyKernelSeparation (X (L.subsequence (φ k)))
      (t (L.subsequence (φ k))) (q k) := fun k => (not_imp.mp (not_imp.mp (hq k)).2).1
  obtain ⟨φ', -, hconv⟩ := hA₀ D' φ hφ (fun k => t (L.subsequence (φ k))) q
    (fun k => ⟨by linarith [(ht (L.subsequence (φ k))).2], le_rfl⟩)
    (fun k => (hqo k).1) hqe (fun k => (hqo k).2.1) (fun k j => (hφP k).1 (q k) (hqo k) j)
  obtain ⟨k, Ψ, hsrc, h0, hctl, -⟩ := (hconv δ hδ hδ1).exists
  exact (not_imp.mp (not_imp.mp (hq (φ' k))).2).2 ⟨Ψ, hsrc, h0, hctl⟩

/-- **(OA-G′‴) from (OA-C‴).** Copy of `weakBckwdsDevOffAxisCurvFlat_of_earlyChart`, with the
proved (SC-P) `weakBckwdsDevPseudolocalFlatBall` and rescaling `wideSlabChartRescale'`. -/
theorem weakBckwdsDevOffAxisCurvFlatEarly_of_earlyChartEarly
    (hC : WeakBckwdsDevOffAxisEarlyChartEarlyStatement.{u} E) :
    WeakBckwdsDevOffAxisCurvFlatEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy η ρ hη
  obtain ⟨r₀, η₀, hr₀, hη₀, hP⟩ :=
    weakBckwdsDevPseudolocalFlatBall (E := E) η hη (max ρ 1) (by positivity)
  obtain ⟨lam, δ, hlam, hδ, hδ1, hδη, hblo, hbhi⟩ := exists_wideSlabRescaleParams' hη₀
  obtain ⟨A₀, hA⟩ :=
    hC n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy δ (lam * r₀) hδ hδ1 (mul_pos hlam hr₀)
  refine ⟨A₀, fun D' => ?_⟩
  filter_upwards [hA D',
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop 131)]
    with k hk hwin q hq hearly
  obtain ⟨Ψ, hsrc, h0, hctl⟩ := hk q hq hearly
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

/-- **(OA-PD‴) from (OA-G′‴).** Copy of `weakBckwdsDevOffAxisPoleDrift_of_curvFlat`, with the
proved (OA-H′) `weakBckwdsDevCurvFlatPoleDrift`. -/
theorem weakBckwdsDevOffAxisPoleDriftEarly_of_curvFlatEarly
    (hG : WeakBckwdsDevOffAxisCurvFlatEarlyStatement.{u} E) :
    WeakBckwdsDevOffAxisPoleDriftEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  obtain ⟨η, ρ, B₀, hη, hH'⟩ := weakBckwdsDevCurvFlatPoleDrift (E := E) n hdim
  obtain ⟨A₀, hG'⟩ := hG n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy η ρ hη
  refine ⟨B₀, A₀, fun D' => ?_⟩
  filter_upwards [hG' D',
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop 131)]
    with k hk hwin s₀ hs₀ q hq hearly
  have has : (X (L.subsequence k)).kernelStart ≤ s₀ := by
    linarith [hrows.kernel_start (L.subsequence k), hs₀.1]
  exact hH' (X (L.subsequence k)) (hrows.regular _) (t (L.subsequence k)) s₀ q has hs₀.2
    (by linarith [(ht (L.subsequence k)).1]) hs₀.1 (hk q hq hearly)

/-- **(PD‴) from (OA-PD‴).** Copy of `weakBckwdsDevStaticConeFarPoleDrift_of_offAxis`. `x'` is
far at `t` by `weakBckwdsDevKernelFar_of_earlier` (eventually `D ≥ 133`), and `q`, with
`∫ d_t(q, ·) dν_{x', T; t} ≤ C₀`, has early separation `≥ A - C₀ ≥ A₀` by
`weakBckwdsDevEarlyKernelSeparation_ge_of_earlyFar`. -/
theorem weakBckwdsDevStaticConeFarPoleDriftEarly_of_offAxisEarly
    (hOA : WeakBckwdsDevOffAxisPoleDriftEarlyStatement.{u} E) :
    WeakBckwdsDevStaticConeFarPoleDriftEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL C₀
  obtain ⟨B, A₀, hOA'⟩ := hOA n hdim h2n Y X D ε y U ψ hrows t ht L hL (max C₀ 0)
  refine ⟨B, A₀ + C₀, fun A hA R x' hx' => ?_⟩
  filter_upwards [hOA' (C₀ + R), L.strictMono.tendsto_atTop.eventually hx',
    L.strictMono.tendsto_atTop.eventually (hrows.eventually_slice ht),
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop 133)]
    with k hk hfar0 hsl hwin s₀ hs₀ q hq
  obtain ⟨hR, hfarE, hy⟩ := hfar0
  have hstart := hrows.kernel_start (L.subsequence k)
  have hts := ht (L.subsequence k)
  have has : (X (L.subsequence k)).kernelStart ≤ (X (L.subsequence k)).time - 133 := by
    linarith
  have hearly := weakBckwdsDevEarlyKernelSeparation_ge_of_earlyFar (X (L.subsequence k))
    (hrows.regular _) has (by linarith [hts.2]) (by linarith [hts.1]) hfarE hq
  obtain ⟨h, hlip, hsep⟩ := weakBckwdsDevKernelFar_of_earlier (X (L.subsequence k))
    (s := t (L.subsequence k)) (hrows.regular _) has (by linarith [hts.2]) (by linarith [hts.1])
    hfarE
  have hKR := integral_sub_le_pivot_add_of_lipschitz (X (L.subsequence k)) (t (L.subsequence k))
    (conjugateKernelProbability (X (L.subsequence k)).data.S.base.metric
      (X (L.subsequence k)).kernel (X (L.subsequence k)).isKernel hsl.1 hsl.2 le_rfl
      (x' (L.subsequence k)))
    (conjugateKernelProbability (X (L.subsequence k)).data.S.base.metric
      (X (L.subsequence k)).kernel (X (L.subsequence k)).isKernel hsl.1 hsl.2 le_rfl
      (X (L.subsequence k)).data.basepoint) q h hlip
  simp only [coe_conjugateKernelProbability] at hKR
  have hbase := integral_weakBckwdsDevDist_base_le_pole_add (X (L.subsequence k))
    (hrows.regular _) hsl.1 hsl.2 (x' (L.subsequence k)) q
  refine hk s₀ hs₀ q ⟨by linarith, by linarith, x' (L.subsequence k),
    (X (L.subsequence k)).time, hsl.2, le_rfl, fun j => ?_, hq.trans (le_max_left _ _)⟩
    (by linarith)
  rw [hy j, abs_zero]
  exact le_max_right _ _

/-- **(KP-up‴) from (PD‴).** Copy of `weakBckwdsDevStaticConeFarMomentUpper_of_poleDrift`, with
the proved row-level step `integral_weakBckwdsDevDist_le_poleDrift_add`. -/
theorem weakBckwdsDevStaticConeFarMomentUpperEarly_of_poleDriftEarly
    (hPD : WeakBckwdsDevStaticConeFarPoleDriftEarlyStatement.{u} E) :
    WeakBckwdsDevStaticConeFarMomentUpperEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL C₀
  obtain ⟨B, A₁, hPD'⟩ := hPD n hdim h2n Y X D ε y U ψ hrows t ht L hL C₀
  refine ⟨B + C₀, A₁, fun A hA R x' hx' => ?_⟩
  filter_upwards [hPD' A hA R x' hx',
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop 131)]
    with k hk hwin s₀ hs₀ q hq
  have hts := ht (L.subsequence k)
  have has : (X (L.subsequence k)).kernelStart ≤ s₀ := by
    linarith [hrows.kernel_start (L.subsequence k), hs₀.1]
  have hrow := integral_weakBckwdsDevDist_le_poleDrift_add (X (L.subsequence k))
    (hrows.regular _) has hs₀.2 (by linarith [hts.1]) (x' (L.subsequence k)) q
  linarith [hk s₀ hs₀ q hq]

/-- **(KP-up‴-s) `WeakBckwdsDevStaticConeFarMomentUpperEarlyOfFarPointStatement`, PROVED**:
(OA-C‴) ⇐ (FP‴), then (OA-G′‴), (OA-PD‴), (PD‴) and (KP-up‴). -/
theorem weakBckwdsDevStaticConeFarMomentUpperEarlyOfFarPoint :
    WeakBckwdsDevStaticConeFarMomentUpperEarlyOfFarPointStatement.{u} E := fun hFP =>
  weakBckwdsDevStaticConeFarMomentUpperEarly_of_poleDriftEarly
    (weakBckwdsDevStaticConeFarPoleDriftEarly_of_offAxisEarly
      (weakBckwdsDevOffAxisPoleDriftEarly_of_curvFlatEarly
        (weakBckwdsDevOffAxisCurvFlatEarly_of_earlyChartEarly
          (weakBckwdsDevOffAxisEarlyChartEarly_of_farPointEarly hFP))))

end RicciFlow.Bamler.Structure
