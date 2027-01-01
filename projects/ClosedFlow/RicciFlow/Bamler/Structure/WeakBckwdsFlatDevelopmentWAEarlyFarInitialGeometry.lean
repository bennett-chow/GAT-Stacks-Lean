/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsFlatDevelopmentWAEarlyFarWideSlab
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionRowSliceChartProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCurvBallInitialGeometryProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCurvPastWideProof

/-! # (IG‴-s) PROVED, and the closed (Curv‴-s), (Cap‴-s), (T‴) (job J724)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`
(lines 7240–7290), with the far points `x'` far at `T - 133` (`Cl_x_p_i_existence` with
`t* = T - 133`, lines 7213–7238).

Target: J702's leaf (IG‴-s)
`WeakBckwdsDevNoExpansionCurvBallInitialGeometryEarlyOfProducersStatement`
(`WeakBckwdsFlatDevelopmentWAEarlyFarCurv.lean:417`), the copy, with `x'` early far, of
`weakBckwdsDevNoExpansionCurvBallInitialGeometry_of_children
(weakBckwdsDevNoExpansionCurvBallSliceChart_of_centreChart (e12))
(weakBckwdsDevNoExpansionCurvPastWide_of_slab_widePotential hPWS hPWP)`.

Copies here (each closer uses `x'`'s far-ness only by passing it to its children):

* (IG-PW‴) `WeakBckwdsDevNoExpansionCurvPastWideEarlyStatement` and
  `weakBckwdsDevNoExpansionCurvPastWideEarly_of_children`, verbatim copy of
  `weakBckwdsDevNoExpansionCurvPastWide_of_children` over J710's (PW-R‴) and (PW-P‴);
* (IG-SC‴) `WeakBckwdsDevNoExpansionCurvBallSliceChartEarlyStatement` and
  `weakBckwdsDevNoExpansionCurvBallSliceChartEarly_of_children`, verbatim copy of
  `weakBckwdsDevNoExpansionCurvBallSliceChart_of_children` over J709's (SC-E‴) and the proved,
  `x'`-free (SC-R) `weakBckwdsDevNoExpansionRowSliceChart`, with the proved pseudolocality
  (SC-P) `weakBckwdsDevPseudolocalFlatBall`;
* (IG‴) closer `weakBckwdsDevNoExpansionCurvBallInitialGeometryEarly_of_children`, verbatim copy
  of `weakBckwdsDevNoExpansionCurvBallInitialGeometry_of_children` (proved generic
  `initialGeometryOfControlledChart`, `ricciFlowPointwiseMetricDrift`).

Then (IG‴-s) `weakBckwdsDevNoExpansionCurvBallInitialGeometryEarlyOfProducers` with J709's
`weakBckwdsDevNoExpansionFarEarlyChartEarly_of_centreChartEarly` and J710's (PW-S‴-s), (PW-P‴-s);
(Curv‴-s) `weakBckwdsDevNoExpansionCurvEarlyOfProducers` (J702 glue with J710's (Rad‴-s),
(Pot‴-s)); (Cap‴-s) `weakBckwdsDevNoExpansionCaptureEarlyOfProducers` (J709 glue with J710's
(CapP‴-s)); (T‴) `weakBckwdsDevEarlyFarTerminalRewiring` (J709 glue), with no binders; and the
hDevWA top closer `weakBckwdsFlatDevelopmentWA_of_bandSevenLeavesEarlyFar`, J656's
`weakBckwdsFlatDevelopmentWA_of_bandEightLeavesEarlyFar` with (T‴) filled.

Nothing here uses hstar, `NashRow*`, `hessTensorAt`, `Box216BridgeTransport`, hDevWA, a spine
box, `d_s|ℛ = d_g`, a single-circle link or time-shift invariance. No frozen statement changes.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Geometry.ModelChange
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (IG-PW‴) over (PW-R‴) and (PW-P‴) -/

variable (E) in
/-- **(IG-PW‴)** The frozen (IG-PW) `WeakBckwdsDevNoExpansionCurvPastWideStatement`
(`WeakBckwdsDevNoExpansionCurvBallInitialGeometryProof.lean:146`) with `x'` far at `T - 133`
instead of at `t`. -/
def WeakBckwdsDevNoExpansionCurvPastWideEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ϱ : ℝ,
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧
        ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ σ : ℝ, σ ∈ Ioo (0 : ℝ) 1 → ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ∀ s ∈ Icc ((X (L.subsequence i)).time - 100) ((X (L.subsequence i)).time - σ),
      ∀ z : (X (L.subsequence i)).data.M,
        weakBckwdsDevDist (X (L.subsequence i)) (X (L.subsequence i)).time
          (x' (L.subsequence i)) z < ϱ →
        weakBckwdsDevRmNorm (X (L.subsequence i)) s z ≤ η

/-- **(IG-PW‴) over (PW-R‴) and (PW-P‴).** Verbatim copy of
`weakBckwdsDevNoExpansionCurvPastWide_of_children`: bad points along a subsequence carry the
floors of (PW-R‴) and (PW-P‴); along an `𝔽`-limit of the rows the generic step
`limitRowFloorPoints_exists_curvature_le_of_flat` with the proved flatness
`weakBckwdsDevFlatLimitCharts` gives a bad point with `|Rm| ≤ η / 2`. -/
theorem weakBckwdsDevNoExpansionCurvPastWideEarly_of_children
    (hrad : WeakBckwdsDevNoExpansionCurvPastWideRadiusEarlyStatement.{u} E)
    (hpot : WeakBckwdsDevNoExpansionCurvPastWidePotentialEarlyStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvPastWideEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL ϱ
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨A₁, h₁⟩ := hrad n hdim h2n Y X D ε y U ψ hrows t ht L hL ϱ
  obtain ⟨A₂, h₂⟩ := hpot n hdim h2n Y X D ε y U ψ hrows t ht L hL ϱ
  refine ⟨max A₁ A₂, fun A hA R x' hx' σ hσ η hη => ?_⟩
  by_contra hne
  rw [Filter.not_eventually] at hne
  obtain ⟨κ₀, hκ₀, hbad⟩ := Filter.extraction_of_frequently_atTop hne
  have hσ0 : Tendsto (fun k => L.subsequence (κ₀ k)) atTop atTop :=
    (L.strictMono.comp hκ₀).tendsto_atTop
  obtain ⟨N₀, hN₀⟩ :=
    eventually_atTop.mp (hσ0.eventually (hrows.window_tendsto.eventually_gt_atTop 1))
  set ξ : ℕ → ℕ := fun k => κ₀ (k + N₀) with hξdef
  have hξ : StrictMono ξ := fun a b hab => hκ₀ (by omega)
  have hD : ∀ j, 1 < D (L.subsequence (ξ j)) := fun j => hN₀ (j + N₀) (by omega)
  have hbad' : ∀ j, ∃ s ∈ Icc ((X (L.subsequence (ξ j))).time - 100)
      ((X (L.subsequence (ξ j))).time - σ), ∃ z : (X (L.subsequence (ξ j))).data.M,
      weakBckwdsDevDist (X (L.subsequence (ξ j))) (X (L.subsequence (ξ j))).time
        (x' (L.subsequence (ξ j))) z < ϱ ∧
      η < weakBckwdsDevRmNorm (X (L.subsequence (ξ j))) s z := by
    intro j
    have h := hbad (j + N₀)
    push Not at h
    exact h
  choose s hs z hz hzbad using hbad'
  obtain ⟨ρ₁, hρ₁, hfl₁⟩ := h₁ A ((le_max_left _ _).trans hA) R x' hx' σ hσ ξ hξ hD
  obtain ⟨ρ₂, hρ₂, hfl₂⟩ := h₂ A ((le_max_right _ _).trans hA) R x' hx' σ hσ ξ hξ hD
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hfl₁.and hfl₂)
  have hage : ∀ j, (X (L.subsequence (ξ j))).time - s j ∈ Icc σ 100 := fun j =>
    ⟨by linarith [(hs j).2], by linarith [(hs j).1]⟩
  have hρ : 0 < min ρ₁ ρ₂ := lt_min hρ₁ hρ₂
  have hfloor : ∀ j, N₁ ≤ j → (weakBckwdsDevSlabRows hrows L hξ hD j).RegularScaleFloor'
      ((X (L.subsequence (ξ j))).time - s j) (min ρ₁ ρ₂) (z j) := by
    intro j hj
    obtain ⟨h1, h2⟩ := hN₁ j hj
    exact ⟨(ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (h1 _ (hage j) (z j) (hz j)),
      (h2 _ (hage j) (z j) (hz j)).trans (inv_anti₀ hρ (min_le_right _ _))⟩
  have htol := (hrows.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  obtain ⟨φ₁, -, Rf, C, hlim⟩ := limitRowSubseqSlabLimit (E := E) Y
    (weakBckwdsDevSlabRows hrows L hξ hD) htol (fun k => k + N₁)
    (fun _ _ hab => Nat.add_lt_add_right hab N₁)
  obtain ⟨k, hk⟩ := limitRowFloorPoints_exists_curvature_le_of_flat htol hlim
    (fun c s' hs' hs0 q' => weakBckwdsDevFlatLimitCharts (E := E) n hdim h2n Y _ _ _ _ _ _
      (hrows.comp (L.strictMono.comp hξ).tendsto_atTop) hD _ Rf C hlim c s' hs' hs0 q')
    hσ.1 hρ (b := 100)
    (α := fun k => (X (L.subsequence (ξ (φ₁ k + N₁)))).time - s (φ₁ k + N₁))
    (fun k => hage _) (x := fun k => z (φ₁ k + N₁))
    (fun k => hfloor (φ₁ k + N₁) (Nat.le_add_left _ _)) (half_pos hη)
  have e : (X (L.subsequence (ξ (φ₁ k + N₁)))).time -
      ((X (L.subsequence (ξ (φ₁ k + N₁)))).time - s (φ₁ k + N₁)) = s (φ₁ k + N₁) := by ring
  have hk' : weakBckwdsDevRmNorm (X (L.subsequence (ξ (φ₁ k + N₁)))) (s (φ₁ k + N₁))
      (z (φ₁ k + N₁)) ≤ η / 2 := by
    unfold weakBckwdsDevRmNorm
    rw [← e]
    exact hk
  linarith [hzbad (φ₁ k + N₁)]

/-! ## (IG-SC‴) over (SC-E‴) and the proved (SC-R) -/

variable (E) in
/-- **(IG-SC‴)** The frozen (IG-SC) `WeakBckwdsDevNoExpansionCurvBallSliceChartStatement`
(`WeakBckwdsDevNoExpansionCurvBallInitialGeometryProof.lean:83`) with `x'` far at `T - 133`
instead of at `t`. -/
def WeakBckwdsDevNoExpansionCurvBallSliceChartEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ η : ℝ, 0 < η → η < 1 →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧
        ∀ j, y i j (X i).time (x' i) = 0) →
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ Ioc (0 : ℝ) r₀, ∀ t₂ ∈ Ioo (-1 : ℝ) 0,
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop,
      ∀ z : (X (L.subsequence i)).data.M,
        weakBckwdsDevDist (X (L.subsequence i)) (X (L.subsequence i)).time
          (x' (L.subsequence i)) z < 10 →
        ∀ σ ∈ Icc ((X (L.subsequence i)).time + t₂ / 2) (X (L.subsequence i)).time,
        ∀ q : (X (L.subsequence i)).data.M,
          riemannianEDistOf ((X (L.subsequence i)).data.S.base.metric σ) z q ≤
            ENNReal.ofReal ρ →
          ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
              (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
              (ModelChanged E (X (L.subsequence i)).data.M) ∞,
            Φ.source = Metric.ball 0 (3 * r) ∧
            Φ 0 = (q : ModelChanged E (X (L.subsequence i)).data.M) ∧
            (∀ w ∈ Φ.source, ∃ w' : (X (L.subsequence i)).data.M,
              Φ w = (w' : ModelChanged E (X (L.subsequence i)).data.M) ∧
              weakBckwdsDevDist (X (L.subsequence i)) (X (L.subsequence i)).time
                (x' (L.subsequence i)) w' < 20) ∧
            ∀ w ∈ Φ.source, ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
              (1 - η) ^ 2 * ‖v‖ ^ 2 ≤
                (modelChangedMetric ((X (L.subsequence i)).data.S.base.metric
                  (t (L.subsequence i)))).inner (Φ w)
                  (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
                    (𝓡 (Module.finrank ℝ E)) Φ w v)
                  (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
                    (𝓡 (Module.finrank ℝ E)) Φ w v) ∧
              (modelChangedMetric ((X (L.subsequence i)).data.S.base.metric
                  (t (L.subsequence i)))).inner (Φ w)
                  (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
                    (𝓡 (Module.finrank ℝ E)) Φ w v)
                  (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
                    (𝓡 (Module.finrank ℝ E)) Φ w v) ≤ (1 + η) ^ 2 * ‖v‖ ^ 2

/-- **(IG-SC‴) over (SC-E‴) and (SC-R).** Verbatim copy of
`weakBckwdsDevNoExpansionCurvBallSliceChart_of_children`, with the proved pseudolocality (SC-P)
`weakBckwdsDevPseudolocalFlatBall`: (SC-R) at `(η, C₀)`, (SC-P) at `(κ, ρ₁)`, (SC-E‴) at
`(η_P, r_P)` and at `(η₁, r₁)`. -/
theorem weakBckwdsDevNoExpansionCurvBallSliceChartEarly_of_children
    (hE : WeakBckwdsDevNoExpansionFarEarlyChartEarlyStatement.{u} E)
    (hR : WeakBckwdsDevNoExpansionRowSliceChartStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvBallSliceChartEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ h t ht L hL η hη hη1
  obtain ⟨C₀, hC₀⟩ := hE n hdim h2n Y X D ε y U ψ h t ht L hL
  obtain ⟨κ, ρ₁, η₁, r₁, hκ, hρ₁, hη₁, hr₁, r₀, hr₀, hrest⟩ := hR η hη hη1 C₀
  obtain ⟨rP, ηP, hrP, hηP, hP⟩ := weakBckwdsDevPseudolocalFlatBall (E := E) κ hκ ρ₁ hρ₁
  obtain ⟨A₁, hA₁⟩ := hC₀ ηP hηP rP hrP
  obtain ⟨A₂, hA₂⟩ := hC₀ η₁ hη₁ r₁ hr₁
  refine ⟨max A₁ A₂, fun A hA R x' hx' => ⟨r₀, hr₀, fun r hr t₂ ht₂ => ?_⟩⟩
  obtain ⟨ρ, hρ, hrow⟩ := hrest r hr t₂ ht₂
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hA₁ A (le_trans (le_max_left _ _) hA) R x' hx',
    hA₂ A (le_trans (le_max_right _ _) hA) R x' hx',
    L.strictMono.tendsto_atTop.eventually (h.window_tendsto.eventually_ge_atTop 131)]
    with i hi₁ hi₂ hwin z hz σ hσ q hq
  obtain ⟨z₁, Φ₁, hs₁, h0₁, hctl₁, hd₁⟩ := hi₁
  obtain ⟨z₂, Φ₂, hs₂, h0₂, hctl₂, hd₂⟩ := hi₂
  have hts := ht (L.subsequence i)
  have hreg : Icc ((X (L.subsequence i)).time - 131) (X (L.subsequence i)).time ⊆
      (X (L.subsequence i)).domain.regular := fun s hs =>
    h.regular _ ⟨by linarith [h.kernel_start (L.subsequence i), hs.1], hs.2⟩
  have ht₀ : t (L.subsequence i) ∈
      Icc ((X (L.subsequence i)).time - 2) ((X (L.subsequence i)).time - 1) :=
    ⟨by linarith [hts.2], by linarith [hts.1]⟩
  have hcurv := hP (X (L.subsequence i)) hreg (t (L.subsequence i)) ht₀ z₁ Φ₁ hs₁ h0₁ hctl₁
  have hctl₂' := (hctl₂ (t (L.subsequence i)) ⟨by linarith [hts.2], le_rfl⟩).1
  obtain ⟨Ψ, hΨs, hΨ0, hΨimg, hΨc⟩ := hrow (X (L.subsequence i)) hreg (t (L.subsequence i))
    ht₀ z₁ z₂ (x' (L.subsequence i)) hd₁ hd₂ hcurv Φ₂ hs₂ h0₂ hctl₂' z hz σ hσ q hq
  exact ⟨Ψ, hΨs, hΨ0, hΨimg, hΨc⟩

/-! ## (IG‴) over (IG-SC‴) and (IG-PW‴) -/

/-- Arithmetic for the lower metric bound: `(1 - η)² ≤ (1 - η/4)³` (copy). -/
private theorem curvBallIGEarly_lower {η lam N G0 G1 : ℝ} (hη : 0 < η) (hη1 : η < 1)
    (hlam : lam ≤ η / 4) (hN : 0 ≤ N) (hm : (1 - η / 4) ^ 2 * N ≤ G0)
    (hlo : (1 - lam) * G0 ≤ G1) : (1 - η) ^ 2 * N ≤ G1 := by
  have h1 : 0 < η * (1 - η) := mul_pos hη (by linarith)
  have h2 : 0 < η * η * (1 - η) := mul_pos (mul_pos hη hη) (by linarith)
  have e1 : (1 - η) ^ 2 ≤ (1 - η / 4) ^ 3 := by nlinarith
  have hG0 : 0 ≤ G0 := le_trans (by positivity) hm
  have e2 : (1 - η / 4) * G0 ≤ G1 :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) hG0) hlo
  have e3 : (1 - η / 4) * ((1 - η / 4) ^ 2 * N) ≤ (1 - η / 4) * G0 :=
    mul_le_mul_of_nonneg_left hm (by linarith)
  have e4 : (1 - η) ^ 2 * N ≤ (1 - η / 4) ^ 3 * N := mul_le_mul_of_nonneg_right e1 hN
  nlinarith

/-- Arithmetic for the upper metric bound: `(1 + η/4)³ ≤ (1 + η)²` (copy). -/
private theorem curvBallIGEarly_upper {η lam N G0 G1 : ℝ} (hη : 0 < η) (hη1 : η < 1)
    (hlam : lam ≤ η / 4) (hN : 0 ≤ N) (hm1 : (1 - η / 4) ^ 2 * N ≤ G0)
    (hm : G0 ≤ (1 + η / 4) ^ 2 * N) (hhi : G1 ≤ (1 + lam) * G0) : G1 ≤ (1 + η) ^ 2 * N := by
  have h1 : 0 < η * η * (1 - η) := mul_pos (mul_pos hη hη) (by linarith)
  have e1 : (1 + η / 4) ^ 3 ≤ (1 + η) ^ 2 := by nlinarith [mul_pos hη hη]
  have hG0 : 0 ≤ G0 := le_trans (by positivity) hm1
  have e2 : G1 ≤ (1 + η / 4) * G0 :=
    le_trans hhi (mul_le_mul_of_nonneg_right (by linarith) hG0)
  have e3 : (1 + η / 4) * G0 ≤ (1 + η / 4) * ((1 + η / 4) ^ 2 * N) :=
    mul_le_mul_of_nonneg_left hm (by linarith)
  have e4 : (1 + η / 4) ^ 3 * N ≤ (1 + η) ^ 2 * N := mul_le_mul_of_nonneg_right e1 hN
  nlinarith

/-- **(IG‴) over (IG-SC‴) and (IG-PW‴).** Verbatim copy of
`weakBckwdsDevNoExpansionCurvBallInitialGeometry_of_children`: `initialGeometryOfControlledChart`
at `δ` gives `η ≤ 1/2`; (IG-SC‴) at `η / 4`, (IG-PW‴) at `ϱ = 20`; the drift
`ricciFlowPointwiseMetricDrift` at `λ = min (η / 4) (1 / r²)`. -/
theorem weakBckwdsDevNoExpansionCurvBallInitialGeometryEarly_of_children
    (hSC : WeakBckwdsDevNoExpansionCurvBallSliceChartEarlyStatement.{u} E)
    (hPW : WeakBckwdsDevNoExpansionCurvPastWideEarlyStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvBallInitialGeometryEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ h t ht L hL δ hδ
  obtain ⟨η, hη, hη2, hconv⟩ := initialGeometryOfControlledChart (E := E) (hdim ▸ h2n) δ hδ
  have hη1 : η < 1 := by linarith
  obtain ⟨A₁, hA₁⟩ := hSC n hdim h2n Y X D ε y U ψ h t ht L hL (η / 4) (by positivity)
    (by linarith)
  obtain ⟨A₂, hA₂⟩ := hPW n hdim h2n Y X D ε y U ψ h t ht L hL 20
  refine ⟨max A₁ A₂, fun A hA R x' hx' => ?_⟩
  obtain ⟨r₀, hr₀, hch⟩ := hA₁ A (le_trans (le_max_left _ _) hA) R x' hx'
  refine ⟨r₀, hr₀, fun r hr t₂ ht₂ => ?_⟩
  obtain ⟨ρ, hρ, hev⟩ := hch r hr t₂ ht₂
  have hr0 : 0 < r := hr.1
  have hlam : 0 < min (η / 4) (1 / r ^ 2) := lt_min (by positivity) (by positivity)
  have hlam1 : min (η / 4) (1 / r ^ 2) ≤ η / 4 := min_le_left _ _
  have hlam2 : min (η / 4) (1 / r ^ 2) ≤ 1 / r ^ 2 := min_le_right _ _
  obtain ⟨κ, hκ, hdrift⟩ := ricciFlowPointwiseMetricDrift (E := E) (min (η / 4) (1 / r ^ 2)) hlam
  have hpast := hA₂ A (le_trans (le_max_right _ _) hA) R x' hx' (-t₂)
    ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩ κ hκ
  have hDt : Tendsto (fun i => D (L.subsequence i)) atTop atTop :=
    h.window_tendsto.comp L.strictMono.tendsto_atTop
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hev, hpast, hDt.eventually_ge_atTop 2] with i hi hpi hDi z hz σ hσ q hq
  obtain ⟨Φ, hsrc, h0, himg, hmet⟩ := hi z hz σ hσ q hq
  have hT := ht (L.subsequence i)
  have hreg : Icc (t (L.subsequence i)) ((X (L.subsequence i)).time + t₂) ⊆
      (X (L.subsequence i)).domain.regular := by
    refine (Icc_subset_Icc ?_ ?_).trans (h.regular (L.subsequence i))
    · linarith [h.kernel_start (L.subsequence i), hT.2]
    · linarith [ht₂.2]
  have hab : t (L.subsequence i) ≤ (X (L.subsequence i)).time + t₂ := by
    linarith [hT.1, ht₂.1]
  have hba : (X (L.subsequence i)).time + t₂ - t (L.subsequence i) ≤ 2 := by
    linarith [hT.2, ht₂.2]
  have hRm : ∀ w' : (X (L.subsequence i)).data.M,
      weakBckwdsDevDist (X (L.subsequence i)) (X (L.subsequence i)).time
        (x' (L.subsequence i)) w' < 20 →
      ∀ s ∈ Icc (t (L.subsequence i)) ((X (L.subsequence i)).time + t₂),
        weakBckwdsDevRmNorm (X (L.subsequence i)) s w' ≤ κ := by
    intro w' hw' s hs
    exact hpi s ⟨by linarith [hs.1, hT.2], by linarith [hs.2]⟩ w' hw'
  refine hconv (X (L.subsequence i)) ((X (L.subsequence i)).time + t₂) r hr0 q Φ hsrc h0
    (fun w hw v => ?_) (fun w hw => ?_)
  · obtain ⟨w', hΦ, hw'⟩ := himg w hw
    have hd := (hdrift (X (L.subsequence i)) (t (L.subsequence i))
      ((X (L.subsequence i)).time + t₂) hab hba hreg w' (hRm w' hw')).1
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (𝓡 (Module.finrank ℝ E)) Φ w v)
    rw [← hΦ] at hd
    obtain ⟨hlo, hhi⟩ := hd
    obtain ⟨m1, m2⟩ := hmet w hw v
    exact ⟨curvBallIGEarly_lower hη hη1 hlam1 (sq_nonneg _) m1 hlo,
      curvBallIGEarly_upper hη hη1 hlam1 (sq_nonneg _) m1 m2 hhi⟩
  · obtain ⟨w', hΦ, hw'⟩ := himg w hw
    have hd := (hdrift (X (L.subsequence i)) (t (L.subsequence i))
      ((X (L.subsequence i)).time + t₂) hab hba hreg w' (hRm w' hw')).2
    rw [← hΦ] at hd
    have : -(1 / r ^ 2) ≤ -min (η / 4) (1 / r ^ 2) := by linarith
    linarith

/-! ## (IG‴-s), (Curv‴-s), (Cap‴-s) and (T‴), closed -/

/-- **(IG‴-s) PROVED**: (IG‴) from (e12‴), (WC2‴), (D-K‴) and (FX‴). (IG-SC‴) from J709's
(SC-E‴) over (e12‴) and the proved (SC-R); (IG-PW‴) from J710's (PW-R‴) and (PW-W‴) over
(PW-S‴-s) and J710's (PW-P‴-s). -/
theorem weakBckwdsDevNoExpansionCurvBallInitialGeometryEarlyOfProducers :
    WeakBckwdsDevNoExpansionCurvBallInitialGeometryEarlyOfProducersStatement.{u} E :=
  fun he12 hWC2 hDK hFX =>
    weakBckwdsDevNoExpansionCurvBallInitialGeometryEarly_of_children
      (weakBckwdsDevNoExpansionCurvBallSliceChartEarly_of_children
        (weakBckwdsDevNoExpansionFarEarlyChartEarly_of_centreChartEarly he12)
        weakBckwdsDevNoExpansionRowSliceChart)
      (weakBckwdsDevNoExpansionCurvPastWideEarly_of_children
        (weakBckwdsDevNoExpansionCurvPastWideRadiusEarly_of_slabEarly
          (weakBckwdsDevNoExpansionCurvPastWideSlabEarlyOfProducers hWC2 hDK hFX))
        (weakBckwdsDevNoExpansionCurvPastWidePotentialEarlyOfProducers hWC2 hDK hFX))

/-- **(Curv‴-s) PROVED**: J702's glue `weakBckwdsDevNoExpansionCurvEarlyOfProducers_of_leaves`
over J710's (Rad‴-s), (Pot‴-s) and (IG‴-s) above. -/
theorem weakBckwdsDevNoExpansionCurvEarlyOfProducers :
    WeakBckwdsDevNoExpansionCurvEarlyOfProducersStatement.{u} E :=
  weakBckwdsDevNoExpansionCurvEarlyOfProducers_of_leaves
    weakBckwdsDevNoExpansionCurvPastRadiusEarlyOfProducers
    weakBckwdsDevNoExpansionCurvPastPotentialEarlyOfProducers
    weakBckwdsDevNoExpansionCurvBallInitialGeometryEarlyOfProducers

/-- **(Cap‴-s) PROVED**: J709's glue `weakBckwdsDevNoExpansionCaptureEarlyOfProducers_of_potential`
over J710's (CapP‴-s). -/
theorem weakBckwdsDevNoExpansionCaptureEarlyOfProducers :
    WeakBckwdsDevNoExpansionCaptureEarlyOfProducersStatement.{u} E :=
  weakBckwdsDevNoExpansionCaptureEarlyOfProducers_of_potential
    weakBckwdsDevNoExpansionCapturePotentialEarlyOfProducers

/-- **(T‴) PROVED, no binders**: J709's glue `weakBckwdsDevEarlyFarTerminalRewiring_of_curvCap`
over (Curv‴-s) and (Cap‴-s). (T‴) is itself the implication (SL‴) ∧ (1‴) ∧ hKSL ⇒ hDevWA. -/
theorem weakBckwdsDevEarlyFarTerminalRewiring :
    WeakBckwdsDevEarlyFarTerminalRewiringStatement.{u} E :=
  weakBckwdsDevEarlyFarTerminalRewiring_of_curvCap
    weakBckwdsDevNoExpansionCurvEarlyOfProducers
    weakBckwdsDevNoExpansionCaptureEarlyOfProducers

/-- **hDevWA over the early-far leaves, (T‴) filled.** J656's
`weakBckwdsFlatDevelopmentWA_of_bandEightLeavesEarlyFar` with the proved (T‴): open binders hB2,
hsv_band, (b-1‴), (BM′), hB3c, hKSL and (1‴). -/
theorem weakBckwdsFlatDevelopmentWA_of_bandSevenLeavesEarlyFar
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsb : WeakBckwdsDevSlabLimitBandWorldlineSurvivalStatement.{u} E)
    (hFS : WeakBckwdsDevSlabFarLimitRegularBallEarlyStatement.{u} E)
    (hBM : WeakBckwdsDevSlabFarLimitFlatBandStatement'.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hKSL : WeakBckwdsDevStaticConeBaseKernelSeparationSlabStatement.{u} E)
    (hE : WeakBckwdsDevEarlyFarPointStatement.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_bandEightLeavesEarlyFar hB2 hsb hFS hBM hB3c hKSL hE
    weakBckwdsDevEarlyFarTerminalRewiring

end RicciFlow.Bamler.Structure
