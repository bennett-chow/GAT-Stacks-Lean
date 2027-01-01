/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabFarLimitEarlyFarRedesign
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabFarLimitRegularConePolarChartProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabPolarChartTransferProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabLimitPolarPeriodProof
import RicciFlow.Bamler.Structure.WeakBckwdsFlatDevelopmentWAEarlyFarPoint

/-! # hFS (b-1‴) over its source-route leaves: (F-reg‴) copied (job J735)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
Claims `Cl_x_p_i_existence` (lines 7213–7238, at `t* = T - 133`) and `Cl_x_pp_no_expansion`
(lines 7240–7277); Bamler II (arXiv:2008.09298v2) Definition 9.30 and Theorem 9.31(a).

Target: hFS, the frozen (b-1‴) `WeakBckwdsDevSlabFarLimitRegularBallEarlyStatement`
(`WeakBckwdsDevSlabFarLimitEarlyFarRedesign.lean`), a binder of J729's top closer
`weakBckwdsFlatDevelopmentWA_of_bandSixLeavesEarlyFar`. J641 proved (b-1‴) ⇐ (F-ang) +
(F-reg‴) (with (S-c) `conePolarSectorDevelopment` proved).

(F-reg‴) is the frozen (F-reg) with the early separation passed through, so its proof is the
(F-reg) chain (J601, J612, J620) copied, with the early separation carried down to J630's
(R1a-1P) `WeakBckwdsDevSlabFarEarlyChartOfEarlyFarStatement`, whose hypothesis it is. The
backward transfer (R1a-1T) is not used.

* (R-1a‴) `WeakBckwdsDevSlabFarRowRadiusFloorEarlyStatement`: (R-1a) with the early separation.
  Proved over (R1a-1P) by copying `weakBckwdsDevSlabFarRowRadiusFloor_of_children`, with the
  proved (SC-P) `weakBckwdsDevPseudolocalFlatBall`, (R1a-2) `weakBckwdsDevChartSliceBallCapture`
  and `rowRadiusFloorOfCurvatureBound`.
* (R-1‴) `WeakBckwdsDevSlabFarLimitChartPointEarlyStatement`: (R-1) with the early separation.
  Proved over (R-1a‴) by copying `weakBckwdsDevSlabFarLimitChartPoint_of_rowFloor`
  (Theorem 9.31(a), `limitRowRadiusFloorLimitRegular`).
* (F-reg‴) over (R-1‴) and the frozen (R-23), by copying
  `weakBckwdsDevSlabFarLimitConePolarChart_of_children`; (R-23) needs no early separation.

Leaves under hFS, all frozen and open: (A-1) `WeakBckwdsDevSlabUnitLinkLengthsFiniteStatement`,
(T-a) `WeakBckwdsDevSlabChartLimitEmbeddingStatement`, (P-a′)
`WeakBckwdsDevSlabLimitPolarAxisStatement` (these three give (F-ang) through the proved glue of
J600, J611, J616), (R-2) `WeakBckwdsDevSlabRegularLimitAnchoredPolarChartStatement`, (R-3)
`WeakBckwdsDevSlabRowIntegralPolarChartBoundStatement` (these two give (R-23), J614), and
(R1a-1P). `weakBckwdsDevSlabFarLimitRegularBallEarly_of_leaves` is hFS over these six.

No `hstar`, no `NashRow*` input, no `hessTensorAt`, no `Box216BridgeTransport`; none of the
chain nodes SC / SC-a / FX / WC1 / WC2 / PW-* / K′ / D / D-K / K1 / K1-a /
`LemWeakBckwdsPseudo` / CurvBall is used.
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

/-! ## (R-1a‴) and (R-1‴) -/

variable (E) in
/-- **(R-1a‴) far points have a row curvature-radius floor, given early far-ness** (Bamler III,
`Cl_x_pp_no_expansion`, lines 7240–7277, line 7274). This is (R-1a)
`WeakBckwdsDevSlabFarRowRadiusFloorStatement` with the extra hypothesis
`A₁ ≤ weakBckwdsDevEarlyKernelSeparation X s₀ₖ zₖ`, the source's `Cl_x_p_i_existence` (b) at
`t* = T - 133`.

*Why true.* It is implied by (R-1a) (drop the extra hypothesis). Non-circularly, it is proved
below from (R1a-1P), whose hypothesis is exactly this early separation. -/
def WeakBckwdsDevSlabFarRowRadiusFloorEarlyStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C : ℝ, ∃ A₁ : ℝ, ∀ D' : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (s₀ : ℕ → ℝ) (z : ∀ k, (X (L.subsequence (ξ k))).data.M),
    (∀ k, s₀ k ∈ Icc ((X (L.subsequence (ξ k))).time - 131) (t (L.subsequence (ξ k)))) →
    (∀ k, A₁ ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence (ξ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (ξ k))).data.S.base.metric
            (X (L.subsequence (ξ k))).kernel (X (L.subsequence (ξ k))).time
            (X (L.subsequence (ξ k))).data.basepoint (s₀ k)))) →
    (∀ k, A₁ ≤ weakBckwdsDevEarlyKernelSeparation (X (L.subsequence (ξ k))) (s₀ k) (z k)) →
    (∀ k, (∫ w, weakBckwdsDevDist (X (L.subsequence (ξ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (ξ k))).data.S.base.metric
            (X (L.subsequence (ξ k))).kernel (X (L.subsequence (ξ k))).time
            (X (L.subsequence (ξ k))).data.basepoint (s₀ k))) ≤ D') →
    (∀ k j, |y (L.subsequence (ξ k)) j (s₀ k) (z k)| ≤ C) →
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (slim : ℝ) (q : Rl.flow.SpaceTime),
    slim ∈ Icc (-131 : ℝ) (-1) → (q.time : ℝ) = slim →
    Tendsto (fun k => s₀ (κ₀ (κ k)) - (X (L.subsequence (ξ (κ₀ (κ k))))).time) atTop
      (𝓝 slim) →
    CentredLimitPointsConverge Cr κ
      (fun k => s₀ (κ₀ (κ k)) - (X (L.subsequence (ξ (κ₀ (κ k))))).time)
      (fun k => z (κ₀ (κ k))) q →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ k in atTop, ENNReal.ofReal ρ ≤
      curvatureRadius (X (L.subsequence (ξ (κ₀ (κ k))))).data.S (z (κ₀ (κ k)))
        (s₀ (κ₀ (κ k)))

variable (E) in
/-- **(R-1‴) limits of early-far points are chart points** (Bamler III, `Cl_x_pp_no_expansion`,
lines 7240–7277). This is (R-1) `WeakBckwdsDevSlabFarLimitChartPointStatement` with the extra
hypothesis `A₁ ≤ weakBckwdsDevEarlyKernelSeparation X s₀ₖ zₖ`.

*Why true.* It is implied by (R-1). Non-circularly, (R-1a‴) gives the row radius floor and
Bamler II Theorem 9.31(a) makes the limit regular, as for (R-1). -/
def WeakBckwdsDevSlabFarLimitChartPointEarlyStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ C : ℝ, ∃ A₁ : ℝ, ∀ D' : ℝ,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (s₀ : ℕ → ℝ) (z : ∀ k, (X (L.subsequence (ξ k))).data.M),
    (∀ k, s₀ k ∈ Icc ((X (L.subsequence (ξ k))).time - 131) (t (L.subsequence (ξ k)))) →
    (∀ k, A₁ ≤
        (∫ w, weakBckwdsDevDist (X (L.subsequence (ξ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (ξ k))).data.S.base.metric
            (X (L.subsequence (ξ k))).kernel (X (L.subsequence (ξ k))).time
            (X (L.subsequence (ξ k))).data.basepoint (s₀ k)))) →
    (∀ k, A₁ ≤ weakBckwdsDevEarlyKernelSeparation (X (L.subsequence (ξ k))) (s₀ k) (z k)) →
    (∀ k, (∫ w, weakBckwdsDevDist (X (L.subsequence (ξ k))) (s₀ k) (z k) w
          ∂(conjugateKernelMeasure (X (L.subsequence (ξ k))).data.S.base.metric
            (X (L.subsequence (ξ k))).kernel (X (L.subsequence (ξ k))).time
            (X (L.subsequence (ξ k))).data.basepoint (s₀ k))) ≤ D') →
    (∀ k j, |y (L.subsequence (ξ k)) j (s₀ k) (z k)| ≤ C) →
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (slim : ℝ) (q : Rl.flow.SpaceTime),
    slim ∈ Icc (-131 : ℝ) (-1) → (q.time : ℝ) = slim →
    Tendsto (fun k => s₀ (κ₀ (κ k)) - (X (L.subsequence (ξ (κ₀ (κ k))))).time) atTop
      (𝓝 slim) →
    CentredLimitPointsConverge Cr κ
      (fun k => s₀ (κ₀ (κ k)) - (X (L.subsequence (ξ (κ₀ (κ k))))).time)
      (fun k => z (κ₀ (κ k))) q →
    ∃ (c : Rl.flow.RegularChart) (hslim : slim ∈ c.times) (x : c.Carrier),
      c.toSpaceTime (x, ⟨slim, hslim⟩) = q

/-! ## The copied glue -/

/-- **(R-1a‴) over (R1a-1P).** A copy of `weakBckwdsDevSlabFarRowRadiusFloor_of_children`
(J620) with the early chart of (R1a-1P), whose threshold is the early separation, in place of
(R1a-1). Fix `ρ = ρ(1)` from `rowRadiusFloorOfCurvatureBound`. At the far point `(z, s₀)`, the
radius window `[s₀ - 1/16, s₀ + 3/32]` lies in `[T - 132, T]`, inside the regular kernel slab
once `D ≥ 132`. For `σ ≥ T - 131`, (SC-P) bounds `|Rm|(g_σ)` on `B_{s₀}(z, 2)`, applied to the
early chart at `(η₀, r₀)`. For `σ < T - 131`, a second early chart at `(min κ 1, 8)` captures
`B_{s₀}(z, 2)` (R1a-2), and `|Rm|(g_σ) ≤ 1` there. -/
theorem weakBckwdsDevSlabFarRowRadiusFloorEarly_of_earlyChart
    (hE : WeakBckwdsDevSlabFarEarlyChartOfEarlyFarStatement.{u} E) :
    WeakBckwdsDevSlabFarRowRadiusFloorEarlyStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL C
  obtain ⟨ρ, hρ, hfloor⟩ := rowRadiusFloorOfCurvatureBound.{u} (E := E) 1
  obtain ⟨r₀, η₀, hr₀, hη₀, hP⟩ :=
    weakBckwdsDevPseudolocalFlatBall.{u} (E := E) 1 one_pos 2 two_pos
  obtain ⟨κc, hκc, hκc2, hcap⟩ := weakBckwdsDevChartSliceBallCapture.{u} (E := E) 2 two_pos
  obtain ⟨A₁, h₁⟩ := hE n hdim h2n Y X D ε y U ψ hrows t ht L hL C η₀ hη₀ r₀ hr₀
  obtain ⟨A₂, h₂⟩ := hE n hdim h2n Y X D ε y U ψ hrows t ht L hL C (min κc 1)
    (lt_min hκc one_pos) 8 (by norm_num)
  refine ⟨max A₁ A₂, fun D' ξ hξ hD s₀ z hs₀ _hlo hearly hup hy κ₀ Rl Cr hlim κ hκ slim q hsl
    hqt hst hconv => ⟨ρ, hρ, ?_⟩⟩
  have hσ : Tendsto (fun k => ξ (κ₀ (κ k))) atTop atTop :=
    (hξ.comp (hlim.1.comp hκ)).tendsto_atTop
  have hσL : Tendsto (fun k => L.subsequence (ξ (κ₀ (κ k)))) atTop atTop :=
    L.strictMono.tendsto_atTop.comp hσ
  filter_upwards [hσ.eventually (h₁ D'), hσ.eventually (h₂ D'),
    hσL.eventually (hrows.window_tendsto.eventually_ge_atTop 132)] with k hk₁ hk₂ hwin
  have hs := hs₀ (κ₀ (κ k))
  have htm := ht (L.subsequence (ξ (κ₀ (κ k))))
  have hks := hrows.kernel_start (L.subsequence (ξ (κ₀ (κ k))))
  obtain ⟨Φ₁, hsrc₁, h0₁, hctl₁⟩ := hk₁ (s₀ (κ₀ (κ k))) hs (z (κ₀ (κ k)))
    ((le_max_left _ _).trans (hearly _)) (hup _) (hy _)
  obtain ⟨Φ₂, hsrc₂, h0₂, hctl₂⟩ := hk₂ (s₀ (κ₀ (κ k))) hs (z (κ₀ (κ k)))
    ((le_max_right _ _).trans (hearly _)) (hup _) (hy _)
  have hreg : ∀ σ, (X (L.subsequence (ξ (κ₀ (κ k))))).time - 132 ≤ σ →
      σ ≤ (X (L.subsequence (ξ (κ₀ (κ k))))).time →
      σ ∈ (X (L.subsequence (ξ (κ₀ (κ k))))).domain.regular := fun σ h1 h2 =>
    hrows.regular _ ⟨by linarith, h2⟩
  refine hfloor (X (L.subsequence (ξ (κ₀ (κ k))))) (z (κ₀ (κ k))) (s₀ (κ₀ (κ k))) 1
    (fun σ hσ => hreg σ (by linarith [hσ.1, hs.1]) (by linarith [hσ.2, hs.2, htm.1]))
    ?_ (z (κ₀ (κ k))) ?_ (s₀ (κ₀ (κ k))) ⟨le_rfl, by norm_num⟩
  · intro x hx σ hσ
    have hd : weakBckwdsDevDist (X (L.subsequence (ξ (κ₀ (κ k))))) (s₀ (κ₀ (κ k)))
        (z (κ₀ (κ k))) x < 2 := by
      have h := ENNReal.toReal_lt_of_lt_ofReal hx
      unfold weakBckwdsDevDist
      linarith
    rcases le_or_gt ((X (L.subsequence (ξ (κ₀ (κ k))))).time - 131) σ with hσT | hσT
    · exact hP (X (L.subsequence (ξ (κ₀ (κ k)))))
        (fun s' hs' => hreg s' (by linarith [hs'.1]) hs'.2) (t (L.subsequence (ξ (κ₀ (κ k)))))
        ⟨by linarith [htm.2], by linarith [htm.1]⟩ (z (κ₀ (κ k))) Φ₁ hsrc₁ h0₁
        (fun s' hs' => hctl₁ s' ⟨by linarith [hs'.1], hs'.2⟩) σ
        ⟨hσT, by linarith [hσ.2, hs.2, htm.1]⟩ (s₀ (κ₀ (κ k)))
        ⟨hs.1, by linarith [hs.2, htm.1]⟩ x hd
    · obtain ⟨v, hv, hΦv⟩ := hcap (X (L.subsequence (ξ (κ₀ (κ k))))) (s₀ (κ₀ (κ k)))
        (z (κ₀ (κ k))) 8 Φ₂ hsrc₂ (by norm_num) h0₂
        ((hctl₂ (s₀ (κ₀ (κ k))) ⟨by linarith [hs.1], hs.2⟩).1.mono
          (lt_min hκc one_pos).le (min_le_left _ _) (by linarith)) x hd
      have hb := (hctl₂ σ ⟨by linarith [hσ.1, hs.1], by linarith [hσT, htm.2]⟩).2 v
        (Metric.ball_subset_ball (by norm_num) hv)
      rw [hΦv] at hb
      exact hb.trans (min_le_right _ _)
  · rw [riemannianEDistOf_self]
    simp

/-- **(R-1‴) over (R-1a‴).** A copy of `weakBckwdsDevSlabFarLimitChartPoint_of_rowFloor` (J612)
with the early separation passed to (R-1a‴). Pass to the tail `κ (· + N)` where the floor holds;
the slab-row radius dominates the source radius; `limitRowRadiusFloorLimitRegular` (Theorem
9.31(a), proved) makes `q` regular since `q.time = s∞ < 0`; a regular point is a chart point
at its own time. -/
theorem weakBckwdsDevSlabFarLimitChartPointEarly_of_rowFloor
    (hfloor : WeakBckwdsDevSlabFarRowRadiusFloorEarlyStatement.{u} E) :
    WeakBckwdsDevSlabFarLimitChartPointEarlyStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL C
  obtain ⟨A₁, hA₁⟩ := hfloor n hdim h2n Y X D ε y U ψ hrows t ht L hL C
  refine ⟨A₁, fun D' ξ hξ hD s₀ z hs₀ hlo hearly hup hy κ₀ Rl Cr hlim κ hκ slim q hsl hqt hst
    hconv => ?_⟩
  obtain ⟨ρ, hρ, hev⟩ := hA₁ D' ξ hξ hD s₀ z hs₀ hlo hearly hup hy κ₀ Rl Cr hlim κ hκ slim q
    hsl hqt hst hconv
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hshift : StrictMono (fun k : ℕ => k + N) := fun a b hab => Nat.add_lt_add_right hab N
  have htol : Tendsto (fun i => (weakBckwdsDevSlabRows hrows L hξ hD i).tolerance) atTop
      (𝓝 0) :=
    (hrows.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  have hconv' : LimitRowAlongPointsConverge Cr (fun k => κ (k + N))
      (fun k => s₀ (κ₀ (κ (k + N))) - (X (L.subsequence (ξ (κ₀ (κ (k + N)))))).time)
      (fun k => z (κ₀ (κ (k + N)))) q := by
    obtain ⟨xs, hxs, hc⟩ := hconv
    exact ⟨fun k => xs (k + N), fun k => hxs (k + N),
      MetricFlow.SmoothConvergence.pointConvergesWithin_reindex_comp hshift hc⟩
  have hreg : q ∈ Rl.flow.regularPart := by
    refine limitRowRadiusFloorLimitRegular Y (weakBckwdsDevSlabRows hrows L hξ hD) htol κ₀ Rl
      Cr hlim ρ hρ (fun k => κ (k + N)) (hκ.comp hshift)
      (fun k => s₀ (κ₀ (κ (k + N))) - (X (L.subsequence (ξ (κ₀ (κ (k + N)))))).time)
      (fun k => z (κ₀ (κ (k + N)))) (fun k => ?_) q (by rw [hqt]; linarith [hsl.2]) hconv'
    refine (hN (k + N) (Nat.le_add_left N k)).trans ?_
    change _ ≤ curvatureRadius (weakBckwdsDevSlabRows hrows L hξ hD (κ₀ (κ (k + N)))).S _
      ((X (L.subsequence (ξ (κ₀ (κ (k + N)))))).time +
        (s₀ (κ₀ (κ (k + N))) - (X (L.subsequence (ξ (κ₀ (κ (k + N)))))).time))
    rw [add_sub_cancel]
    refine curvatureRadius_le_of_carrier_subset (X (L.subsequence (ξ (κ₀ (κ (k + N)))))).data.S
      (weakBckwdsDevSlabRows hrows L hξ hD (κ₀ (κ (k + N)))).S rfl ?_ _ _
    intro u hu
    exact (X (L.subsequence (ξ (κ₀ (κ (k + N)))))).domain.regular_subset
      (hrows.regular (L.subsequence (ξ (κ₀ (κ (k + N))))) hu)
  obtain ⟨c, -, ⟨⟨x, ⟨τ, hτ⟩⟩, hx⟩⟩ := hreg
  have hτs : τ = slim := by
    rw [← hqt, ← hx]
    rfl
  subst hτs
  exact ⟨c, hτ, x, hx⟩

/-- **(F-reg‴) over (R-1‴) and (R-23).** A copy of
`weakBckwdsDevSlabFarLimitConePolarChart_of_children` (J601). (R-1‴) gives `A₁(C)` and (R-23)
gives `A₂(C, Λ)`; take `A₀ = max A₁ A₂`. (R-1‴) makes the far-point limit `q` a chart point,
J544's proved `weakBckwdsDevSlabLimitChartRegular` makes it regular, and (R-23) gives the polar
chart. -/
theorem weakBckwdsDevSlabFarLimitConePolarChartEarly_of_children
    (hpt : WeakBckwdsDevSlabFarLimitChartPointEarlyStatement.{u} E)
    (hcone : WeakBckwdsDevSlabFarLimitRegularConePolarChartStatement.{u} E) :
    WeakBckwdsDevSlabFarLimitConePolarChartEarlyStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL C Λ hΛ
  obtain ⟨A₁, hA₁⟩ := hpt n hdim h2n Y X D ε y U ψ hrows t ht L hL C
  obtain ⟨A₂, hA₂⟩ := hcone n hdim h2n Y X D ε y U ψ hrows t ht L hL C Λ hΛ
  refine ⟨max A₁ A₂, fun D' ξ hξ hD s₀ z hs₀ hlo hearly hup hy κ₀ Rl Cr hlim κ hκ slim q hsl
    hqt hst hconv => ?_⟩
  obtain ⟨c, hslim, x, hq⟩ := hA₁ D' ξ hξ hD s₀ z hs₀
    (fun k => (le_max_left _ _).trans (hlo k)) (fun k => (le_max_left _ _).trans (hearly k))
    hup hy κ₀ Rl Cr hlim κ hκ slim q hsl hqt hst hconv
  have hreg : q ∈ Rl.flow.regularPart := by
    rw [← hq]
    exact weakBckwdsDevSlabLimitChartRegular n hdim h2n Y X D ε y U ψ hrows t ht L hL ξ hξ hD
      κ₀ Rl Cr hlim c slim hslim hsl x
  exact hA₂ D' ξ hξ hD s₀ z hs₀ (fun k => (le_max_right _ _).trans (hlo k)) hup hy κ₀ Rl Cr
    hlim κ hκ slim q hsl hqt hst hconv hreg

/-- **(F-reg‴) over (R1a-1P) and (R-23).** -/
theorem weakBckwdsDevSlabFarLimitConePolarChartEarly_of_earlyChart
    (hE : WeakBckwdsDevSlabFarEarlyChartOfEarlyFarStatement.{u} E)
    (hcone : WeakBckwdsDevSlabFarLimitRegularConePolarChartStatement.{u} E) :
    WeakBckwdsDevSlabFarLimitConePolarChartEarlyStatement.{u} E :=
  weakBckwdsDevSlabFarLimitConePolarChartEarly_of_children
    (weakBckwdsDevSlabFarLimitChartPointEarly_of_rowFloor
      (weakBckwdsDevSlabFarRowRadiusFloorEarly_of_earlyChart hE)) hcone

/-! ## hFS and hDevWA over the leaves -/

/-- **hFS (b-1‴) over its six open leaves.** (F-ang) ⇐ (A-1) + (T-a) + (P-a′) (proved glue of
J600, J611, J616); (R-23) ⇐ (R-2) + (R-3) (J614); (F-reg‴) ⇐ (R1a-1P) + (R-23) (above); (b-1‴)
⇐ (F-ang) + (F-reg‴) (J641). -/
theorem weakBckwdsDevSlabFarLimitRegularBallEarly_of_leaves
    (hfin : WeakBckwdsDevSlabUnitLinkLengthsFiniteStatement.{u} E)
    (hemb : WeakBckwdsDevSlabChartLimitEmbeddingStatement.{u} E)
    (hax : WeakBckwdsDevSlabLimitPolarAxisStatement.{u} E)
    (hR2 : WeakBckwdsDevSlabRegularLimitAnchoredPolarChartStatement.{u} E)
    (hR3 : WeakBckwdsDevSlabRowIntegralPolarChartBoundStatement.{u} E)
    (hE : WeakBckwdsDevSlabFarEarlyChartOfEarlyFarStatement.{u} E) :
    WeakBckwdsDevSlabFarLimitRegularBallEarlyStatement.{u} E :=
  weakBckwdsDevSlabFarLimitRegularBallEarly_of_angle_of_polar
    (weakBckwdsDevSlabFarLimitAngleFloor_of_children hfin
      (weakBckwdsDevSlabPolarChartTransfer_of_embedding hemb)
      (weakBckwdsDevSlabLimitPolarPeriod_of_children hax))
    (weakBckwdsDevSlabFarLimitConePolarChartEarly_of_earlyChart hE
      (weakBckwdsDevSlabFarLimitRegularConePolarChart_of_children hR2 hR3))

/-- **hDevWA with hFS replaced by its six leaves.** J729's
`weakBckwdsFlatDevelopmentWA_of_bandSixLeavesEarlyFar` with
`weakBckwdsDevSlabFarLimitRegularBallEarly_of_leaves` for hFS. -/
theorem weakBckwdsFlatDevelopmentWA_of_bandEarlyFarFSLeaves
    (hB2 : WeakBckwdsDevSlabFlatRegionRowChartsStatement.{u} E)
    (hsb : WeakBckwdsDevSlabLimitBandWorldlineSurvivalStatement.{u} E)
    (hBM : WeakBckwdsDevSlabFarLimitFlatBandStatement'.{u} E)
    (hB3c : WeakBckwdsDevSlabFarPointCaptureStatement.{u} E)
    (hKSL : WeakBckwdsDevStaticConeBaseKernelSeparationSlabStatement.{u} E)
    (hfin : WeakBckwdsDevSlabUnitLinkLengthsFiniteStatement.{u} E)
    (hemb : WeakBckwdsDevSlabChartLimitEmbeddingStatement.{u} E)
    (hax : WeakBckwdsDevSlabLimitPolarAxisStatement.{u} E)
    (hR2 : WeakBckwdsDevSlabRegularLimitAnchoredPolarChartStatement.{u} E)
    (hR3 : WeakBckwdsDevSlabRowIntegralPolarChartBoundStatement.{u} E)
    (hE : WeakBckwdsDevSlabFarEarlyChartOfEarlyFarStatement.{u} E) :
    WeakBckwdsFlatDevelopmentWAStatement.{u} E :=
  weakBckwdsFlatDevelopmentWA_of_bandSixLeavesEarlyFar hB2 hsb
    (weakBckwdsDevSlabFarLimitRegularBallEarly_of_leaves hfin hemb hax hR2 hR3 hE) hBM hB3c hKSL

end RicciFlow.Bamler.Structure
