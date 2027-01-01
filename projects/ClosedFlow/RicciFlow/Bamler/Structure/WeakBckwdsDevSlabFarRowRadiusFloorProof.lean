/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabFarLimitChartPointProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevPseudolocalFlatBallChildrenProof
import RicciFlow.Bamler.Structure.RowRadiusFloorOfCurvatureBoundProof

/-! # (R-1a) the far-point row curvature-radius floor (job J620)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
Claim `Cl_x_pp_no_expansion`, lines 7240–7277 (line 7274: pseudolocality); Bamler
arXiv:2008.07093v3 Definition 10.1 (`r_Rm`).

Target: J612's (R-1a) `WeakBckwdsDevSlabFarRowRadiusFloorStatement`
(`WeakBckwdsDevSlabFarLimitChartPointProof.lean`). It is closed here
(`weakBckwdsDevSlabFarRowRadiusFloor_of_children`) over

* **(R1a-1)** `WeakBckwdsDevSlabFarEarlyChartStatement`: far points carry controlled charts with
  small curvature on the image for all `s ∈ [T - 132, t]` (one unit earlier than (SC-a)).

The assembly uses the hypothesis-free proved results

* (SC-P) `weakBckwdsDevPseudolocalFlatBall` (pseudolocality, `|Rm| ≤ 1` on `B_{s₀}(z, 2)` at
  every time of `[T - 131, T]`),
* (R1a-2) `weakBckwdsDevChartSliceBallCapture` (proved below; copy of the `s' ≤ t₀` case of
  (P2)): a controlled chart at one time captures the ball of that time,
* `rowRadiusFloorOfCurvatureBound` (curvature bound on a two-sided box ⇒ `r_Rm ≥ ρ`).

The window caveat of J612 is handled as follows. The radius window about `s₀` is
`[s₀ - 1/16, s₀ + 3/32]`. Its part in `[T - 131, T]` is covered by (SC-P). Its part in
`[T - 132, T - 131)` is covered by the early chart (R1a-1): the ball `B_{s₀}(z, 2)` lies in the
chart image (R1a-2, at the time `s₀ ∈ [T - 131, t]`), where `|Rm| ≤ 1` for all `s ∈ [T - 132, t]`.
So no shifted copy of (SC-P) is needed.

No lemma proved through `LemWeakBckwdsPseudo`, (WC1), (WC2), (PW-*), (K′), (D), (D-K), (K1),
(K1-a), (SC), (SC-a), (FX) or the `CurvBall` leaves is used. There is no slice-level chain, no
`hessTensorAt`, no `NashRow*` input and no `hstar`.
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

/-! ## The children -/

variable (E) in
/-- **(R1a-1) far controlled charts with small curvature, times `[T - 132, t]`** (Bamler III,
lines 7186–7199, 7262–7283; Bamler II, Thm 9.31). For a row-maximal cone limit `L`, every `C`
and `η, ρ > 0` there is `A₀` such that for every `D'`, eventually along `L`, for every slice
`s₀ ∈ [T - 131, t]` and every row point `z` with `A₀ ≤ ∫ d_{s₀}(z, ·) dν_{x, T; s₀} ≤ D'` and
`|yⱼ(s₀, z)| ≤ C`, there is a chart `Φ : B(0, ρ) → M`, `Φ 0 = z`, which for every
`s ∈ [T - 132, t]` is `η`-controlled for `g_s` and has `|Rm|(g_s) ≤ η` on `Φ(B(0, ρ))`.

*Why true.* The argument of the (SC-a) docstring, with the uniform time window `[-132, -1]` in
place of `[-131, -1]` (copy it, do not cite (SC-a)). Otherwise along a subsequence there are
bad `(s₀ₖ, zₖ)`. Pass to a further subsequence with `𝔽`-convergence on compact time intervals of
`(-∞, 0)` to the static split cone `ℛ = (C(S¹_θ) × ℝⁿ⁻²) × ℝ₋`, `θ ≥ 2π e^{-Y}` (lines
7186–7199), with `s₀ₖ - Tₖ → s₀∞ ∈ [-131, -1]`. Pass the kernels `ν_{zₖ, s₀ₖ}` to a limit measure
concentrated near a limit point `z∞` (variance bound, lines 7270–7277; not the `GW₁` limit of
the `zₖ`), and use the point clause of Bamler II Thm 9.31 to get `zₖ → z∞`. Then the cone
radius of `z∞` is `≥ A₀ - C - C''(n)`, so for `A₀` large the static ball `B(z∞, 2ρ + 1)` is
Euclidean and relatively compact in `ℛ`. Since the kernel windows `Dₖ → ∞` and `ℛ` is static on
all of `(-∞, 0)`, smooth convergence on the compact set `B(z∞, 2ρ + 1) × [-132, -1]` (static
worldlines, `t - T ≤ -1`) makes `ψₖ(exp_{wₖ} ·)` an `η`-controlled chart at all these times
with `|Rm| → 0` on its image. No pseudolocality is needed since `t ≤ T - 1`.

*Refute note.* Static flat rows `ℝⁿ`: `A₀ = 0`, `Φ = z + id`, `Rm ≡ 0`. Smoothed cone rows:
the tip has bounded `∫ d(z, ·) dν` and is excluded for large `A₀`. Size: as (SC-a), plus the
time window bookkeeping. -/
def WeakBckwdsDevSlabFarEarlyChartStatement : Prop :=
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
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ z w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint s₀)) ≤ D' →
      (∀ j, |y (L.subsequence k) j s₀ z| ≤ C) →
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (ModelChanged E (X (L.subsequence k)).data.M) ∞,
        Φ.source = Metric.ball 0 ρ ∧ Φ 0 = (z : ModelChanged E (X (L.subsequence k)).data.M) ∧
        ∀ s ∈ Icc ((X (L.subsequence k)).time - 132) (t (L.subsequence k)),
          WideSlabChartControlled (X (L.subsequence k)) s η Φ ∧
          ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ρ,
            Real.sqrt (normSq0S ((X (L.subsequence k)).data.S.base.metric s) (Φ v) 4
              ((X (L.subsequence k)).data.S.base.rm04 s (Φ v))) ≤ η

variable (E) in
/-- **(R1a-2) single-time ball capture by a controlled chart.** For `ρ > 0` there is
`κ ∈ (0, 1/2]` such that for every row, time `s` and chart `Φ : B(0, R₀) → M`, `R₀ ≥ 4ρ`,
`Φ 0 = z`, which is `κ`-controlled for `g_s`: every `w` with `d_s(z, w) < ρ` is `Φ v` for some
`‖v‖ < 2ρ`.

*Why true.* The case `s' ≤ t₀` of (P2) `weakBckwdsDevLaterChartBallCapture`: with `κ = 1/4`,
`Φ^* g_s ≥ (3/4)² δ ≥ (1/2)² δ` on `B̄(0, 2ρ)`, and `riemannianBallOf_subset_image_ball_of_buffered`
(`λ = 1/2`, `L = 2ρ`) gives `B_s(z, ρ) ⊆ Φ(B(0, 2ρ))`. -/
def WeakBckwdsDevChartSliceBallCaptureStatement : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 2 ∧
  ∀ (X : ClosedUnitRicciSource.{u} E) (s : ℝ) (z : X.data.M) (R₀ : ℝ),
  ∀ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (𝓡 (Module.finrank ℝ E)) (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (ModelChanged E X.data.M) ∞,
    Φ.source = Metric.ball 0 R₀ → 4 * ρ ≤ R₀ → Φ 0 = (z : ModelChanged E X.data.M) →
    WideSlabChartControlled X s κ Φ →
    ∀ w : X.data.M, weakBckwdsDevDist X s z w < ρ →
      ∃ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (2 * ρ),
        Φ v = (w : ModelChanged E X.data.M)

/-! ## (R1a-2), proved -/

/-- **(R1a-2), proved.** `κ = 1/4`; the `s' ≤ t₀` case of (P2) `weakBckwdsDevLaterChartBallCapture`
(copied, not cited): the buffered lemma at `λ = 1/2`, `L = 2ρ`. -/
theorem weakBckwdsDevChartSliceBallCapture :
    WeakBckwdsDevChartSliceBallCaptureStatement.{u} E := by
  intro ρ hρ
  refine ⟨1 / 4, by norm_num, by norm_num, ?_⟩
  intro X s z R₀ Φ hsrc hR₀ h0 hctl w hw
  have h2ρ : (0 : ℝ) ≤ 2 * ρ := by positivity
  have hsubS : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (2 * ρ) ⊆
      Φ.source := by
    rw [hsrc]
    exact (Metric.closedBall_subset_ball (by linarith)).trans (Metric.ball_subset_ball hR₀)
  have hcpt : IsCompact (riemannianClosedBallOf
      (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) 0 (2 * ρ)) := by
    rw [riemannianClosedBallOf_euclideanMetric' _ h2ρ]
    exact isCompact_closedBall _ _
  have hsrc' : riemannianClosedBallOf
      (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) 0 (2 * ρ) ⊆ Φ.source := by
    rw [riemannianClosedBallOf_euclideanMetric' _ h2ρ]
    exact hsubS
  have hlower : ∀ x ∈ riemannianClosedBallOf
      (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) 0 (2 * ρ),
      ∀ v : TangentSpace (𝓡 (Module.finrank ℝ E)) x,
      (1 - 1 / 2 : ℝ) ^ 2 * (DifferentialGeometry.euclideanMetric
          (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).inner x v v ≤
        (modelChangedMetric (X.data.S.base.metric s)).inner (Φ x)
          (mfderiv (𝓡 (Module.finrank ℝ E)) (𝓡 (Module.finrank ℝ E)) Φ x v)
          (mfderiv (𝓡 (Module.finrank ℝ E)) (𝓡 (Module.finrank ℝ E)) Φ x v) := by
    intro x hx v
    have hv : (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).inner x v v =
        @norm (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) _ v ^ 2 :=
      real_inner_self_eq_norm_sq (show EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) from v)
    rw [hv]
    rw [riemannianClosedBallOf_euclideanMetric' _ h2ρ] at hx
    have hv0 : 0 ≤ @norm (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) _ v ^ 2 := by
      positivity
    have hm1 : (1 - 1 / 2 : ℝ) ^ 2 ≤ (1 - 1 / 4) ^ 2 := by norm_num
    exact (mul_le_mul_of_nonneg_right hm1 hv0).trans ((hctl x (hsubS hx) v).1)
  have hb := DifferentialGeometry.riemannianBallOf_subset_image_ball_of_buffered
    (DifferentialGeometry.euclideanMetric (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (modelChangedMetric (X.data.S.base.metric s)) Φ 0 (L := 2 * ρ) (lam := 1 / 2)
    (by norm_num) hcpt hsrc' hlower
  have hfin : riemannianEDistOf (X.data.S.base.metric s) z w ≠ ⊤ :=
    DifferentialGeometry.riemannianEDistOf_ne_top _ _ _
  have hw' : (w : ModelChanged E X.data.M) ∈ riemannianBallOf
      (modelChangedMetric (X.data.S.base.metric s)) (Φ 0) ((1 - 1 / 2) * (2 * ρ)) := by
    rw [h0]
    have hed := modelChangedMetric_edist (X.data.S.base.metric s)
      (z : ModelChanged E X.data.M) (w : ModelChanged E X.data.M)
    have hlt : riemannianEDistOf (X.data.S.base.metric s) z w <
        ENNReal.ofReal ((1 - 1 / 2) * (2 * ρ)) := by
      rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      have : (1 - 1 / 2 : ℝ) * (2 * ρ) = ρ := by ring
      rw [this]
      exact hw
    exact hed.trans_lt hlt
  obtain ⟨x, hx, hxw⟩ := hb hw'
  rw [riemannianBallOf_euclideanMetric] at hx
  exact ⟨x, hx, hxw⟩

/-! ## The glue -/

/-- **(R-1a) over (R1a-1) and (R1a-2).** Fix `ρ = ρ(1)` from `rowRadiusFloorOfCurvatureBound`.
At the far point `(z, s₀)`, `t₀ = s₀`, `R = 1`: the window `[s₀ - 1/16, s₀ + 3/32]` lies in
`[T - 132, T]`, inside the regular kernel slab once `D ≥ 132`. For `σ ≥ T - 131`, (SC-P) at
`(η, ρ) = (1, 2)`, applied to the early chart of (R1a-1) at `(η₀, r₀)` with `t₀ = t`, bounds
`|Rm|(g_σ)` on `B_{s₀}(z, 2)`. For `σ < T - 131`, a second chart of (R1a-1) at
`(min κ 1, 8)` captures `B_{s₀}(z, 2)` in `Φ(B(0, 4))` (R1a-2), where `|Rm|(g_σ) ≤ 1`. -/
theorem weakBckwdsDevSlabFarRowRadiusFloor_of_children
    (hE : WeakBckwdsDevSlabFarEarlyChartStatement.{u} E)
    (hB : WeakBckwdsDevChartSliceBallCaptureStatement.{u} E) :
    WeakBckwdsDevSlabFarRowRadiusFloorStatement.{u} E := by
  intro _ n hdim h2n Y X D ε y U ψ hrows t ht L hL C
  obtain ⟨ρ, hρ, hfloor⟩ := rowRadiusFloorOfCurvatureBound.{u} (E := E) 1
  obtain ⟨r₀, η₀, hr₀, hη₀, hP⟩ :=
    weakBckwdsDevPseudolocalFlatBall.{u} (E := E) 1 one_pos 2 two_pos
  obtain ⟨κc, hκc, hκc2, hcap⟩ := hB 2 two_pos
  obtain ⟨A₁, h₁⟩ := hE n hdim h2n Y X D ε y U ψ hrows t ht L hL C η₀ hη₀ r₀ hr₀
  obtain ⟨A₂, h₂⟩ := hE n hdim h2n Y X D ε y U ψ hrows t ht L hL C (min κc 1)
    (lt_min hκc one_pos) 8 (by norm_num)
  refine ⟨max A₁ A₂, fun D' ξ hξ hD s₀ z hs₀ hlo hup hy κ₀ Rl Cr hlim κ hκ slim q hsl hqt
    hst hconv => ⟨ρ, hρ, ?_⟩⟩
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
    ((le_max_left _ _).trans (hlo _)) (hup _) (hy _)
  obtain ⟨Φ₂, hsrc₂, h0₂, hctl₂⟩ := hk₂ (s₀ (κ₀ (κ k))) hs (z (κ₀ (κ k)))
    ((le_max_right _ _).trans (hlo _)) (hup _) (hy _)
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

/-- **(R-1a) over (R1a-1) alone**, (R1a-2) being proved. -/
theorem weakBckwdsDevSlabFarRowRadiusFloor_of_earlyChart
    (hE : WeakBckwdsDevSlabFarEarlyChartStatement.{u} E) :
    WeakBckwdsDevSlabFarRowRadiusFloorStatement.{u} E :=
  weakBckwdsDevSlabFarRowRadiusFloor_of_children hE weakBckwdsDevChartSliceBallCapture

end RicciFlow.Bamler.Structure
