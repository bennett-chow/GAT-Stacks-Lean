/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsFlatDevelopmentWAEarlyFarK1aSweep
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCurvBallPseudo
import RicciFlow.Bamler.Structure.WeakBckwdsDevNoExpansionCurvPastProof

/-! # (Curv‴-s) split (job J702)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_x_pp_no_expansion` (lines 7240–7290)
with `t* = T - 133`; Perelman, pseudolocality (§10 of arXiv:math/0211159); Shi, JDG 30 (1989).

Target: J690's child (Curv‴-s) `WeakBckwdsDevNoExpansionCurvEarlyOfProducersStatement`
(`WeakBckwdsFlatDevelopmentWAEarlyFarK1aSweep.lean:349`), the implication from the ‴ producers
(e12‴), (WC2‴), (D-K‴), (FX‴) to (Curv‴) `WeakBckwdsDevNoExpansionCurvEarlyStatement`.

The frozen Curv route is `weakBckwdsDevNoExpansionCurv_of_children (CurvPast) (CurvBall)` with
`CurvBall = weakBckwdsDevNoExpansionCurvBall_of_initialGeometry (CurvBallIG)` and
`CurvPast = weakBckwdsDevNoExpansionCurvPast_of_children (a1-R) (a1-P)`. These three closers
use the far hypothesis on `x'` only by passing it to their children, so their ‴ copies are
PROVED here verbatim:

* (CurvPast‴) `WeakBckwdsDevNoExpansionCurvPastEarlyStatement`, (CurvBall‴)
  `WeakBckwdsDevNoExpansionCurvBallEarlyStatement`, (IG‴)
  `WeakBckwdsDevNoExpansionCurvBallInitialGeometryEarlyStatement`: the frozen (a1), (a2),
  (a2-IG) with `x'` far at `T - 133` instead of at `t`;
* PROVED `weakBckwdsDevNoExpansionCurvEarly_of_children`: (CurvPast‴) ∧ (CurvBall‴) ⇒ (Curv‴),
  the copy of `weakBckwdsDevNoExpansionCurv_of_children` (Shi time-Lipschitz bound
  `closedRowShiTimeLipschitz`, proved and `x'`-free);
* PROVED `weakBckwdsDevNoExpansionCurvBallEarly_of_initialGeometryEarly`: (IG‴) ⇒ (CurvBall‴),
  the copy of `weakBckwdsDevNoExpansionCurvBall_of_initialGeometry` (pseudolocality
  `ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry_end`, proved and `x'`-free);
* PROVED `weakBckwdsDevNoExpansionCurvPastEarly_of_children`: (Rad‴) ∧ (Pot‴) ⇒ (CurvPast‴),
  the copy of `weakBckwdsDevNoExpansionCurvPast_of_children` ((Rad‴), (Pot‴) the frozen
  (a1-R), (a1-P) with `x'` early far; the `𝔽`-limit step is proved and `x'`-free);
* PROVED `weakBckwdsDevNoExpansionCurvEarlyOfProducers_of_children` and `…_of_leaves`:
  (Curv‴-s) over three open leaves, each an implication from the ‴ producers:
  - (Rad‴-s) `WeakBckwdsDevNoExpansionCurvPastRadiusEarlyOfProducersStatement`
    ((WC2‴) ∧ (D-K‴) ∧ (FX‴) ⇒ (Rad‴));
  - (Pot‴-s) `WeakBckwdsDevNoExpansionCurvPastPotentialEarlyOfProducersStatement`
    ((WC2‴) ∧ (D-K‴) ∧ (FX‴) ⇒ (Pot‴));
  - (IG‴-s) `WeakBckwdsDevNoExpansionCurvBallInitialGeometryEarlyOfProducersStatement`
    ((e12‴) ∧ (WC2‴) ∧ (D-K‴) ∧ (FX‴) ⇒ (IG‴)).

All three leaves run through the same hub, the ‴ copy of (PW-S)
`WeakBckwdsDevNoExpansionCurvPastWideSlabStatement` (via
`weakBckwdsDevNoExpansionCurvPastWideSlab_of_sweep hWC hDrift weakBckwdsDevWideSlabCentreLocate`
with `hWC` from (FX‴) and (WC2‴), `hDrift` from (D-K‴) and the proved
`weakBckwdsDevWideSlabRowDrift`); split them through a (PW-S‴) node first
(one job for (PW-S‴-s), then the three short copies over it).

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
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The ‴ statements -/

variable (E) in
/-- **(CurvPast‴)** The frozen (a1) `WeakBckwdsDevNoExpansionCurvPastStatement`
(`WeakBckwdsDevNoExpansionCurvSplit.lean:84`) with `x'` far at `T - 133` instead of at `t`.
Weaker than (a1) (`weakBckwdsDevKernelFar_of_earlier`). -/
def WeakBckwdsDevNoExpansionCurvPastEarlyStatement : Prop :=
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
    ∀ σ : ℝ, σ ∈ Ioo (0 : ℝ) 1 → ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
      ∀ s ∈ Icc ((X (L.subsequence i)).time - 100) ((X (L.subsequence i)).time - σ),
      ∀ z : (X (L.subsequence i)).data.M,
        weakBckwdsDevDist (X (L.subsequence i)) (X (L.subsequence i)).time
          (x' (L.subsequence i)) z < 10 →
        weakBckwdsDevRmNorm (X (L.subsequence i)) s z ≤ η

variable (E) in
/-- **(CurvBall‴)** The frozen (a2) `WeakBckwdsDevNoExpansionCurvBallStatement`
(`WeakBckwdsDevNoExpansionCurvSplit.lean:123`) with `x'` far at `T - 133` instead of at `t`.
Weaker than (a2). -/
def WeakBckwdsDevNoExpansionCurvBallEarlyStatement : Prop :=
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
    ∃ τ ∈ Ioo (0 : ℝ) 1, ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop,
      ∀ z : (X (L.subsequence i)).data.M,
        weakBckwdsDevDist (X (L.subsequence i)) (X (L.subsequence i)).time
          (x' (L.subsequence i)) z < 10 →
        ∀ σ ∈ Icc ((X (L.subsequence i)).time - τ) (X (L.subsequence i)).time,
        ∀ q : (X (L.subsequence i)).data.M,
          riemannianEDistOf ((X (L.subsequence i)).data.S.base.metric σ) z q ≤
            ENNReal.ofReal ρ →
          ∀ s ∈ Icc ((X (L.subsequence i)).time - τ) (X (L.subsequence i)).time,
            weakBckwdsDevRmNorm (X (L.subsequence i)) s q ≤ K

variable (E) in
/-- **(IG‴)** The frozen (a2-IG) `WeakBckwdsDevNoExpansionCurvBallInitialGeometryStatement`
(`WeakBckwdsDevNoExpansionCurvBallPseudo.lean:83`) with `x'` far at `T - 133` instead of at
`t`. Weaker than (a2-IG). -/
def WeakBckwdsDevNoExpansionCurvBallInitialGeometryEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ δ : ℝ, 0 < δ →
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
          RicciFlow.Pseudolocality.InitialGeometry
            (modelChangedMetric ((X (L.subsequence i)).data.S.base.metric
              ((X (L.subsequence i)).time + t₂)))
            (q : ModelChanged E (X (L.subsequence i)).data.M) r δ

/-! ## The two proved copies -/

/-- **(Curv‴) over (CurvPast‴) and (CurvBall‴).** Copy of
`weakBckwdsDevNoExpansionCurv_of_children`: `σ = min (τ/2) (η / (2(L+1)))`; (CurvPast‴) at
level `η/2` before `Tᵢ - σ`, Shi's time-Lipschitz bound from the slice `Tᵢ - σ` after it. -/
theorem weakBckwdsDevNoExpansionCurvEarly_of_children
    (hP : WeakBckwdsDevNoExpansionCurvPastEarlyStatement.{u} E)
    (hB : WeakBckwdsDevNoExpansionCurvBallEarlyStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₁, h₁⟩ := hP n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₂, h₂⟩ := hB n hdim h2n Y X D ε y U ψ hrows t ht L hL
  refine ⟨max A₁ A₂, fun A hA R x' hx' η hη => ?_⟩
  obtain ⟨τ, hτ, ρ, hρ, K, hK, hball⟩ := h₂ A ((le_max_right _ _).trans hA) R x' hx'
  obtain ⟨Lc, hLc, hlip⟩ :=
    closedRowShiTimeLipschitz (E := E) (by omega) τ ρ K hτ.1 hρ hK
  obtain ⟨σ, hσ0, hστ, hση⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ≤ τ / 2 ∧ σ ≤ η / (2 * (Lc + 1)) :=
    ⟨min (τ / 2) (η / (2 * (Lc + 1))), lt_min (by linarith [hτ.1]) (by positivity),
      min_le_left _ _, min_le_right _ _⟩
  have hσ1 : σ < 1 := lt_of_le_of_lt hστ (by linarith [hτ.2])
  have hpast := h₁ A ((le_max_left _ _).trans hA) R x' hx' σ ⟨hσ0, hσ1⟩ (η / 2)
    (by positivity)
  have hDt : Tendsto (fun i => D (L.subsequence i)) atTop atTop :=
    hrows.window_tendsto.comp L.strictMono.tendsto_atTop
  filter_upwards [hpast, hball, hDt.eventually_ge_atTop 1] with i hpi hbi hDi
  unfold WeakBckwdsDevCurvSmall
  intro s hs z hz
  change weakBckwdsDevRmNorm (X (L.subsequence i)) s z ≤ η
  rcases le_or_gt s ((X (L.subsequence i)).time - σ) with hsσ | hsσ
  · exact (hpi s ⟨hs.1, hsσ⟩ z hz).trans (by linarith)
  · have hreg : Icc ((X (L.subsequence i)).time - τ) (X (L.subsequence i)).time ⊆
        (X (L.subsequence i)).domain.regular := by
      refine (Icc_subset_Icc ?_ le_rfl).trans (hrows.regular (L.subsequence i))
      linarith [hrows.kernel_start (L.subsequence i), hτ.2]
    have h1 := hlip (X (L.subsequence i)) _ hreg z (hbi z hz) s ⟨by linarith, hs.2⟩
      ((X (L.subsequence i)).time - σ) ⟨by linarith, by linarith⟩
    have h2 := hpi ((X (L.subsequence i)).time - σ) ⟨by linarith, le_rfl⟩ z hz
    have h3 : |s - ((X (L.subsequence i)).time - σ)| ≤ σ := by
      rw [abs_le]
      constructor <;> linarith [hs.2]
    have h4 : Lc * |s - ((X (L.subsequence i)).time - σ)| ≤ η / 2 := by
      calc Lc * |s - ((X (L.subsequence i)).time - σ)| ≤ Lc * σ :=
            mul_le_mul_of_nonneg_left h3 hLc
        _ ≤ Lc * (η / (2 * (Lc + 1))) := mul_le_mul_of_nonneg_left hση hLc
        _ = Lc * η / (2 * (Lc + 1)) := by ring
        _ ≤ η / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    linarith

/-- **(CurvBall‴) over (IG‴).** Copy of `weakBckwdsDevNoExpansionCurvBall_of_initialGeometry`:
pseudolocality up to the final time (`a = 1`) at the base slice `Tᵢ - (e r)²`,
`r = min r₀ (1/2)`, `τ = (e r)²/2`, `K = 3/(e r)²`. -/
theorem weakBckwdsDevNoExpansionCurvBallEarly_of_initialGeometryEarly
    (hIG : WeakBckwdsDevNoExpansionCurvBallInitialGeometryEarlyStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvBallEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨δ, hδ, e, he, he1, hrow⟩ :=
    ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry_end (E := E) hdim h2n
      (a := 1) one_pos
  obtain ⟨A₀, hA₀⟩ := hIG n hdim h2n Y X D ε y U ψ hrows t ht L hL δ hδ
  refine ⟨A₀, fun A hA R x' hx' => ?_⟩
  obtain ⟨r₀, hr₀, hIGr⟩ := hA₀ A hA R x' hx'
  set r : ℝ := min r₀ (1 / 2) with hr_def
  have hr : 0 < r := lt_min hr₀ (by norm_num)
  have hr2 : r ≤ 1 / 2 := min_le_right _ _
  have her0 : 0 < e * r := mul_pos he hr
  have her : e * r ≤ 1 / 2 := by nlinarith
  have hτ : 0 < (e * r) ^ 2 := by positivity
  have hτ1 : (e * r) ^ 2 ≤ 1 / 4 := by nlinarith
  obtain ⟨ρ, hρ, hev⟩ := hIGr r ⟨hr, min_le_left _ _⟩ (-(e * r) ^ 2)
    ⟨by linarith, by linarith⟩
  have hDt : Tendsto (fun i => D (L.subsequence i)) atTop atTop :=
    hrows.window_tendsto.comp L.strictMono.tendsto_atTop
  refine ⟨(e * r) ^ 2 / 2, ⟨by positivity, by linarith⟩, ρ, hρ, 3 / (e * r) ^ 2,
    by positivity, ?_⟩
  filter_upwards [hev, hDt.eventually_ge_atTop 1] with i hi hDi z hz σ hσ q hq s hs
  have hσ' : σ ∈ Icc ((X (L.subsequence i)).time + -(e * r) ^ 2 / 2)
      (X (L.subsequence i)).time := ⟨by linarith [hσ.1], hσ.2⟩
  have hreg : Icc ((X (L.subsequence i)).time + -(e * r) ^ 2)
      ((X (L.subsequence i)).time + -(e * r) ^ 2 + (e * r) ^ 2) ⊆
        (X (L.subsequence i)).domain.regular := by
    refine (Icc_subset_Icc ?_ ?_).trans (hrows.regular (L.subsequence i))
    · linarith [hrows.kernel_start (L.subsequence i)]
    · linarith
  have hb := hrow (X (L.subsequence i)) ((X (L.subsequence i)).time + -(e * r) ^ 2) r hr
    hreg q (hi z hz σ hσ' q hq) (s - ((X (L.subsequence i)).time + -(e * r) ^ 2))
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [show (X (L.subsequence i)).time + -(e * r) ^ 2 +
      (s - ((X (L.subsequence i)).time + -(e * r) ^ 2)) = s by ring] at hb
  have hinv : 1 / (s - ((X (L.subsequence i)).time + -(e * r) ^ 2)) ≤
      1 / ((e * r) ^ 2 / 2) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [hs.1])
  have h2 : 1 / ((e * r) ^ 2 / 2) + 1 / (e * r) ^ 2 = 3 / (e * r) ^ 2 := by
    field_simp
    norm_num
  have hcn : weakBckwdsDevRmNorm (X (L.subsequence i)) s q =
      RicciFlow.Pseudolocality.curvatureNorm ((X (L.subsequence i)).data.S.base.metric s) q := by
    simp only [weakBckwdsDevRmNorm, RicciFlow.Pseudolocality.curvatureNorm,
      SolutionFamily.rm04, metricRm04_apply]
  rw [hcn]
  linarith

/-! ## (CurvPast‴) over its radius and potential floors -/

variable (E) in
/-- **(Rad‴)** The frozen (a1-R) `WeakBckwdsDevNoExpansionCurvPastRadiusStatement`
(`WeakBckwdsDevNoExpansionCurvPastProof.lean:90`) with `x'` far at `T - 133` instead of at `t`.
Weaker than (a1-R). -/
def WeakBckwdsDevNoExpansionCurvPastRadiusEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧
        ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ σ : ℝ, σ ∈ Ioo (0 : ℝ) 1 →
    ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, ∀ a ∈ Icc σ 100,
      ∀ z : (X (L.subsequence (ξ j))).data.M,
        weakBckwdsDevDist (X (L.subsequence (ξ j))) (X (L.subsequence (ξ j))).time
          (x' (L.subsequence (ξ j))) z < 10 →
        ENNReal.ofReal ρ ≤ curvatureRadius (weakBckwdsDevSlabRows h L hξ hD j).S z
          ((weakBckwdsDevSlabRows h L hξ hD j).T - a)

variable (E) in
/-- **(Pot‴)** The frozen (a1-P) `WeakBckwdsDevNoExpansionCurvPastPotentialStatement`
(`WeakBckwdsDevNoExpansionCurvPastProof.lean:136`) with `x'` far at `T - 133` instead of at
`t`. Weaker than (a1-P). -/
def WeakBckwdsDevNoExpansionCurvPastPotentialEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∃ A₀ : ℝ, ∀ A : ℝ, A₀ ≤ A → ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
    (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R ∧
      WeakBckwdsDevKernelFar (X i) ((X i).time - 133) A (x' i) ∧
        ∀ j, y i j (X i).time (x' i) = 0) →
    ∀ σ : ℝ, σ ∈ Ioo (0 : ℝ) 1 →
    ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, ∀ a ∈ Icc σ 100,
      ∀ z : (X (L.subsequence (ξ j))).data.M,
        weakBckwdsDevDist (X (L.subsequence (ξ j))) (X (L.subsequence (ξ j))).time
          (x' (L.subsequence (ξ j))) z < 10 →
        kernelPotential (weakBckwdsDevSlabRows h L hξ hD j).S.base.metric
          (weakBckwdsDevSlabRows h L hξ hD j).K ((weakBckwdsDevSlabRows h L hξ hD j).T - a)
          (weakBckwdsDevSlabRows h L hξ hD j).T (weakBckwdsDevSlabRows h L hξ hD j).p z ≤ ρ⁻¹

/-- **(CurvPast‴) over (Rad‴) and (Pot‴).** Copy of
`weakBckwdsDevNoExpansionCurvPast_of_children`: bad points along a subsequence carry the floors
of (Rad‴) and (Pot‴); along an `𝔽`-limit of the rows the generic step
`limitRowFloorPoints_exists_curvature_le_of_flat` with the proved flatness
`weakBckwdsDevFlatLimitCharts` gives a bad point with `|Rm| ≤ η / 2`. -/
theorem weakBckwdsDevNoExpansionCurvPastEarly_of_children
    (hrad : WeakBckwdsDevNoExpansionCurvPastRadiusEarlyStatement.{u} E)
    (hpot : WeakBckwdsDevNoExpansionCurvPastPotentialEarlyStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvPastEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨A₁, h₁⟩ := hrad n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₂, h₂⟩ := hpot n hdim h2n Y X D ε y U ψ hrows t ht L hL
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
        (x' (L.subsequence (ξ j))) z < 10 ∧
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

/-! ## The two open children of (Curv‴-s) -/

variable (E) in
/-- **(CurvPast‴-s) (CurvPast‴) from (WC2‴), (D-K‴) and (FX‴).** Copy, with `x'` early far, of
the frozen (a1) route `weakBckwdsDevNoExpansionCurvPast_of_children
(weakBckwdsDevNoExpansionCurvPastRadius_of_slab hPWS)
(weakBckwdsDevNoExpansionCurvPastPotential_of_widePotential
(weakBckwdsDevNoExpansionCurvPastWidePotential_of_slab hPWS))` with
`hPWS = weakBckwdsDevNoExpansionCurvPastWideSlab_of_sweep hWC hDrift
weakBckwdsDevWideSlabCentreLocate`, `hWC = weakBckwdsDevWideSlabWorldlineChart_of_children
(…WorldlinePoint_of_staticCone fx) (…FarChart_of_staticCone sc)` (WC1 from (FX‴), WC2 =
(WC2‴)), `hDrift = weakBckwdsDevWideSlabCentreDrift_of_children (D-K‴)
weakBckwdsDevWideSlabRowDrift`. *Why true.* The frozen route; each closer passes `x'` through,
and every use of far-ness is through the ‴ producers (or, where a proved frozen leaf needs
far-ness at `t`, through `weakBckwdsDev_eventually_far_of_earlyFar`). Split through a (PW-S‴)
node (the ‴ copy of `WeakBckwdsDevNoExpansionCurvPastWideSlabStatement`) first. Size 200–350. -/
def WeakBckwdsDevNoExpansionCurvPastEarlyOfProducersStatement : Prop :=
  WeakBckwdsDevWideSlabFarChartEarlyStatement.{u} E →
    WeakBckwdsDevWideSlabCentreCurvEarlyStatement.{u} E →
    WeakBckwdsDevStaticConeFarKernelEarlyStatement.{u} E →
    WeakBckwdsDevNoExpansionCurvPastEarlyStatement.{u} E

variable (E) in
/-- **(IG‴-s) (IG‴) from (e12‴), (WC2‴), (D-K‴) and (FX‴).** Copy, with `x'` early far, of
`weakBckwdsDevNoExpansionCurvBallInitialGeometry_of_children
(weakBckwdsDevNoExpansionCurvBallSliceChart_of_centreChart (e12‴))
(weakBckwdsDevNoExpansionCurvPastWide_of_slab_widePotential hPWS hPWP)`, `hPWS` as in
(CurvPast‴-s), `hPWP = weakBckwdsDevNoExpansionCurvPastWidePotential_of_slab hPWS`. *Why true.*
The frozen route with `x'` passed through; shares the (PW-S‴) hub with (CurvPast‴-s).
Size 150–300 over (PW-S‴). -/
def WeakBckwdsDevNoExpansionCurvBallInitialGeometryEarlyOfProducersStatement : Prop :=
  WeakBckwdsDevFarCentreEarlyChartEarlyStatement.{u} E →
    WeakBckwdsDevWideSlabFarChartEarlyStatement.{u} E →
    WeakBckwdsDevWideSlabCentreCurvEarlyStatement.{u} E →
    WeakBckwdsDevStaticConeFarKernelEarlyStatement.{u} E →
    WeakBckwdsDevNoExpansionCurvBallInitialGeometryEarlyStatement.{u} E

/-- **(Curv‴-s) over (CurvPast‴-s) and (IG‴-s).** -/
theorem weakBckwdsDevNoExpansionCurvEarlyOfProducers_of_children
    (hP : WeakBckwdsDevNoExpansionCurvPastEarlyOfProducersStatement.{u} E)
    (hIG : WeakBckwdsDevNoExpansionCurvBallInitialGeometryEarlyOfProducersStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvEarlyOfProducersStatement.{u} E :=
  fun he12 hWC2 hDK hFX =>
    weakBckwdsDevNoExpansionCurvEarly_of_children (hP hWC2 hDK hFX)
      (weakBckwdsDevNoExpansionCurvBallEarly_of_initialGeometryEarly (hIG he12 hWC2 hDK hFX))

/-! ## (CurvPast‴-s) over its two open children -/

variable (E) in
/-- **(Rad‴-s) (Rad‴) from (WC2‴), (D-K‴) and (FX‴).** Copy, with `x'` early far, of the frozen
`weakBckwdsDevNoExpansionCurvPastRadius_of_slab hPWS`
(`= …CurvPastRadius_of_wideRadius (…CurvPastWideRadius_of_slab hPWS)`), `hPWS` as in
(CurvPast‴-s). *Why true.* The frozen route with `x'` passed through. Size 100–200 over a
(PW-S‴) node. -/
def WeakBckwdsDevNoExpansionCurvPastRadiusEarlyOfProducersStatement : Prop :=
  WeakBckwdsDevWideSlabFarChartEarlyStatement.{u} E →
    WeakBckwdsDevWideSlabCentreCurvEarlyStatement.{u} E →
    WeakBckwdsDevStaticConeFarKernelEarlyStatement.{u} E →
    WeakBckwdsDevNoExpansionCurvPastRadiusEarlyStatement.{u} E

variable (E) in
/-- **(Pot‴-s) (Pot‴) from (WC2‴), (D-K‴) and (FX‴).** Copy, with `x'` early far, of the frozen
`weakBckwdsDevNoExpansionCurvPastPotential_of_widePotential
(weakBckwdsDevNoExpansionCurvPastWidePotential_of_slab hPWS)` (`ϱ = 10`; the latter is
`…WidePotential_of_density (…WideRadius_of_slab hPWS) (…WideKernelW1_of_slabOnly hPWS)`),
`hPWS` as in (CurvPast‴-s). *Why true.* The frozen route with `x'` passed through. Size
100–200 over a (PW-S‴) node. -/
def WeakBckwdsDevNoExpansionCurvPastPotentialEarlyOfProducersStatement : Prop :=
  WeakBckwdsDevWideSlabFarChartEarlyStatement.{u} E →
    WeakBckwdsDevWideSlabCentreCurvEarlyStatement.{u} E →
    WeakBckwdsDevStaticConeFarKernelEarlyStatement.{u} E →
    WeakBckwdsDevNoExpansionCurvPastPotentialEarlyStatement.{u} E

/-- **(CurvPast‴-s) over (Rad‴-s) and (Pot‴-s).** -/
theorem weakBckwdsDevNoExpansionCurvPastEarlyOfProducers_of_children
    (hR : WeakBckwdsDevNoExpansionCurvPastRadiusEarlyOfProducersStatement.{u} E)
    (hP : WeakBckwdsDevNoExpansionCurvPastPotentialEarlyOfProducersStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvPastEarlyOfProducersStatement.{u} E :=
  fun hWC2 hDK hFX => weakBckwdsDevNoExpansionCurvPastEarly_of_children (hR hWC2 hDK hFX)
    (hP hWC2 hDK hFX)

/-- **(Curv‴-s) over its three open leaves** (Rad‴-s), (Pot‴-s), (IG‴-s). -/
theorem weakBckwdsDevNoExpansionCurvEarlyOfProducers_of_leaves
    (hR : WeakBckwdsDevNoExpansionCurvPastRadiusEarlyOfProducersStatement.{u} E)
    (hP : WeakBckwdsDevNoExpansionCurvPastPotentialEarlyOfProducersStatement.{u} E)
    (hIG : WeakBckwdsDevNoExpansionCurvBallInitialGeometryEarlyOfProducersStatement.{u} E) :
    WeakBckwdsDevNoExpansionCurvEarlyOfProducersStatement.{u} E :=
  weakBckwdsDevNoExpansionCurvEarlyOfProducers_of_children
    (weakBckwdsDevNoExpansionCurvPastEarlyOfProducers_of_children hR hP) hIG

end RicciFlow.Bamler.Structure
