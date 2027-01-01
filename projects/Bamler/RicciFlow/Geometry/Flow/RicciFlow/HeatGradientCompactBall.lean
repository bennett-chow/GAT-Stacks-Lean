/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.InitialDistanceCutoff
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.InitialDistanceLaplacian
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.InitialConnectionClosedSlab
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.SectionalFromCurvatureBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Curvature.TowerBridge
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall
import RicciFlow.Geometry.Flow.RicciFlow.HeatGradientEstimate


/-!
# Interior gradient estimate for the heat equation on relatively compact balls

The local interior gradient estimate `heat_gradNormSq_le_of_flowMetricBall` of
`RicciFlow.Geometry.Flow.RicciFlow.HeatGradientEstimate` assumes complete time slices: its cutoff
is DifferentialGeometry's time-dependent distance cutoff `FlowMetricBall.shiParabolicCutoff`,
whose barrier at a point uses a minimizing geodesic of the complete slice. This file proves the
same estimate with completeness replaced by compactness of one closed ball, the form needed for
Bamler's regular charts (journal Lemma 9.15, the project notes gap G3).

## The cutoff

The cutoff is DifferentialGeometry's time-independent *initial-distance cutoff*
`ShiInitialDistanceCutoff` (the cutoff of its compact-ball local Shi estimates): a profile of the
distance `d_{g_0}(p, ·)` at the initial time of the window, equal to `1` on the closed ball of
radius `ρ/4` and supported in the open ball of radius `ρ/2`. Its barriers come from a Calabi
support function of `d_{g_0}(p, ·)` built from a minimizing geodesic inside the compact closed
ball `B̄_{g_0}(p, ρ)` (local Hopf–Rinow) and a Hessian comparison under a sectional curvature lower
bound. Since the cutoff does not move with the flow, `□ χ = -Δ_{g_t} χ`, and the Laplacian of
`d_{g_0}` for the metric `g_t` differs from its `g_0`-Laplacian by the difference of the
Levi-Civita connections of `g_t` and `g_0`, which is bounded by the time integral of `|∇Rm|`.

So, besides `|Rm| ≤ ρ⁻²`, the estimate takes a bound `|∇Rm| ≤ H₁ ρ⁻³` on the window. The
consumers obtain it from DifferentialGeometry's compact-ball local Shi estimate
`shi_curvDerivNorm_on_terminal_ball`, run on a longer window; the constants then depend only on
`n` (see `Bamler.StdParabolic.conclB_order_one`).

## Main results

* `parabolicCutoffOfInitialDistance`: an initial-distance cutoff whose connection term is bounded
  by a constant is a `ParabolicCutoff` for the Bernstein estimate.
* `initialCutoffError_mul_sq_le`: at window length `θ ρ²`, `θ ≤ 1`, the cutoff error times `ρ²`
  is at most `compactBallCutoffBound n H₁`, independent of `ρ`.
* `heat_gradNormSq_le_of_initialBall`: the estimate on the window `[0, θ ρ²]`.
* `heat_gradNormSq_le_of_compactBall`: **the local interior gradient estimate on a relatively
  compact ball.** If `B̄_{g_{q - θρ²}}(p, ρ)` is compact, `|Rm| ≤ ρ⁻²` and `|∇Rm| ≤ H₁ ρ⁻³` on it
  for times in `[q - θρ², q]` (all interior times of the flow and of the solution), and
  `|u| ≤ A` there, then `ρ² |∇u|²(q, p) ≤ C(n, H₁) A²`, with `θ = compactBallTheta n H₁` and
  `C(n, H₁) = compactBallConst n H₁`.

No completeness of any time slice is assumed.
-/

open Set Filter Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis (CutoffProfile.derivBound CutoffProfile.derivBound_nonneg)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RicciFlow.Geometry.HeatGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- **An initial-distance cutoff with bounded connection term is a parabolic cutoff.** Let
`cut` be one of DifferentialGeometry's initial-distance cutoffs on the window `[0, T]`, with
gradient constant `A`, barrier bound `B + Dc √χ Θ` and constant connection term `Θ ≥ 0`. Then
`χ(t, y) = cut.chi y` is a `ParabolicCutoff` of the flow with error `max A (B + Dc Θ)`. -/
def parabolicCutoffOfInitialDistance [IsManifold I 1 M]
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D} {T r₁ r₂ A B Dc Θ : ℝ}
    {p : M} (cut : ShiInitialDistanceCutoff S T p r₁ r₂ A B Dc (fun _ _ => Θ))
    (hA : 0 ≤ A) (hDc : 0 ≤ Dc) (hΘ : 0 ≤ Θ) :
    ParabolicCutoff (flowG S) T (max A (B + Dc * Θ)) where
  chi _ y := cut.chi y
  support := cut.support
  err_nonneg := hA.trans (le_max_left _ _)
  support_compact := cut.support_compact
  support_zero _ _ x hx := cut.support_zero x hx
  range _ _ x := cut.chi_mem_Icc x
  joint_cont := (cut.chi_continuous.comp continuous_snd).continuousOn
  lowerSupport t ht htpos x hx := by
    obtain ⟨supp⟩ := cut.lower_support t ⟨htpos, ht.2⟩ x hx
    refine ⟨supp.toCutoffLowerSupport (le_max_left _ _) ?_ (cut.chi_mem_Icc x).1⟩
    have hsq : Real.sqrt (cut.chi x) ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (cut.chi_mem_Icc x).2
    have h1 : Dc * Real.sqrt (cut.chi x) * Θ ≤ Dc * Θ := by
      have := mul_le_mul_of_nonneg_left hsq hDc
      nlinarith
    exact (by linarith : B + Dc * Real.sqrt (cut.chi x) * Θ ≤ B + Dc * Θ).trans
      (le_max_right _ _)

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- The parabolic cutoff of an initial-distance cutoff is the cutoff itself, constant in time. -/
@[simp] theorem parabolicCutoffOfInitialDistance_chi [IsManifold I 1 M]
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    {T r₁ r₂ A B Dc Θ : ℝ} {p : M}
    (cut : ShiInitialDistanceCutoff S T p r₁ r₂ A B Dc (fun _ _ => Θ))
    (hA : 0 ≤ A) (hDc : 0 ≤ Dc) (hΘ : 0 ≤ Θ) (t : ℝ) (y : M) :
    (parabolicCutoffOfInitialDistance cut hA hDc hΘ).chi t y = cut.chi y :=
  rfl

/-- The cutoff error at unit scale, `compactBallCutoffBound n H₁`: for `θ ≤ 1`, the error of the
initial-distance cutoff at scale `ρ` on the window `[0, θ ρ²]`, with `|∇Rm| ≤ H₁ ρ⁻³`, is at most
`compactBallCutoffBound n H₁ / ρ²` (`initialCutoffError_mul_sq_le`). -/
def compactBallCutoffBound (d : ℕ) (H₁ : ℝ) : ℝ :=
  64 * shiCutoffDerivSqConst * Real.exp (2 * (d : ℝ) ^ 2) +
    (72 * (d : ℝ) + 64) * CutoffProfile.derivBound * Real.exp (2 * (d : ℝ) ^ 2) +
    24 * Real.sqrt shiCutoffDerivSqConst * (d : ℝ) * Real.sqrt ((d : ℝ) ^ 5) *
      Real.exp (5 * (d : ℝ) ^ 2) * H₁

theorem compactBallCutoffBound_nonneg (d : ℕ) {H₁ : ℝ} (hH₁ : 0 ≤ H₁) :
    0 ≤ compactBallCutoffBound d H₁ := by
  have := shiCutoffDerivSqConst_nonneg
  have := CutoffProfile.derivBound_nonneg
  unfold compactBallCutoffBound
  positivity

/-- The window fraction `θ(n, H₁) = 1 / (68 F + 1) ∈ (0, 1]`, `F = compactBallCutoffBound n H₁`, of
the compact-ball gradient estimate. -/
def compactBallTheta (d : ℕ) (H₁ : ℝ) : ℝ := 1 / (68 * compactBallCutoffBound d H₁ + 1)

/-- The constant `C(n, H₁) = 2 / θ(n, H₁)` of the compact-ball gradient estimate
`ρ² |∇u|² ≤ C(n, H₁) A²`. -/
def compactBallConst (d : ℕ) (H₁ : ℝ) : ℝ := 2 / compactBallTheta d H₁

theorem compactBallTheta_spec (d : ℕ) {H₁ : ℝ} (hH₁ : 0 ≤ H₁) :
    0 < compactBallTheta d H₁ ∧ compactBallTheta d H₁ ≤ 1 ∧
      68 * compactBallCutoffBound d H₁ * compactBallTheta d H₁ ≤ 1 := by
  have hF := compactBallCutoffBound_nonneg d hH₁
  have hpos : 0 < 68 * compactBallCutoffBound d H₁ + 1 := by linarith
  refine ⟨div_pos one_pos hpos, (div_le_one hpos).2 (by linarith), ?_⟩
  unfold compactBallTheta
  rw [mul_one_div, div_le_one hpos]
  linarith

theorem compactBallConst_pos (d : ℕ) {H₁ : ℝ} (hH₁ : 0 ≤ H₁) : 0 < compactBallConst d H₁ :=
  div_pos two_pos (compactBallTheta_spec d hH₁).1

/-- **Scale invariance of the cutoff error.** With `T = θ ρ²`, `θ ∈ [0, 1]`, the curvature bound
`|Rm|² ≤ K = ρ⁻⁴`, radii `ρ/4 < ρ/2`, sectional bound `-ρ⁻²`, and connection term
`Θ = T H₁ ρ⁻³`, the error `max A (B + D Θ)` of DifferentialGeometry's initial-distance cutoff
(`shiInitialCutoffA`, `shiInitialCutoffB`, `shiInitialCutoffD`, with the Laplacian constants of
`initialDistanceFlowLaplacianBoundOn_of_solution` and the connection constant of
`initialConnectionDifferenceBound_of_metric_regular`) satisfies
`max A (B + D Θ) · ρ² ≤ compactBallCutoffBound n H₁`. -/
theorem initialCutoffError_mul_sq_le (n : ℕ) {ρ θ H₁ : ℝ} (hρ : 0 < ρ) (hθ : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hH₁ : 0 ≤ H₁) :
    max (shiInitialCutoffA n (θ * ρ ^ 2) (((ρ ^ 2)⁻¹) ^ 2) (ρ / 4) (ρ / 2))
      (shiInitialCutoffB n (θ * ρ ^ 2) (((ρ ^ 2)⁻¹) ^ 2) (ρ / 4) (ρ / 2)
          ((n : ℝ) * Real.exp (2 * ((n : ℝ) ^ 2 * Real.sqrt (((ρ ^ 2)⁻¹) ^ 2)) * (θ * ρ ^ 2)) *
            (2 / (ρ / 4) + Real.sqrt (-(-(ρ ^ 2)⁻¹)))) +
        shiInitialCutoffD (ρ / 4) (ρ / 2)
          ((n : ℝ) * Real.exp (2 * ((n : ℝ) ^ 2 * Real.sqrt (((ρ ^ 2)⁻¹) ^ 2)) * (θ * ρ ^ 2)) *
            (3 * Real.sqrt ((n : ℝ) ^ 5) *
              Real.exp (3 * ((n : ℝ) ^ 2 * Real.sqrt (((ρ ^ 2)⁻¹) ^ 2)) * (θ * ρ ^ 2)))) *
          (θ * ρ ^ 2 * (H₁ / ρ ^ 3))) * ρ ^ 2 ≤
      compactBallCutoffBound n H₁ := by
  have hsqrtK : Real.sqrt (((ρ ^ 2)⁻¹) ^ 2) = (ρ ^ 2)⁻¹ := Real.sqrt_sq (by positivity)
  have hnK : (n : ℝ) ^ 2 * (ρ ^ 2)⁻¹ * (θ * ρ ^ 2) = (n : ℝ) ^ 2 * θ := by
    field_simp
  have hk : 2 / (ρ / 2 - ρ / 4) = 8 / ρ := by field_simp; norm_num
  have hsq : Real.sqrt (-(-(ρ ^ 2)⁻¹)) = ρ⁻¹ := by
    rw [neg_neg, Real.sqrt_inv, Real.sqrt_sq hρ.le]
  have h2 : 2 * ((n : ℝ) ^ 2 * (ρ ^ 2)⁻¹) * (θ * ρ ^ 2) = 2 * ((n : ℝ) ^ 2 * θ) := by
    rw [← hnK]; ring
  have h3 : 3 * ((n : ℝ) ^ 2 * (ρ ^ 2)⁻¹) * (θ * ρ ^ 2) = 3 * ((n : ℝ) ^ 2 * θ) := by
    rw [← hnK]; ring
  rw [hsqrtK, h2, h3, hsq]
  unfold shiInitialCutoffA shiInitialCutoffB shiInitialCutoffD
  rw [hsqrtK, h2, hk]
  set E2 := Real.exp (2 * ((n : ℝ) ^ 2 * θ)) with hE2def
  set E3 := Real.exp (3 * ((n : ℝ) ^ 2 * θ)) with hE3def
  set Csq := shiCutoffDerivSqConst
  set Ce := CutoffProfile.derivBound
  have hCsq : 0 ≤ Csq := shiCutoffDerivSqConst_nonneg
  have hCe : 0 ≤ Ce := CutoffProfile.derivBound_nonneg
  have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
  have hE2 : E2 ≤ Real.exp (2 * (n : ℝ) ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
  have hE3 : E3 ≤ Real.exp (3 * (n : ℝ) ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
  have hE20 : 0 ≤ E2 := (Real.exp_pos _).le
  have hE30 : 0 ≤ E3 := (Real.exp_pos _).le
  have hA : Csq * (8 / ρ) ^ 2 * E2 * ρ ^ 2 = 64 * Csq * E2 := by field_simp; ring
  have hB : (Ce * (8 / ρ) * ((n : ℝ) * E2 * (2 / (ρ / 4) + ρ⁻¹)) +
      Ce * (8 / ρ) ^ 2 * E2) * ρ ^ 2 = (72 * (n : ℝ) + 64) * Ce * E2 := by
    field_simp; ring
  have hD : Real.sqrt Csq * (8 / ρ) * ((n : ℝ) * E2 * (3 * Real.sqrt ((n : ℝ) ^ 5) * E3)) *
      (θ * ρ ^ 2 * (H₁ / ρ ^ 3)) * ρ ^ 2 =
      24 * Real.sqrt Csq * (n : ℝ) * Real.sqrt ((n : ℝ) ^ 5) * (E2 * E3 * θ) * H₁ := by
    field_simp; ring
  have h5 : E2 * E3 * θ ≤ Real.exp (5 * (n : ℝ) ^ 2) := by
    calc E2 * E3 * θ ≤ Real.exp (2 * (n : ℝ) ^ 2) * Real.exp (3 * (n : ℝ) ^ 2) * 1 := by
          gcongr
      _ = Real.exp (5 * (n : ℝ) ^ 2) := by rw [mul_one, ← Real.exp_add]; ring_nf
  have ha : 64 * Csq * E2 ≤ 64 * Csq * Real.exp (2 * (n : ℝ) ^ 2) := by gcongr
  have hb : (72 * (n : ℝ) + 64) * Ce * E2 ≤
      (72 * (n : ℝ) + 64) * Ce * Real.exp (2 * (n : ℝ) ^ 2) := by gcongr
  have hc : 24 * Real.sqrt Csq * (n : ℝ) * Real.sqrt ((n : ℝ) ^ 5) * (E2 * E3 * θ) * H₁ ≤
      24 * Real.sqrt Csq * (n : ℝ) * Real.sqrt ((n : ℝ) ^ 5) *
        Real.exp (5 * (n : ℝ) ^ 2) * H₁ := by gcongr
  have ha0 : 0 ≤ 64 * Csq * Real.exp (2 * (n : ℝ) ^ 2) := by positivity
  have hb0 : 0 ≤ (72 * (n : ℝ) + 64) * Ce * Real.exp (2 * (n : ℝ) ^ 2) := by positivity
  have hc0 : 0 ≤ 24 * Real.sqrt Csq * (n : ℝ) * Real.sqrt ((n : ℝ) ^ 5) *
      Real.exp (5 * (n : ℝ) ^ 2) * H₁ := by positivity
  rw [max_mul_of_nonneg _ _ (by positivity), add_mul, hA, hB, hD]
  unfold compactBallCutoffBound
  exact max_le (by linarith) (by linarith)

/-- **Compact-ball gradient estimate on the window `[0, θ ρ²]`.** Let `θ = compactBallTheta n H₁`.
If the times `[0, θ ρ²]` are interior times of the flow and of the solution `u` of the heat
equation, the closed ball `B̄_{g_0}(p, ρ)` is compact, and on it `|Rm| ≤ ρ⁻²`,
`|∇Rm| ≤ H₁ ρ⁻³` and `|u| ≤ A` for all times of the window, then
`ρ² |∇u|²(θ ρ², p) ≤ C(n, H₁) A²`. -/
theorem heat_gradNormSq_le_of_initialBall [NeZero (Module.finrank ℝ E)]
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn S)
    {ρ H₁ : ℝ} (hρ : 0 < ρ) (hH₁ : 0 ≤ H₁)
    (hreg : Icc 0 (compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2) ⊆ D.regular) (p : M)
    (hball : IsCompact (riemannianClosedBallOf (S.base.metric 0) p ρ))
    (hcurv : ∀ s ∈ Icc 0 (compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2),
      ∀ y ∈ riemannianClosedBallOf (S.base.metric 0) p ρ,
        curvDerivNorm 0 (S.base.metric s) y ≤ (ρ ^ 2)⁻¹)
    (hshi : ∀ s ∈ Icc 0 (compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2),
      ∀ y ∈ riemannianClosedBallOf (S.base.metric 0) p ρ,
        curvDerivNorm 1 (S.base.metric s) y ≤ H₁ / ρ ^ 3)
    {Du : RealTimeInterval} {u : ℝ → M → ℝ} (hu : IsHeatOn Du (flowG S) u)
    (hDu : Icc 0 (compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2) ⊆ Du.regular)
    {A : ℝ} (hA : 0 ≤ A)
    (huA : ∀ s ∈ Icc 0 (compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2),
      ∀ y ∈ riemannianClosedBallOf (S.base.metric 0) p ρ, |u s y| ≤ A) :
    ρ ^ 2 * gradNormSq (S.base.metric (compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2))
        (u (compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2)) p ≤
      compactBallConst (Module.finrank ℝ E) H₁ * A ^ 2 := by
  classical
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  set n := Module.finrank ℝ E with hn
  obtain ⟨hθ, hθ1, hθF⟩ := compactBallTheta_spec n hH₁
  set θ := compactBallTheta n H₁ with hθdef
  set F := compactBallCutoffBound n H₁ with hFdef
  set T := θ * ρ ^ 2 with hTdef
  have hT : 0 < T := by positivity
  set Ball := riemannianClosedBallOf (S.base.metric 0) p ρ with hBall
  set K : ℝ := ((ρ ^ 2)⁻¹) ^ 2 with hKdef
  have hsqrtK : Real.sqrt K = (ρ ^ 2)⁻¹ := Real.sqrt_sq (by positivity)
  have hcurvK : ∀ s ∈ Icc 0 T, ∀ y : M,
      riemannianEDistOf (S.base.metric 0) p y ≤ ENNReal.ofReal ρ →
        nablaKRm04NormSqIntrinsic S 0 s y ≤ K := by
    intro s hs y hy
    rw [← curvNormSq_eq S 0 s y]
    have h1 := hcurv s hs y hy
    have h0 : 0 ≤ curvDerivNormSq 0 (S.base.metric s) y := normSq0S_nonneg _ _ _ _
    calc curvDerivNormSq 0 (S.base.metric s) y
        = Real.sqrt (curvDerivNormSq 0 (S.base.metric s) y) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ K := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  have hslab : Icc 0 T ⊆ D.carrier := hreg.trans D.regular_subset
  have hreg' : Ioc 0 T ⊆ D.regular := Ioc_subset_Icc_self.trans hreg
  have hgram : ∀ (x₀ : M) (i j : Fin n),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun q : ℝ × M => DifferentialGeometry.Tensor.Coordinates.chartGramMatrix
          (S.base.metric q.1) x₀ q.2 i j)
        (Icc 0 T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) :=
    fun x₀ i j => hS.smoothMetric.chartGramMatrix_contDiffOn (G := S.family) hreg x₀ i j
  -- the connection difference
  set Θ : ℝ := T * (H₁ / ρ ^ 3) with hΘdef
  have hΘ : 0 ≤ Θ := by positivity
  have hint : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ball, nablaRmTimeIntegral S t x ≤ Θ := by
    intro t ht x hx
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (C := H₁ / ρ ^ 3)
      (f := fun s => Real.sqrt (nablaKRm04NormSqIntrinsic S 1 s x)) (by
        intro s hs
        rw [uIoc_of_le ht.1.le] at hs
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), ← curvNormSq_eq S 1 s x]
        exact hshi s ⟨hs.1.le, hs.2.trans ht.2⟩ x hx)
    calc nablaRmTimeIntegral S t x ≤ ‖nablaRmTimeIntegral S t x‖ := Real.le_norm_self _
      _ ≤ H₁ / ρ ^ 3 * |t - 0| := h
      _ ≤ Θ := by
        rw [sub_zero, abs_of_pos ht.1, hΘdef, mul_comm]
        exact mul_le_mul_of_nonneg_right ht.2 (by positivity)
  have hdiff0 := initialConnectionDifferenceBound_of_metric_regular S hS hT hslab hreg' hgram
    (B := Ball) (fun s hs y hy => hcurvK s hs y hy)
  set Cc0 : ℝ := 3 * Real.sqrt ((n : ℝ) ^ 5) *
    Real.exp (3 * ((n : ℝ) ^ 2 * Real.sqrt K) * T) with hCc0def
  have hCc0 : 0 ≤ Cc0 := by positivity
  have hdiff : InitialConnectionDifferenceBound S T Ball Cc0 (fun _ _ => Θ) := by
    intro t ht x hx v w
    refine (hdiff0 t ht x hx v w).trans ?_
    have := hint t ht x hx
    have h1 : 0 ≤ Real.sqrt ((S.base.metric 0).inner x v v) := Real.sqrt_nonneg _
    have h2 : 0 ≤ Real.sqrt ((S.base.metric 0).inner x w w) := Real.sqrt_nonneg _
    gcongr
  -- the Laplacian of the initial distance
  have hsec : ∀ y : M, riemannianEDistOf (S.base.metric 0) p y ≤ ENNReal.ofReal ρ →
      SectionalBoundedBelowAt (S.base.metric 0) y (-(ρ ^ 2)⁻¹) :=
    fun y hy => sectionalBoundedBelowAt_of_curvature_bound S (by positivity) y
      (hcurvK 0 ⟨le_rfl, hT.le⟩ y hy)
  have hlap := initialDistanceFlowLaplacianBoundOn_of_solution S hS hT hslab hreg'
    (fun s hs y hy => hcurvK s hs y hy) (r₁ := ρ / 4) (by positivity) hCc0
    (Ksec := -(ρ ^ 2)⁻¹) (Theta := fun _ _ => Θ) (fun _ _ _ => hΘ) hdiff p
  set E2 : ℝ := Real.exp (2 * ((n : ℝ) ^ 2 * Real.sqrt K) * T) with hE2def
  set Clap : ℝ := (n : ℝ) * E2 * (2 / (ρ / 4) + Real.sqrt (-(-(ρ ^ 2)⁻¹))) with hClapdef
  set Cc : ℝ := (n : ℝ) * E2 * Cc0 with hCcdef
  have hClap : 0 ≤ Clap := by positivity
  have hCc : 0 ≤ Cc := by positivity
  obtain ⟨cut⟩ := nonempty_shiInitialDistanceCutoff_of_solution S hS p hT hslab hreg' hball
    (by simp only [Left.neg_nonpos_iff]; positivity) hsec hcurvK (r₁ := ρ / 4) (r₂ := ρ / 2)
    (by positivity) (by linarith) (by linarith) hClap hCc (fun _ _ => hΘ) hlap
  set A' := shiInitialCutoffA n T K (ρ / 4) (ρ / 2) with hA'def
  set B' := shiInitialCutoffB n T K (ρ / 4) (ρ / 2) Clap with hB'def
  set D' := shiInitialCutoffD (ρ / 4) (ρ / 2) Cc with hD'def
  have hA'0 : 0 ≤ A' := shiInitialCutoffA_nonneg _ _ _ _ _
  have hB'0 : 0 ≤ B' := shiInitialCutoffB_nonneg _ (by linarith) hClap
  have hD'0 : 0 ≤ D' := shiInitialCutoffD_nonneg (by linarith) hCc
  set ε := max A' (B' + D' * Θ) with hεdef
  let pc := parabolicCutoffOfInitialDistance cut hA'0 hD'0 hΘ
  have hpc : ∀ t y, pc.chi t y = cut.chi y := fun t y => rfl
  have hεF : ε * ρ ^ 2 ≤ F := initialCutoffError_mul_sq_le n hρ hθ.le hθ1 hH₁
  have hε0 : 0 ≤ ε := hA'0.trans (le_max_left _ _)
  have hεT : ε * T ≤ F * θ := by
    rw [hTdef, ← mul_assoc, mul_comm ε θ, mul_assoc, mul_comm F θ]
    exact mul_le_mul_of_nonneg_left hεF hθ.le
  have hsmall : 34 * ε * T ≤ 1 / 2 := by nlinarith
  have huA' : ∀ t ∈ Icc 0 T, ∀ x, 0 < pc.chi t x → |u t x| ≤ A := by
    intro t ht x hx
    rw [hpc] at hx
    have hxs : x ∈ cut.support := by
      by_contra hns
      rw [cut.support_zero x hns] at hx
      exact lt_irrefl 0 hx
    have hd := cut.support_subset_ball hxs
    exact huA t ht x (le_of_lt (hd.trans_le (ENNReal.ofReal_le_ofReal (by linarith))))
  have hcore := heat_gradNormSq_cutoff_le hS pc hT hreg hu hDu hA hsmall huA'
    T ⟨hT.le, le_rfl⟩ p
  have hchi : pc.chi T p = 1 := by
    rw [hpc]
    exact cut.chi_eq_one p (by rw [riemannianEDistOf_self]; exact bot_le)
  rw [hchi, one_pow, mul_one] at hcore
  set G := gradNormSq (S.base.metric T) (u T) p with hG
  have hεT' : ε * T ≤ 1 / 68 := by linarith
  have h9 : A ^ 2 * (ε * T) ≤ A ^ 2 * (1 / 68) := mul_le_mul_of_nonneg_left hεT' (sq_nonneg A)
  have hTG : T * G ≤ 2 * A ^ 2 := by
    have h1 : 9 * ε * A ^ 2 * T = 9 * (A ^ 2 * (ε * T)) := by ring
    have h2 : 0 ≤ A ^ 2 := sq_nonneg A
    linarith
  have hfin : ρ ^ 2 * G ≤ 2 / θ * A ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hθ]
    calc ρ ^ 2 * G * θ = T * G := by rw [hTdef]; ring
      _ ≤ 2 * A ^ 2 := hTG
  simpa only [compactBallConst] using hfin

/-- **Local interior gradient estimate for the heat equation on a relatively compact ball.**

Let `θ = compactBallTheta n H₁` and `a = q - θ ρ²`. If the times `[a, q]` are interior times of
the Ricci flow and of the solution `u` of the heat equation, the closed ball `B̄_{g_a}(p, ρ)` is
compact, and on it `|Rm| ≤ ρ⁻²`, `|∇Rm| ≤ H₁ ρ⁻³` and `|u| ≤ A` for all times in `[a, q]`, then
`ρ² |∇u|²(q, p) ≤ C(n, H₁) A²` with `C(n, H₁) = compactBallConst n H₁`. No time slice needs to be
complete. -/
theorem heat_gradNormSq_le_of_compactBall [NeZero (Module.finrank ℝ E)]
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn S)
    {q ρ H₁ : ℝ} (hρ : 0 < ρ) (hH₁ : 0 ≤ H₁)
    (hreg : Icc (q - compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2) q ⊆ D.regular) (p : M)
    (hball : IsCompact (riemannianClosedBallOf
      (S.base.metric (q - compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2)) p ρ))
    (hcurv : ∀ s ∈ Icc (q - compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2) q,
      ∀ y ∈ riemannianClosedBallOf
        (S.base.metric (q - compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2)) p ρ,
        curvDerivNorm 0 (S.base.metric s) y ≤ (ρ ^ 2)⁻¹)
    (hshi : ∀ s ∈ Icc (q - compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2) q,
      ∀ y ∈ riemannianClosedBallOf
        (S.base.metric (q - compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2)) p ρ,
        curvDerivNorm 1 (S.base.metric s) y ≤ H₁ / ρ ^ 3)
    {Du : RealTimeInterval} {u : ℝ → M → ℝ} (hu : IsHeatOn Du (flowG S) u)
    (hDu : Icc (q - compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2) q ⊆ Du.regular)
    {A : ℝ} (hA : 0 ≤ A)
    (huA : ∀ s ∈ Icc (q - compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2) q,
      ∀ y ∈ riemannianClosedBallOf
        (S.base.metric (q - compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2)) p ρ,
        |u s y| ≤ A) :
    ρ ^ 2 * gradNormSq (S.base.metric q) (u q) p ≤
      compactBallConst (Module.finrank ℝ E) H₁ * A ^ 2 := by
  set T := compactBallTheta (Module.finrank ℝ E) H₁ * ρ ^ 2 with hTdef
  set a := q - T with hadef
  have hmet (s : ℝ) : (S.timeShift a).base.metric s = S.base.metric (s + a) := rfl
  have hm0 : (S.timeShift a).base.metric 0 = S.base.metric a := by rw [hmet, zero_add]
  have hwin (s : ℝ) (hs : s ∈ Icc 0 T) : s + a ∈ Icc a q := by
    rw [hadef]; constructor <;> linarith [hs.1, hs.2]
  have hTa : T + a = q := by rw [hadef]; ring
  have h := heat_gradNormSq_le_of_initialBall (isSolutionOn_timeShift hS a) hρ hH₁
    (fun s hs => hreg (hwin s hs)) p (by rw [hm0]; exact hball)
    (fun s hs y hy => by rw [hmet]; exact hcurv _ (hwin s hs) y (by rw [hm0] at hy; exact hy))
    (fun s hs y hy => by rw [hmet]; exact hshi _ (hwin s hs) y (by rw [hm0] at hy; exact hy))
    (isHeatOn_timeShift hu a) (fun s hs => hDu (hwin s hs)) hA
    (fun s hs y hy => huA _ (hwin s hs) y (by rw [hm0] at hy; exact hy))
  rw [hmet, hTa] at h
  exact h

end RicciFlow.Geometry.HeatGradient
