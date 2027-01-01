/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1528ClaimWindowTransfer
import RicciFlow.Bamler.Structure.Thm1560RowApproximationProof
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.Basic

/-! # Theorem 15.28(c), the Claim: the transfer at one time-wise time, split along rows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of the Claim in Theorem 15.28(c),
l.5039–5078. The node is (C-tr-σ) `Thm1528ClaimTestTransferTimewiseStatement`
(`Thm1528ClaimWindowTransfer.lean`).

## Row-level interface

For a limit row `X` (translated so that the pole is at time `0`, metric `X.shiftMetric`,
kernel `X.shiftKernel`, a Ricci flow on `[X.shiftStart, 0]`):

* `X.rowDist s x x'` is the Riemannian distance `d_{g_s}(x, x')`;
* `X.rowKernelIntegral W s x t = ∫ W dν_{x,s;t}` (the conjugate heat kernel measure);
* `X.rowGradExcess t L W = ∫_M (|∇W|_{g_t} - L)₊ dg_t` (the row excess at level `L`);
* `X.slabPoint a` is the manifold point of a point `a` of the row slab pair;
* `IsThm1528RowPointsAt C σ y a`: row points `a k` with `𝔱(a k) = σ` eventually and `a k → y`
  within the correspondence (journal Definition 6.10, `LimitRowPointConverges`).

## Children (each a true source step)

* (iv-a) `Thm1528TimewiseRowPointsStatement` (l.5041–5042): at a time-wise time `σ`, row points
  `x'_k → y'`, `x''_k → y''` at time `σ` with `d^k_σ(x'_k, x''_k) → d_σ(y', y'')`.
* (iii-b) `Thm1528RowKernelBoundStatement` (l.5055–5058): a uniform bound `Λ` for the row
  heat kernels `K_k(x''', σ; ·, t)` for `x'''` in the `d^k_σ`-ball of radius
  `d^k_σ(x'_k, x''_k)` about `x'_k` (Bamler I Gaussian bound and the Nash entropy floor).
* (iii) `Thm1528RowGradientTransferStatement` (l.5052–5064): on one row, for smooth `W`,
  `∫ W dν_{x';t} - ∫ W dν_{x'';t} ≤ (L + Λ ∫ (|∇W| - L)₊ dg_t) d_{g_σ}(x', x'')`
  (`□|∇u*| ≤ 0` along a minimizing time-`σ` geodesic).
* (ii)+(iv-b) `Thm1528RowTransplantStatement` (l.5043–5051 and l.5065–5078): every
  `(L, ε)`-test function `w` has row transplants `W_k` (`w ∘ ψ_k⁻¹` on the chart image, `0`
  elsewhere), smooth, with row excess `≤ L ε + o(1)`, and with
  `∫ W_k dν^k_{a_k;t} → ∫ w dν_{y;t}` for **every** row point sequence `a_k → y` at a time-wise
  time. The transplant is chosen once for all point sequences (no second choice for `y''`).

## Glue (proved here)

`thm1528ClaimTestTransferTimewise_of_children`: take `D := max Λ 0`; for each `δ > 0`,
eventually `A'_k - A''_k ≤ (L + D (L ε + δ)) d_k` by (iii) and (ii), pass to the limit with
(iv-a), (iv-b), then `δ → 0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving DifferentialGeometry.PDE.RicciFlow
open MeasureTheory.ProbabilityMeasure ProbabilityTheory
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence RicciFlow.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Row-level interface -/

namespace LimitRow

variable {Y : ℝ}

/-- The manifold point of a point of the row slab pair. -/
def slabPoint [NeZero (Module.finrank ℝ E)] (X : LimitRow.{u} E Y)
    (a : X.slabPair.flow.SpaceTime) : X.M :=
  a.point.1

/-- The Riemannian distance `d_{g_s}` of the translated row at time `s`. -/
def rowDist (X : LimitRow.{u} E Y) (s : ℝ) (x x' : X.M) : ℝ :=
  (riemannianEDistOf (X.shiftMetric s) x x').toReal

/-- `∫ W dν_{x,s;t}` for the translated row. -/
def rowKernelIntegral (X : LimitRow.{u} E Y) (W : X.M → ℝ) (s : ℝ) (x : X.M) (t : ℝ) : ℝ :=
  ∫ z, W z ∂(conjugateKernelMeasure X.shiftMetric X.shiftKernel s x t)

/-- The row excess `∫_M (|∇W|_{g_t} - L)₊ dg_t` of the translated row at time `t`. -/
def rowGradExcess (X : LimitRow.{u} E Y) (t L : ℝ) (W : X.M → ℝ) : ℝ :=
  ∫ z, max 0 (√(gradNormSq (X.shiftMetric t) W z) - L)
    ∂(DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure 𝓘(ℝ, E) X.M
      (X.shiftMetric t))

theorem rowDist_nonneg (X : LimitRow.{u} E Y) (s : ℝ) (x x' : X.M) : 0 ≤ X.rowDist s x x' :=
  ENNReal.toReal_nonneg

theorem rowGradExcess_nonneg (X : LimitRow.{u} E Y) (t L : ℝ) (W : X.M → ℝ) :
    0 ≤ X.rowGradExcess t L W := by
  unfold rowGradExcess
  exact integral_nonneg fun _ => le_max_left _ _

end LimitRow

/-- Row points `a k` at time `σ` (eventually) converging to `y ∈ X_σ` within the correspondence
(journal Definition 6.10). -/
def IsThm1528RowPointsAt [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y}
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ)))
    (σ : R.times) (y : R.flow.Slice σ) (a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime) : Prop :=
  LimitRowPointConverges C (⟨σ, y⟩ : R.flow.SpaceTime) a ∧
    ∀ᶠ k in atTop, ((a k).time : ℝ) = σ

/-! ## The children -/

variable (E) in
/-- **Child (iv-a): row points at a time-wise time** (l.5041–5042; about 80–150 lines). At a
time `σ < 0` of time-wise convergence, for `y', y'' ∈ X_σ` there are row points `x'_k → y'`,
`x''_k → y''` at time `σ` with `d^k_σ(x'_k, x''_k) → d_σ(y', y'')`.
*Why true:* at a time-wise time the slices embed isometrically in a common metric space and
the conjugate heat flows of the rows converge in `W₁` there; the limit flow has full support,
so every `y` is a limit of embedded row points (weak convergence charges every neighbourhood of
`y`), these converge within the correspondence, and the embedded distances converge. -/
def Thm1528TimewiseRowPointsStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (σ : ℝ) (hσ : σ ∈ R.times), σ < 0 →
        ConvergesWithinOnCompacts (limitRowFamily Z φ R) C {σ} →
        ∀ (y' y'' : R.flow.Slice ⟨σ, hσ⟩),
          ∃ a' a'' : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime,
            IsThm1528RowPointsAt C ⟨σ, hσ⟩ y' a' ∧ IsThm1528RowPointsAt C ⟨σ, hσ⟩ y'' a'' ∧
            Tendsto (fun k => (Z (φ k)).rowDist σ ((Z (φ k)).slabPoint (a' k))
              ((Z (φ k)).slabPoint (a'' k))) atTop (𝓝 (dist y' y''))

variable (E) in
/-- **Child (iii-b): a uniform kernel bound near the row points** (l.5055–5058; about 120–200
lines). For row points `x'_k → y'`, `x''_k → y''` at time `σ` with converging distances and
`t < σ < 0`, there is `Λ` with `K_k(x''', σ; z, t) ≤ Λ` eventually, for all `z` and all
`x'''` with `d^k_σ(x'_k, x''') ≤ d^k_σ(x'_k, x''_k)`.
*Why true:* Bamler I, Theorem 7.1: `K(x''', σ; ·, t) ≤ C(n) (σ - t)^{-n/2} exp(-𝒩_{x''',σ}(σ-t))`
(scalar curvature `≥ -n / (2(s - start))` on the long slabs); the Nash entropy at `x'''` is
bounded below by that at `x'_k` minus `C d^k_σ(x'_k, x''') / √(σ - t)` (Bamler I, Corollary
5.11), and at `x'_k` by `-Y` and the `W₁`-distance to the pole kernel, which stays bounded since
`x'_k → y'`. The radius `d^k_σ(x'_k, x''_k)` is bounded since it converges. -/
def Thm1528RowKernelBoundStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (t : ℝ) (σ : R.times), t < σ → (σ : ℝ) < 0 →
        ∀ (y' y'' : R.flow.Slice σ) (a' a'' : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime),
          IsThm1528RowPointsAt C σ y' a' → IsThm1528RowPointsAt C σ y'' a'' →
          Tendsto (fun k => (Z (φ k)).rowDist σ ((Z (φ k)).slabPoint (a' k))
            ((Z (φ k)).slabPoint (a'' k))) atTop (𝓝 (dist y' y'')) →
          ∃ Λ : ℝ, ∀ᶠ k in atTop, ∀ x''' z : (Z (φ k)).M,
            (Z (φ k)).rowDist σ ((Z (φ k)).slabPoint (a' k)) x''' ≤
              (Z (φ k)).rowDist σ ((Z (φ k)).slabPoint (a' k)) ((Z (φ k)).slabPoint (a'' k)) →
            (Z (φ k)).shiftKernel x''' σ z t ≤ Λ

variable (E) in
/-- **Child (iii): the gradient transfer on one row** (l.5052–5064; about 150–250 lines). On a
translated limit row, for `shiftStart ≤ t < s ≤ 0`, a smooth `W`, `0 < L`, points `x', x''`
and a bound `Λ` for `K(x''', s; ·, t)` on the `d_{g_s}`-ball of radius `d_{g_s}(x', x'')` about
`x'`: `∫ W dν_{x',s;t} - ∫ W dν_{x'',s;t} ≤ (L + Λ ∫ (|∇W| - L)₊ dg_t) d_{g_s}(x', x'')`.
*Why true:* `u*(x) := ∫ W dν_{x,s;t}` solves the heat equation with `u*(·, t) = W`; under Ricci
flow `□|∇u*|² = -2|∇²u*|²`, so `|∇u*|` is a subsolution and
`|∇u*|(x''', s) ≤ ∫ |∇W| dν_{x''',s;t} ≤ L + ∫ (|∇W| - L)₊ K(x''', s; ·, t) dg_t ≤ L + Λ e`.
Integrate along a minimizing `g_s`-geodesic from `x'` to `x''` (compact connected `M`), whose
points `x'''` satisfy `d_{g_s}(x', x''') ≤ d_{g_s}(x', x'')`. -/
def Thm1528RowGradientTransferStatement : Prop :=
  ∀ (Y : ℝ) (X : LimitRow.{u} E Y) (t s : ℝ), X.shiftStart ≤ t → t < s → s ≤ 0 →
    ∀ (W : X.M → ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ W →
    ∀ (L Λ : ℝ), 0 < L → ∀ x' x'' : X.M,
      (∀ x''' z : X.M, X.rowDist s x' x''' ≤ X.rowDist s x' x'' → X.shiftKernel x''' s z t ≤ Λ) →
      X.rowKernelIntegral W s x' t - X.rowKernelIntegral W s x'' t ≤
        (L + Λ * X.rowGradExcess t L W) * X.rowDist s x' x''

variable (E) in
/-- **Child (ii)+(iv-b): the row transplant and its kernel integrals** (l.5043–5051,
l.5065–5078; about 200–300 lines). For an `(L, ε)`-test function `w` on `X_t`, `0 < L`, there
are row functions `W_k`, eventually smooth, with row excess `≤ L ε + δ` eventually for every
`δ > 0`, and with `∫ W_k dν^k_{a_k, σ; t} → ∫ w dν_{y;t}` for every time-wise `σ ∈ (t, 0)` and
every row point sequence `a_k → y ∈ X_σ` at time `σ`.
*Why true:* the convergence is smooth on `ℛ` (Bamler II, Theorem 9.31; `ℛ* = ℛ`): there are
time-preserving diffeomorphisms `ψ_k : U_k → V_k` onto open subsets of the rows, `U_k`
exhausting `ℛ`, with `ψ_k^* g_k → g` in `C^∞_loc`. For `k` large the support `Kc ⊆ ℛ_t` of `w`
lies in `U_k`; put `W_k := w ∘ ψ_k⁻¹` on `V_k ∩ M_k × {t}`, `0` elsewhere (smooth). Then
`∫ (|∇W_k| - L)₊ dg_{k,t} = ∫_{Kc} (|∇w|_{ψ_k^* g_k} - L)₊ dψ_k^* g_k → ∫ (|∇w| - L)₊ dg_t ≤ L ε`
(`|∇w| ≤ max L (G 1_E)`, `G |E| ≤ L ε`). For `a_k → y`, the row kernels
`K_k(a_k; ψ_k(·))` converge to `K(y; ·)` locally uniformly on `ℛ_t` (Theorem 9.31, kernel
form), so `∫ W_k dν^k_{a_k;t} = ∫_{Kc} w K_k(a_k; ψ_k(·)) dψ_k^* g_k → ∫_{ℛ_t} w K(y; ·) dg_t
= ∫ w dν_{y;t}` (`w = 0` off `ℛ_t`). -/
def Thm1528RowTransplantStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C →
      ∀ (hI : R.times.OrdConnected) (hIn : R.times.Nontrivial)
        (hc : ∀ ψ χ : R.flow.RegularChart, ψ.toRegularPartChart.Compatible χ.toRegularPartChart)
        (t : R.times), (t : ℝ) < 0 →
        ∀ (w : R.flow.Slice t → ℝ) (L ε : ℝ), 0 < L →
          IsThm1528TestFunction R hI hIn hc t w L ε →
          ∃ W : ∀ k, (Z (φ k)).M → ℝ,
            (∀ᶠ k in atTop, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (W k)) ∧
            (∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, (Z (φ k)).rowGradExcess t L (W k) ≤ L * ε + δ) ∧
            ∀ (σ : ℝ) (hσ : σ ∈ R.times) (htσ : t < (⟨σ, hσ⟩ : R.times)), σ < 0 →
              ConvergesWithinOnCompacts (limitRowFamily Z φ R) C {σ} →
              ∀ (y : R.flow.Slice ⟨σ, hσ⟩) (a : ∀ k, (Z (φ k)).slabPair.flow.SpaceTime),
                IsThm1528RowPointsAt C ⟨σ, hσ⟩ y a →
                Tendsto (fun k => (Z (φ k)).rowKernelIntegral (W k) σ ((Z (φ k)).slabPoint (a k))
                  t) atTop (𝓝 (∫ z, w z ∂(R.flow.kernel t ⟨σ, hσ⟩ htσ.le y)))

/-! ## The glue -/

/-- **(C-tr-σ) over its four row-level children.** -/
theorem thm1528ClaimTestTransferTimewise_of_children {n Δ : ℕ}
    (hpts : Thm1528TimewiseRowPointsStatement.{u} E)
    (hker : Thm1528RowKernelBoundStatement.{u} E)
    (hrow : Thm1528RowGradientTransferStatement.{u} E)
    (htr : Thm1528RowTransplantStatement.{u} E) :
    Thm1528ClaimTestTransferTimewiseStatement.{u} E n Δ := by
  intro _ _ _ _ _ Y Z hlim φ R C hZ hI hIn hc t ht σ hσ htσ hσ0 htw y' y''
  obtain ⟨a', a'', h', h'', hd⟩ := hpts Y Z hlim φ R C hZ σ hσ hσ0 htw y' y''
  obtain ⟨Λ, hΛ⟩ := hker Y Z hlim φ R C hZ t ⟨σ, hσ⟩ htσ hσ0 y' y'' a' a'' h' h'' hd
  refine ⟨max Λ 0, fun w L ε hL hw => ?_⟩
  obtain ⟨W, hsm, hexc, hint⟩ := htr Y Z hlim φ R C hZ hI hIn hc t ht w L ε hL hw
  have hI' := hint σ hσ htσ hσ0 htw y' a' h'
  have hI'' := hint σ hσ htσ hσ0 htw y'' a'' h''
  have htσ' : (t : ℝ) < σ := htσ
  have hstart : ∀ᶠ k in atTop, (Z (φ k)).shiftStart ≤ t :=
    ((LimitRow.shiftStart_tendsto_atBot Z hlim).comp hZ.1.tendsto_atTop).eventually_le_atBot _
  set D := max Λ 0
  have hD0 : 0 ≤ D := le_max_right _ _
  have hbound : ∀ δ : ℝ, 0 < δ →
      (∫ z, w z ∂(R.flow.kernel t ⟨σ, hσ⟩ htσ.le y')) -
          ∫ z, w z ∂(R.flow.kernel t ⟨σ, hσ⟩ htσ.le y'') ≤
        (L + D * (L * ε + δ)) * dist y' y'' := by
    intro δ hδ
    refine le_of_tendsto_of_tendsto (hI'.sub hI'') (hd.const_mul _) ?_
    filter_upwards [hsm, hexc δ hδ, hstart, hΛ] with k hk1 hk2 hk3 hk4
    have hrowk := hrow Y (Z (φ k)) t σ hk3 htσ' hσ0.le (W k) hk1 L D hL
      ((Z (φ k)).slabPoint (a' k)) ((Z (φ k)).slabPoint (a'' k))
      (fun x''' z hx => (hk4 x''' z hx).trans (le_max_left _ _))
    have hdk := (Z (φ k)).rowDist_nonneg σ ((Z (φ k)).slabPoint (a' k))
      ((Z (φ k)).slabPoint (a'' k))
    exact hrowk.trans
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hk2 hD0)) hdk)
  have hT : Tendsto (fun δ : ℝ => (L + D * (L * ε + δ)) * dist y' y'') (𝓝[>] 0)
      (𝓝 ((L + D * (L * ε + 0)) * dist y' y'')) :=
    ((((continuous_const.add (continuous_const.mul
      (continuous_const.add continuous_id))).mul continuous_const).tendsto 0).mono_left
      nhdsWithin_le_nhds)
  have hlimb := ge_of_tendsto hT (eventually_nhdsWithin_of_forall fun δ hδ => hbound δ hδ)
  refine hlimb.trans (le_of_eq ?_)
  ring

end RicciFlow.Bamler.Structure
