/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevForwardSlabFinalWindowProof

/-! # Child 4b of (3A) over two children: parabolic balls and Shi's estimate

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
line 7294; Shi, J. Differential Geom. 30 (1989); Chow–Lu–Ni, Theorem 14.16.

The frozen target is `WeakBckwdsDevFinalWindowShiStatement`
(`WeakBckwdsDevForwardSlabFinalWindowProof.lean`, Lane B). It is closed here over two
children:

* **Child 4b-P** `WeakBckwdsDevFinalWindowParabolicBallStatement` (geometry, posed in the
  context of 4b): uniform parabolic neighbourhoods with bounded curvature. There are
  `τ₁ ∈ (0, 1)`, `ρ > 0`, `K > 0` such that eventually, for `w ∈ closure V` and every base
  time `σ ∈ [Tᵢ - τ₁, Tᵢ]`, `|Rm| ≤ K` on the time-`σ` closed ball of radius `ρ` about
  `chart w`, at all times of `[Tᵢ - τ₁, Tᵢ]`.
* **Child 4b-S** `ClosedRowShiTimeLipschitzStatement` (analysis on one row, no limit): if a
  closed row is regular on `[T - τ, T]` and `|Rm| ≤ K` on all time-`σ` balls of radius `ρ`
  about `p`, `σ ∈ [T - τ, T]`, at all times of `[T - τ, T]`, then `s ↦ |Rm|(p, s)` is
  `L`-Lipschitz on `[T - τ/2, T]`, with `L` depending only on `dim`, `τ`, `ρ`, `K`.

`weakBckwdsDevFinalWindowShi_of_children` takes `τ₀ = τ₁ / 2` and `C = L`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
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
/-- **Child 4b-P: uniform parabolic neighbourhoods with bounded curvature** (Bamler III,
line 7294). In the context of child 4b, there are `τ₁ ∈ (0, 1)`, `ρ > 0` and `K > 0` such
that eventually, for every `w ∈ closure V`, every base time `σ ∈ [Tᵢ - τ₁, Tᵢ]` and every
point `q` with `d_{g(σ)}(chart w, q) ≤ ρ`, `|Rm|(q, s) ≤ K` for all `s ∈ [Tᵢ - τ₁, Tᵢ]`.

*Why true (route).* `closure V` is compact in the open sector; take an admissible `V'`
containing a `3δ`-neighbourhood of `closure V` (union of small balls about `closure V`,
preconnected since `closure V` is), with final-window bound `|Rm| ≤ C'` on
`[Tᵢ - τ', Tᵢ]` (the last binder). The past smallness over `V'` with `t₂ = -τ'/2` gives
`|Rm| ≤ 1` on `[tᵢ, Tᵢ - τ'/2]`, so `|Rm| ≤ K := max C' 1 + 1` on the chart image of
`closure V'` over `[tᵢ, Tᵢ]` and `|Ric| ≤ c(n) K` there. The pulled-back metrics converge at
the slice `tᵢ` (`metric_converges`), so eventually `chartᵢ^* g(tᵢ) ≥ ½ g_∞` near
`closure V'`, and a `g(tᵢ)`-curve from `chart w` leaving the chart image of `V'` has length
`≥ δ/2` (`chartBallCapture'`). Along `[tᵢ, Tᵢ]` (length `≤ 2`) the metrics on that image are
`e^{4c(n)K}`-equivalent, so every `g(σ)`-ball of radius `ρ = e^{-2c(n)K} δ / 4` about
`chart w` lies in the chart image of `V'`. Take `τ₁ = τ'`.

*Refute verdict.* Static flat rows: `|Rm| = 0`, any `K > 0`. Not vacuous: the balls are row
balls, not chart images, so the binder (bounds only on chart images) does not give it
directly; and the uniform radius needs the metric equivalence. `τ₁, ρ, K` come after `V`,
before `j`. -/
def WeakBckwdsDevFinalWindowParabolicBallStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, ∀ (R : ℝ) (x' : ∀ i, (X i).data.M),
  (∀ᶠ i in atTop, weakBckwdsDevDist (X i) (X i).time (X i).data.basepoint (x' i) ≤ R) →
  ∀ ξ : ℕ → ℕ, StrictMono ξ → ∀ (θ₀ : L.Link) (x₀ : L.Limit) (z : ℕ → L.Limit),
  x₀ ∈ L.sector θ₀ → Tendsto z atTop (𝓝 x₀) →
  (∀ᶠ j in atTop, z j ∈ L.domain (ξ j) ∧ L.chart (ξ j) (z j) = x' (L.subsequence (ξ j))) →
  (∀ η : ℝ, 0 < η → ∀ᶠ j in atTop,
    WeakBckwdsDevCurvSmall (X (L.subsequence (ξ j))) (x' (L.subsequence (ξ j))) η) →
  ∀ V : Set L.Limit, IsOpen V → IsPreconnected V → x₀ ∈ V → IsCompact (closure V) →
    closure V ⊆ L.sector θ₀ →
  (∀ V' : Set L.Limit, IsOpen V' → IsPreconnected V' → x₀ ∈ V' → IsCompact (closure V') →
    closure V' ⊆ L.sector θ₀ → ∀ t₂ : ℝ, t₂ ∈ Ioo (-1 : ℝ) 0 → ∀ η : ℝ, 0 < η →
    ∀ᶠ j in atTop, ∀ w ∈ closure V', w ∈ L.domain (ξ j) ∧
      ∀ s ∈ Icc (t (L.subsequence (ξ j))) ((X (L.subsequence (ξ j))).time + t₂),
        weakBckwdsDevRmNorm (X (L.subsequence (ξ j))) s (L.chart (ξ j) w) ≤ η) →
  (∀ V' : Set L.Limit, IsOpen V' → IsPreconnected V' → x₀ ∈ V' → IsCompact (closure V') →
    closure V' ⊆ L.sector θ₀ →
    ∃ τ₀ ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, ∀ᶠ j in atTop, ∀ w ∈ closure V',
      ∀ s ∈ Icc ((X (L.subsequence (ξ j))).time - τ₀) (X (L.subsequence (ξ j))).time,
        weakBckwdsDevRmNorm (X (L.subsequence (ξ j))) s (L.chart (ξ j) w) ≤ C) →
  ∃ τ₁ ∈ Ioo (0 : ℝ) 1, ∃ ρ : ℝ, 0 < ρ ∧ ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop, ∀ w ∈ closure V,
    ∀ σ ∈ Icc ((X (L.subsequence (ξ j))).time - τ₁) (X (L.subsequence (ξ j))).time,
    ∀ q : (X (L.subsequence (ξ j))).data.M,
      riemannianEDistOf ((X (L.subsequence (ξ j))).data.S.base.metric σ)
        (L.chart (ξ j) w) q ≤ ENNReal.ofReal ρ →
      ∀ s ∈ Icc ((X (L.subsequence (ξ j))).time - τ₁) (X (L.subsequence (ξ j))).time,
        weakBckwdsDevRmNorm (X (L.subsequence (ξ j))) s q ≤ K

variable (E) in
/-- **Child 4b-S: Shi's estimate gives a uniform time-Lipschitz bound on `|Rm|`** (Shi,
J. Differential Geom. 30 (1989); Chow–Lu–Ni, Theorem 14.16). For `τ, ρ, K > 0` there is
`L ≥ 0` such that for every closed row `X`, every `T` with `[T - τ, T]` regular and every
point `p`: if `|Rm| ≤ K` on every time-`σ` closed ball of radius `ρ` about `p`,
`σ ∈ [T - τ, T]`, at all times of `[T - τ, T]`, then
`|Rm|(p, s) ≤ |Rm|(p, s') + L |s - s'|` for `s, s' ∈ [T - τ/2, T]`.

*Why true (route).* The local interior Shi estimate (`localInteriorShi`) on the window
`[s - τ/2, s]` with the time-`(s - τ/2)` ball of radius `ρ` bounds `|∇²Rm|(p, s) ≤ A` with
`A = A(n, K, ρ, τ)`. The evolution `∂ₛ|Rm|² = 2⟨ΔRm, Rm⟩ + Rm * Rm * Rm` (the derivative
of `normSq0S` under `∂ₛg = -2 Ric` and the residual of `∂ₛRm - ΔRm`) gives
`|∂ₛ|Rm|²| ≤ c(n) (A + K) |Rm|`, so `|Rm| = √|Rm|²` is `c(n)(A + K)/2`-Lipschitz.

*Refute verdict.* Static flat rows: `|Rm| = 0`. The window `[T - τ/2, T]` stops at the
regular time `T`; the regular set is open, so `T` has a regular neighbourhood, which Shi's
estimate needs only on `[s - τ/2, s]`. The dimension enters only through `L`. -/
def ClosedRowShiTimeLipschitzStatement : Prop :=
  1 ≤ Module.finrank ℝ E →
  ∀ τ ρ K : ℝ, 0 < τ → 0 < ρ → 0 < K → ∃ L : ℝ, 0 ≤ L ∧
    ∀ (X : ClosedUnitRicciSource.{u} E) (T : ℝ), Icc (T - τ) T ⊆ X.domain.regular →
    ∀ p : X.data.M,
    (∀ σ ∈ Icc (T - τ) T, ∀ q : X.data.M,
      riemannianEDistOf (X.data.S.base.metric σ) p q ≤ ENNReal.ofReal ρ →
      ∀ s ∈ Icc (T - τ) T, weakBckwdsDevRmNorm X s q ≤ K) →
    ∀ s ∈ Icc (T - τ / 2) T, ∀ s' ∈ Icc (T - τ / 2) T,
      weakBckwdsDevRmNorm X s p ≤ weakBckwdsDevRmNorm X s' p + L * |s - s'|

/-! ## Child 4b over 4b-P and 4b-S -/

/-- **Child 4b (`WeakBckwdsDevFinalWindowShiStatement`) over children 4b-P and 4b-S.**
With `τ₁, ρ, K` from 4b-P and `L` from 4b-S, take `τ₀ = τ₁ / 2` and `C = L`; the rows are
regular on `[Tᵢ - τ₁, Tᵢ]` once `Dᵢ ≥ 1`. -/
theorem weakBckwdsDevFinalWindowShi_of_children
    (hP : WeakBckwdsDevFinalWindowParabolicBallStatement.{u} E)
    (hS : ClosedRowShiTimeLipschitzStatement.{u} E) :
    WeakBckwdsDevFinalWindowShiStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ h t ht L R x' hdist ξ hξ θ₀ x₀ z hsec hz hch hcurv
    V hVo hVc hx₀ hcl hsub hpast hfin
  obtain ⟨τ₁, hτ₁, ρ, hρ, K, hK, hball⟩ := hP n hdim h2n Y X D ε y U ψ h t ht L R x' hdist
    ξ hξ θ₀ x₀ z hsec hz hch hcurv V hVo hVc hx₀ hcl hsub hpast hfin
  obtain ⟨Lc, hLc, hlip⟩ := hS (by omega) τ₁ ρ K hτ₁.1 hρ hK
  have hDt : Tendsto (fun j => D (L.subsequence (ξ j))) atTop atTop :=
    h.window_tendsto.comp (L.strictMono.comp hξ).tendsto_atTop
  refine ⟨τ₁ / 2, ⟨by linarith [hτ₁.1], by linarith [hτ₁.2]⟩, Lc, hLc, ?_⟩
  filter_upwards [hball, hDt.eventually_ge_atTop 1] with j hj hDj w hw s hs s' hs'
  have hreg : Icc ((X (L.subsequence (ξ j))).time - τ₁) (X (L.subsequence (ξ j))).time ⊆
      (X (L.subsequence (ξ j))).domain.regular := by
    refine (Icc_subset_Icc ?_ le_rfl).trans (h.regular (L.subsequence (ξ j)))
    linarith [h.kernel_start (L.subsequence (ξ j)), hτ₁.2]
  exact hlip (X (L.subsequence (ξ j))) _ hreg (L.chart (ξ j) w) (hj w hw) s hs s' hs'

end RicciFlow.Bamler.Structure
