/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFlatComponentChildren
import RicciFlow.Geometry.Curvature.Bounds.RicciNorm

/-! # Children of child 7b, the product and the complete flat component

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7131
and lines 7140–7144. Units and pointing as in `CentredLimitFlatComponentChildren.lean`
(shifted time `σ` is paper time divided by two).

The frozen `CentredLimitFlatProductComponentStatement` (child 7b) is closed by
`centredLimitFlatProductComponent_of_children` over three named children:

* `CentredLimitFlatTranslationChartStatement` (lines 7131, 7140–7144, open): a dimension-`4`
  regular chart over `(-3/4, -1/2)` through the worldline point `c₀(q₀, -5/8)`, with the
  product coordinates `ȳ : c₁ → ℝ²` and the `ℝ²`-translations `Φ` of the splitting
  `ℛ_{(-∞,-1/2)} ≅ ℛ' × ℝ²`, and the fiber `{ȳ = 0}` complete at the slice `-5/8`;
* `RegularChartRicciFlatConstantStatement` (line 7143, `Rm ≡ 0 ⇒ ∂_t g = 0`): proved here,
  `regularChartRicciFlatConstant`;
* `RegularChartTranslationCompleteStatement` (line 7143, complete fiber `× ℝ²` is complete):
  proved here, `regularChartTranslationComplete`.

`centredLimitFlatProductComponent_of_children_closed` takes only the first child.

The flatness binder of 7b is used only at slices in `(-3/4, -1/2)`, all `< -1/2`. No future-side
flatness is used. No child takes `CentredPastRadiusFloorStatement`,
`CentredPastWindowCurvatureBoundStatement`, `CentredPastEnlarged*`,
`CentredPastCurvatureDecayStatement`, a radius floor, a Nash transfer, `ℛ = ℛ*`, `Unif`, or an
all-`φ`/all-`Δ` hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child 7b-1: the translation chart** (Bamler III line 7131 and lines 7140–7144). With all
binders of child 7b, there are a regular chart `c₁` of dimension `4` over `(-3/4, -1/2)` whose
slice `-5/8` contains the worldline point `c₀(q₀, -5/8)`, a map `ȳ : c₁ → ℝ²` and a continuous
map `Φ : c₁ × ℝ² → c₁` such that, for the metric `g = g'_{-5/8}`: `Φ(·, -ȳ)` moves every point
into the fiber `{ȳ = 0}` and `Φ(·, ȳ)` moves it back; `Φ(x, v)` is at distance `≤ |v|` from
`x`; `ȳ` is `1`-Lipschitz; and the fiber `{ȳ = 0}` meets every closed ball in a compact set.

*Why true (route).* `Thm_limit_from_strong_splitting` and Prop 16.1 (the binder
`EpsRegCodimTwoDomainStatement E`) give `ℛ_{(-∞,-1/2)} ≅ ℛ' × ℝ²`, with `y∞` the projection
(line 7131; `y∞` is identified with 7a's chart coordinates by the tie). The flow-out of `Σ⁰∞`
is `ℛ'⁰_t × {0}`, `ℛ'⁰` a component of `ℛ'_{(-3/4,-1/2)}`. The flatness binder gives
`∂_t g = 0` there, so `ℛ'⁰_t` is isometric to `Σ⁰∞`, complete by 7a, and survival (7a) puts it
over all of `(-3/4, -1/2)` (lines 7143–7144). Take `c₁` the chart of the component
`ℛ'⁰ × ℝ²` through the worldline of `x∞` (it contains `c₀(q₀, -5/8)` because `x∞` survives on
`(-3/4, -1/4)` inside `c₀`), `ȳ` the `ℝ²`-coordinate and `Φ` the translations of the
`ℝ²`-factor. Then `ȳ(Φ(x, -ȳ x)) = 0`, `Φ(Φ(x, -ȳ x), ȳ x) = x`, `d(x, Φ(x, v)) = |v|`,
`ȳ` is `1`-Lipschitz (projection of a Riemannian product), and `{ȳ = 0} = ℛ'⁰_{-5/8} × {0}` is
complete, so its intersection with a closed ball is closed and bounded in a complete surface,
hence compact (Hopf–Rinow). Size: beyond 400. Next split, at the same binders: (α) the
translations: Prop 16.1 with `Thm_limit_from_strong_splitting` and `Lem_conv_P_star` give `y∞` on
all of `ℛ_{(-∞,-1/2)}` with complete parallel gradient flows (line 7131); (β) the flow-out
chart: realize the component through the worldline as a regular chart over `(-3/4, -1/2)` and
transport 7a's fiber completeness by the isometric time flow (lines 7140–7144). (β) needs the
smooth structure on slices of `ℛ` named as missing in `ChartRealization.lean`
(`UnscathedChartRealizationK`).

*Refute verdict (adversarial, by hand).* Not vacuous: for flat `ℝ⁴` rows with `y` linear the
limit is the static `ℝ⁴`, `c₁ = ℝ⁴ × (-3/4, -1/2)`, `ȳ` the last two coordinates and `Φ` their
translations. The conclusion concerns only chart data at the slice `-5/8 ∈ (-3/4, -1/2)` and
the chart interval, so no slice `≥ -1/2` and no future-side flatness is read. Fiber
compactness is asked about every centre: for the component chart this is completeness of the
whole of `ℛ'⁰_{-5/8}`, which the paper gives; a chart with extra components would not
satisfy it, and none is claimed. Quantifier order: `c₁`, `ȳ`, `Φ` depend on the limit and on
7a's data, not on `i`. Every binder of 7b is kept, so this child is no stronger than the
paper's argument for 7b. -/
def CentredLimitFlatTranslationChartStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], EpsRegCodimTwoDomainStatement.{u} E →
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    (∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 → c.dim = 4 →
      ∀ q, metricRm04At (c.metric s) q = 0) →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = 4 → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ (c : R.flow.RegularChart) (q : c.Carrier)
      (hq : (-1 / 2 : ℝ) ∈ c.times) (yinf : Fin 2 → c.Carrier → ℝ),
      c.dim = 4 → (-1 / 2 : ℝ) ∈ interior c.times →
      c.toSpaceTime (q, ⟨-1 / 2, hq⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
      (∀ a, ContMDiff (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (yinf a)) →
      (∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)))],
        (∀ a b q', (c.metric (-1 / 2)).inner q' (gradientFun (c.metric (-1 / 2)) (yinf a) q')
          (gradientFun (c.metric (-1 / 2)) (yinf b) q') = if a = b then 1 else 0) ∧
        ∀ a q', hessTensorAt (c.metric (-1 / 2)) (yinf a) q' = 0) →
      (∀ a, yinf a q = 0) →
      (∀ (q' : c.Carrier) (xs : ∀ n, (X (φ (κ (κ' n)))).data.M),
        CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2) xs
          (c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
        ∀ a, Tendsto (fun n => centredSplitCoord (B (φ (κ (κ' n)))) (y (φ (κ (κ' n))))
          (z (φ (κ (κ' n)))).time (p (φ (κ (κ' n)))) a (xs n)) atTop (𝓝 (yinf a q'))) →
      (∀ r : ℝ, IsCompact ({q' | ∀ a, yinf a q' = 0} ∩
        closure (riemannianBallOf (c.metric (-1 / 2)) q r))) →
      (∀ q' : c.Carrier, (∀ a, yinf a q' = 0) → ∀ t ∈ Ioo (-3 / 4 : ℝ) (-1 / 4),
        ∃ (c' : R.flow.RegularChart) (q'' : c'.Carrier) (h₁ : (-1 / 2 : ℝ) ∈ c'.times),
          t ∈ c'.times ∧ uIcc t (-1 / 2) ⊆ c'.times ∧
          c'.toSpaceTime (q'', ⟨-1 / 2, h₁⟩) = c.toSpaceTime (q', ⟨-1 / 2, hq⟩)) →
    ∃ (c₁ : R.flow.RegularChart) (q₁ : c₁.Carrier) (hq₁ : (-5 / 8 : ℝ) ∈ c₁.times)
      (hq' : (-5 / 8 : ℝ) ∈ c₀.times) (yb : c₁.Carrier → EuclideanSpace ℝ (Fin 2))
      (Φ : c₁.Carrier × EuclideanSpace ℝ (Fin 2) → c₁.Carrier),
      c₁.dim = 4 ∧ Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ c₁.times ∧
      c₁.toSpaceTime (q₁, ⟨-5 / 8, hq₁⟩) = c₀.toSpaceTime (q₀, ⟨-5 / 8, hq'⟩) ∧
      Continuous Φ ∧ (∀ x, yb (Φ (x, -yb x)) = 0) ∧ (∀ x, Φ (Φ (x, -yb x), yb x) = x) ∧
      (∀ x v, riemannianEDistOf (c₁.metric (-5 / 8)) x (Φ (x, v)) ≤ ENNReal.ofReal ‖v‖) ∧
      (∀ x x', edist (yb x) (yb x') ≤ riemannianEDistOf (c₁.metric (-5 / 8)) x x') ∧
      ∀ (q' : c₁.Carrier) (r : ℝ), IsCompact ({x | yb x = 0} ∩
        closure (riemannianBallOf (c₁.metric (-5 / 8)) q' r))

/-- **Child 7b-2: a Riemann-flat chart flow is constant** (Bamler III line 7143,
`Rm ≡ 0 ⇒ ∂_t g = -2 Ric = 0`). For a regular chart of any metric flow, if `Rm = 0` on every
slice of an open interval `(a, b)` of chart times, the chart metric is the same at all times of
`(a, b)`.

*Why true (route).* `|Ric(v, v)| ≤ (n - 1) |Rm| |v|²`
(`abs_ricciTensor_le_pred_mul_rmNorm`) gives `Ric(v, v) = 0`, and polarization
(`ricciTensor_add_self`) gives `Ric = 0`. The times of `(a, b)` are interior chart times, so
`∂_t g = -2 Ric = 0` with two-sided derivatives (`IsRicciFlowOn.hasDerivAt`), and a function
with zero derivative on an open interval is constant. Size: ~40. Proved below.

*Refute verdict.* Pointwise and generic; the open interval avoids one-sided derivatives at the
ends. Not vacuous (static flat charts). -/
def RegularChartRicciFlatConstantStatement : Prop :=
  ∀ {I : Set ℝ} {F : MetricFlow.{u} I} (c : F.RegularChart) (a b : ℝ), Ioo a b ⊆ c.times →
    (∀ s ∈ Ioo a b, ∀ q, metricRm04At (c.metric s) q = 0) →
    ∀ s ∈ Ioo a b, ∀ s' ∈ Ioo a b, c.metric s = c.metric s'

/-- **Child 7b-3: complete fiber times complete translations is complete** (Bamler III line
7143: `ℛ'⁰_t × ℝ²` is complete). For a regular chart `c`, a time `s`, `ȳ : c → ℝ²` and a
continuous `Φ : c × ℝ² → c` with the properties of child 7b-1 for the metric `g'_s`, every
closed `g'_s`-ball has compact closure.

*Why true (route).* For `x ∈ B(q, r)`: `|ȳ x| < |ȳ q| + r =: ρ` (Lipschitz), and
`x' = Φ(x, -ȳ x)` lies in `{ȳ = 0} ∩ B(q, r + ρ)` (triangle inequality), a set with compact
closure-intersection `K`. Since `x = Φ(x', ȳ x)`, the ball lies in `Φ(K × B̄(0, ρ))`, compact and
closed, which contains the closure. Size: ~50. Proved below.

*Refute verdict.* Purely metric-topological; no connectedness is needed because the fiber
hypothesis is about every centre. Not vacuous (`ℝ⁴ = ℝ² × ℝ²`). -/
def RegularChartTranslationCompleteStatement : Prop :=
  ∀ {I : Set ℝ} {F : MetricFlow.{u} I} (c : F.RegularChart) (s : ℝ)
    (yb : c.Carrier → EuclideanSpace ℝ (Fin 2))
    (Φ : c.Carrier × EuclideanSpace ℝ (Fin 2) → c.Carrier),
    Continuous Φ → (∀ x, yb (Φ (x, -yb x)) = 0) → (∀ x, Φ (Φ (x, -yb x), yb x) = x) →
    (∀ x v, riemannianEDistOf (c.metric s) x (Φ (x, v)) ≤ ENNReal.ofReal ‖v‖) →
    (∀ x x', edist (yb x) (yb x') ≤ riemannianEDistOf (c.metric s) x x') →
    (∀ (q' : c.Carrier) (r : ℝ), IsCompact ({x | yb x = 0} ∩
      closure (riemannianBallOf (c.metric s) q' r))) →
    ∀ (q' : c.Carrier) (r : ℝ), IsCompact (closure (riemannianBallOf (c.metric s) q' r))

/-! ## The two generic leaves -/

section Leaves

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]

/-- A Ricci flow which is Riemann-flat on the slices of an open interval of times is constant
on that interval. -/
theorem metric_eq_of_isRicciFlowOn_rm04_eq_zero {g : ℝ → SmoothRiemannianMetric (𝓡 n) M}
    {J : Set ℝ} (hg : RicciFlow.Geometry.IsRicciFlowOn g J) {a b : ℝ} (hab : Ioo a b ⊆ J)
    (hRm : ∀ s ∈ Ioo a b, ∀ x, metricRm04At (g s) x = 0) {s s' : ℝ} (hs : s ∈ Ioo a b)
    (hs' : s' ∈ Ioo a b) : g s = g s' := by
  have hric : ∀ t ∈ Ioo a b, ∀ (x : M) (v w : TangentSpace (𝓡 n) x),
      ricciTensor (g t) x v w = 0 := by
    intro t ht x v w
    have hsq : ∀ u : TangentSpace (𝓡 n) x, ricciTensor (g t) x u u = 0 := by
      intro u
      have hb := RicciFlow.Geometry.Curvature.abs_ricciTensor_le_pred_mul_rmNorm (g t) x u
      rw [hRm t ht x, (normSq0S_eq_zero_iff (g t) x 4 0).2 rfl, Real.sqrt_zero, mul_zero,
        zero_mul] at hb
      exact abs_nonpos_iff.1 hb
    have hpol := ricciTensor_add_self (g t) x v w
    rw [hsq, hsq, hsq] at hpol
    linarith
  refine SmoothRiemannianMetric.ext_inner fun x v w => ?_
  have hd : ∀ t ∈ Ioo a b, HasDerivAt (fun r => (g r).inner x v w) 0 t := by
    intro t ht
    have hi : t ∈ interior J := interior_mono hab (by rwa [interior_Ioo])
    have hD := hg.hasDerivAt hi x v w
    rwa [hric t ht x v w, mul_zero] at hD
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) hs hs'

/-- Translations of a complete fiber by `ℝ²` give compact closed balls. -/
theorem isCompact_closure_ball_of_translations (g : SmoothRiemannianMetric (𝓡 n) M)
    (yb : M → EuclideanSpace ℝ (Fin 2)) (Φ : M × EuclideanSpace ℝ (Fin 2) → M)
    (hΦ : Continuous Φ) (h0 : ∀ x, yb (Φ (x, -yb x)) = 0)
    (hback : ∀ x, Φ (Φ (x, -yb x), yb x) = x)
    (hmove : ∀ x v, riemannianEDistOf g x (Φ (x, v)) ≤ ENNReal.ofReal ‖v‖)
    (hlip : ∀ x x', edist (yb x) (yb x') ≤ riemannianEDistOf g x x')
    (hfib : ∀ (q' : M) (r : ℝ), IsCompact ({x | yb x = 0} ∩
      closure (riemannianBallOf g q' r)))
    (q : M) (r : ℝ) : IsCompact (closure (riemannianBallOf g q r)) := by
  set ρ : ℝ := ‖yb q‖ + max r 0 with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hK := hfib q (max r 0 + ρ)
  have hS : IsCompact (Φ '' (({x | yb x = 0} ∩
      closure (riemannianBallOf g q (max r 0 + ρ))) ×ˢ Metric.closedBall 0 ρ)) :=
    (hK.prod (isCompact_closedBall _ _)).image hΦ
  refine hS.of_isClosed_subset isClosed_closure (closure_minimal ?_ hS.isClosed)
  intro x hx
  have hx' : riemannianEDistOf g q x < ENNReal.ofReal r := hx
  have hr : 0 < r := by
    by_contra hr
    rw [ENNReal.ofReal_of_nonpos (not_lt.1 hr)] at hx'
    simp at hx'
  have hmax : max r 0 = r := max_eq_left hr.le
  have hdy : dist (yb x) (yb q) < r :=
    edist_lt_ofReal.1 ((hlip x q).trans_lt (by rwa [riemannianEDistOf_comm]))
  have hyx : ‖yb x‖ < ρ := by
    have := norm_sub_norm_le (yb x) (yb q)
    rw [dist_eq_norm] at hdy
    rw [hρ, hmax]
    linarith
  have hm := hmove x (-yb x)
  rw [norm_neg] at hm
  refine ⟨(Φ (x, -yb x), yb x), ⟨⟨h0 x, subset_closure ?_⟩, ?_⟩, hback x⟩
  · change riemannianEDistOf g q (Φ (x, -yb x)) < ENNReal.ofReal (max r 0 + ρ)
    calc riemannianEDistOf g q (Φ (x, -yb x))
        ≤ riemannianEDistOf g q x + riemannianEDistOf g x (Φ (x, -yb x)) :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal r + ENNReal.ofReal ρ :=
          ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm) hx'
            (hm.trans (ENNReal.ofReal_le_ofReal hyx.le))
      _ = ENNReal.ofReal (max r 0 + ρ) := by rw [hmax, ENNReal.ofReal_add hr.le hρ0]
  · simpa [Metric.mem_closedBall, dist_zero_right] using hyx.le

end Leaves

/-- **Child 7b-2, proved.** -/
theorem regularChartRicciFlatConstant : RegularChartRicciFlatConstantStatement.{u} :=
  fun c _ _ hab hRm _ hs _ hs' =>
    metric_eq_of_isRicciFlowOn_rm04_eq_zero c.isRicciFlowOn hab hRm hs hs'

/-- **Child 7b-3, proved.** -/
theorem regularChartTranslationComplete : RegularChartTranslationCompleteStatement.{u} :=
  fun c s yb Φ hΦ h0 hback hmove hlip hfib =>
    isCompact_closure_ball_of_translations (c.metric s) yb Φ hΦ h0 hback hmove hlip hfib

/-! ## The assembly -/

/-- **`CentredLimitFlatProductComponentStatement` (child 7b) over its children.** Child 7b-1's
data are obtained once. The flatness binder at the slices of `(-3/4, -1/2)` (all `< -1/2`) and
child 7b-2 make the chart metric constant there. Child 7b-3 makes the slice `-5/8` complete,
and constancy moves completeness to every slice of `(-3/4, -1/2)`. -/
theorem centredLimitFlatProductComponent_of_children
    (hchart : CentredLimitFlatTranslationChartStatement.{u} E)
    (hconst : RegularChartRicciFlatConstantStatement.{u})
    (hcpl : RegularChartTranslationCompleteStatement.{u}) :
    CentredLimitFlatProductComponentStatement.{u} E := by
  intro _ hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv
  obtain ⟨c₁, q₁, hq₁, hq', yb, Φ, hd, hti, hpt, hΦ, h0, hback, hmove, hlip, hyfib⟩ :=
    hchart hP161 hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim hRm κ hκ c₀ q₀ hq₀ hc₀d
      hc₀t hconv κ' hκ' c q hq yinf hcd hint hx hsm hid hzero htie hfib hsurv
  have hc : ∀ s ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), ∀ s' ∈ Ioo (-3 / 4 : ℝ) (-1 / 2),
      c₁.metric s = c₁.metric s' :=
    hconst c₁ _ _ hti fun s hs q' => hRm c₁ s (hti hs) hs.2 hd q'
  refine ⟨c₁, q₁, hq₁, hq', hd, hti, hc, fun s hs q' r => ?_, hpt⟩
  have hm : (-5 / 8 : ℝ) ∈ Ioo (-3 / 4 : ℝ) (-1 / 2) := ⟨by norm_num, by norm_num⟩
  rw [hc s hs _ hm]
  exact hcpl c₁ _ yb Φ hΦ h0 hback hmove hlip hyfib q' r

/-- **Child 7b over child 7b-1 alone**, the two generic leaves discharged. -/
theorem centredLimitFlatProductComponent_of_children_closed
    (hchart : CentredLimitFlatTranslationChartStatement.{u} E) :
    CentredLimitFlatProductComponentStatement.{u} E :=
  centredLimitFlatProductComponent_of_children hchart regularChartRicciFlatConstant
    regularChartTranslationComplete

end RicciFlow.Bamler.Structure
