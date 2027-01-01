/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabChartSplitReadBoundLeaves

/-! # (pt-mv) and (gr-∇) of (Q2a-bd): generic local parabolic estimates and limit-row reductions

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: proof of `Lem_weak_bckwds_pseudo`,
l.7186–7199. Bamler II Theorem 9.31 (`Thm_smooth_convergence`, (a)).

J699 left two leaves of (Q2a-bd): (pt-mv) `WeakBckwdsDevSlabStarSplitMeanValueStatement` and
(gr-∇) `WeakBckwdsDevSlabChartSplitReadFderivBoundStatement`. This file splits each into
**generic** estimates on one row (a closed Ricci flow, no limit, no maps) and **limit-row**
inputs (uniform geometry around the image points of the glued maps), and proves both
reductions.

* (pt-mv) ⇐ (MV-gen) + (MV-cyl):
  - (MV-gen) `HeatKernelLocalMeanValueStatement` (generic): the parabolic mean value inequality
    for the subsolution `u²` of a heat solution `u` on a cylinder
    `[t₀ - 4r², t₀] × B_{g(t₀-4r²)}(x₀, 2r)` with `|Rm| ≤ r⁻²`, volume ratio `≥ V` and conjugate
    kernel floor `≥ c₀` (`HeatKernelMeanValueCylinder`): a uniform `L²(ν_s)` bound `A` gives
    `u(x₀, t₀)² ≤ C(n) A / (c₀ V rⁿ)`.
  - (MV-cyl) `WeakBckwdsDevSlabStarMeanValueCylinderStatement` (limit-row): around `Φₖ(p)`,
    `p ∈ ℛ*`, `t(p) ∈ [-131, -1]`, eventually such a cylinder exists with uniform `r, V, c₀`
    and `4r² ≤ 1`.
  - Glue `weakBckwdsDevSlabStarSplitMeanValue_of_children` (PROVED).
* (gr-∇) ⇐ (GR-gen) + (GR-ball) + (GR-metric) + (GR-chain):
  - (GR-gen) `HeatLocalGradientStatement` (generic): the interior gradient estimate
    `ρ² |∇u|²(z, t₀) ≤ C(n) A²` on a backward ball with `|Rm| ≤ ρ⁻²`, `|∇Rm| ≤ ρ⁻³`, `|u| ≤ A`
    (`HeatGradientBall`). Route: `heat_gradNormSq_le_of_compactBall` with `H₁ = 1`
    (`compactBallTheta n 1 ≤ 1`; closed balls are compact on a closed manifold).
  - (GR-chain) `ChartGradientChainBoundStatement` (generic): `‖d(f ∘ F)(v)‖ ≤ Λ |∇f|_g(F v)`
    when `|dF(v) w|_g ≤ Λ ‖w‖` (chain rule and Cauchy–Schwarz for `g`).
  - (GR-ball) `WeakBckwdsDevSlabChartGradientBallStatement` (limit-row): on every closed
    coordinate ball in the chart target, eventually uniform gradient balls around the images.
  - (GR-metric) `WeakBckwdsDevSlabChartPullbackBoundStatement` (limit-row): on every such
    coordinate ball, the pulled-back row metrics are eventually bounded by `Λ²`.
  - Glue `weakBckwdsDevSlabChartSplitReadFderivBound_of_children` (PROVED).
* `weakBckwdsDevSlabChartSplitReadBound_of_parabolic_leaves`: (Q2a-bd) over the six leaves.

Guard: no `hstar`, `NashRowOriginalRadius*`, `hessTensorAt`, (g) statement, SC, SC-a, FX, WC1,
WC2, PW-*, K′, D, D-K, K1, K1-a, `LemWeakBckwdsPseudo` or `CurvBall` lemma, the Box 2.16 bridge
transport module, hDevWA, spine box, `d_s|ℛ = d_g`, single-circle link or time-shift invariance
is used.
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
open TopologicalSpace (Opens)
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## (pt-mv): the generic mean value inequality and the limit-row cylinders -/

/-- **A mean value cylinder of a row** around `(x₀, t₀)` at scale `r`, with reference metric
`q = g(t₀ - 4r²)`: `|Rm| ≤ r⁻²` on `B̄_q(x₀, 4r) × [t₀ - 4r², t₀]`, `|B_q(x₀, r)| ≥ V rⁿ`, and
the conjugate kernel based at the row's `(time, basepoint)` is at least `c₀` on
`B_q(x₀, 2r) × [t₀ - 4r², t₀]`. -/
def HeatKernelMeanValueCylinder (X : ClosedUnitRicciSource.{u} E) (x₀ : X.data.M)
    (t₀ r V c₀ : ℝ) : Prop :=
  0 < r ∧ 0 < V ∧ 0 < c₀ ∧
  (∀ s ∈ Icc (t₀ - 4 * r ^ 2) t₀,
    ∀ z ∈ riemannianClosedBallOf (X.data.S.base.metric (t₀ - 4 * r ^ 2)) x₀ (4 * r),
      curvDerivNorm 0 (X.data.S.base.metric s) z ≤ (r ^ 2)⁻¹) ∧
  V * r ^ Module.finrank ℝ E ≤
    (riemannianVolumeMeasure 𝓘(ℝ, E) X.data.M (X.data.S.base.metric (t₀ - 4 * r ^ 2))).real
      (riemannianBallOf (X.data.S.base.metric (t₀ - 4 * r ^ 2)) x₀ r) ∧
  ∀ s ∈ Icc (t₀ - 4 * r ^ 2) t₀,
    ∀ z ∈ riemannianBallOf (X.data.S.base.metric (t₀ - 4 * r ^ 2)) x₀ (2 * r),
      c₀ ≤ X.kernel X.data.basepoint X.time z s

variable (E) in
/-- **(MV-gen) The local mean value inequality for a heat solution against the conjugate
kernel** (generic: one closed Ricci flow, no limit). There is `C = C(n)` such that for every row
`X`, every heat solution `u` on `[t₀ - 4r², t₀] ⊆ [kernelStart, time)` (regular times) and every
mean value cylinder `HeatKernelMeanValueCylinder X x₀ t₀ r V c₀`, in dimension `n ≥ 2` (the
range of the library's Sobolev inequality; the consumers have `2 ≤ n`), the bound
`∫ u(s)² dν_s ≤ A` for `s ∈ [t₀ - 4r², t₀]` gives `u(x₀, t₀)² ≤ C A / (c₀ V rⁿ)`.

*Why true.* `u²` is a subsolution: `∂_t u² - Δ u² = -2 |∇u|² ≤ 0`. Apply
`RicciFlow.Analysis.Parabolic.CompactBall.geometric_local_mean_value` with `q = g(t₀ - 4r²)`,
`b = t₀`, `H₀ = r²`, `Q = 0`: `B̄_q(x₀, 4r)` is compact (closed manifold); `Ric_q ≥ -(n-1) r⁻²`,
`|½ tr ∂_t g| = |R| ≤ n² r⁻²` and the comparison `Λ = e^{8n²}` between `g(t)` and `q` follow from
`|Rm| ≤ r⁻²` over time `4r²`. This gives
`u(x₀, t₀)² ≤ C(n) / (r² |B_q(x₀, r)|) ∫∫_{B_q(x₀, 2r)} u² dg_s ds`. On `B_q(x₀, 2r)` the density
of `ν_s = K dg_s` (`conjugateKernelMeasure_of_lt`, `s < time`) is `≥ c₀`, so the inner integral is
`≤ c₀⁻¹ ∫ u(s)² dν_s ≤ c₀⁻¹ A` (`u(s)` is continuous on the closed manifold and `ν_s` is a
probability measure, `IsEvolvingHeatKernel.isProbabilityMeasure_conjugate`). With
`|B_q(x₀, r)| ≥ V rⁿ` and the time length `4r²`: `u² ≤ 4 C(n) A / (c₀ V rⁿ)`. Size: 120–180. -/
def HeatKernelLocalMeanValueStatement : Prop :=
  2 ≤ Module.finrank ℝ E → ∃ C : ℝ, ∀ (X : ClosedUnitRicciSource.{u} E)
    (u : ℝ → X.data.M → ℝ) (x₀ : X.data.M) (t₀ r V c₀ A : ℝ),
    X.kernelStart ≤ t₀ - 4 * r ^ 2 → t₀ < X.time →
    Icc (t₀ - 4 * r ^ 2) t₀ ⊆ X.domain.regular →
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Icc (t₀ - 4 * r ^ 2) t₀ ×ˢ univ) →
    (∀ s ∈ Icc (t₀ - 4 * r ^ 2) t₀, ∀ x,
      HasDerivWithinAt (fun s => u s x) (sliceLaplacian X.data.S.base.metric s (u s) x)
        (Icc (t₀ - 4 * r ^ 2) t₀) s) →
    HeatKernelMeanValueCylinder X x₀ t₀ r V c₀ →
    (∀ s ∈ Icc (t₀ - 4 * r ^ 2) t₀,
      ∫ z, u s z ^ 2 ∂conjugateKernelMeasure X.data.S.base.metric X.kernel X.time
        X.data.basepoint s ≤ A) →
    u t₀ x₀ ^ 2 ≤ C * A / (c₀ * V * r ^ Module.finrank ℝ E)

variable (E) in
/-- **(MV-cyl) Uniform mean value cylinders around the images of `ℛ*`** (limit-row; Bamler III,
proof of `Lem_weak_bckwds_pseudo`, l.7186–7199; Bamler II Theorem 9.31). Binders of (pt-mv)
without the `L²` hypothesis; for `p ∈ ℛ*` with `t(p) ∈ [-131, -1]` there are `r, V, c₀` with
`4r² ≤ 1` such that eventually `HeatKernelMeanValueCylinder` holds in row `L.subsequence (ξ (κ₀ k))`
around `(Φₖ(p), Tₖ + t(p))`.

*Why true.* Take a compact neighbourhood `K ⊆ ℛ*` of `p` in its time slice (`ℛ*` is open in
`ℛ`), with an `η > 0` kernel window. `radius_lower` on `K` gives `|Rm| ≤ r₀⁻²` on backward
parabolic balls of radius `r₀` around `Φₖ(K)`; `density_lower` gives the kernel floor `c` on
`Φₖ(K)` at times `Tₖ + t(p) + σ`, `|σ| ≤ η`; `slice_metric`/`joint_metric` (`C⁰` convergence of
`Φₖ^* gₖ` in charts) and the injectivity of `Φₖ` make `Φₖ(K)` contain `B_{q_k}(Φₖ(p), 2r)` for a
fixed small `r ≤ r₀/4` with `4r² ≤ min(η, 1)`, and give `|B_{q_k}(Φₖ(p), r)| ≥ V rⁿ` with `V` half
the limit volume ratio. Size: 150–250. -/
def WeakBckwdsDevSlabStarMeanValueCylinderStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ (aw : ℝ) (M : ℕ),
    (∀ k, (weakBckwdsDevSlabRows h L hξ hD (κ₀ (k + M))).shiftStart < aw) →
    Setting (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl M aw)
      (limitRowWindowCorrespondence (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr M aw)
      (∅ ∩ Ioo aw 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ (hI : ∀ o,
      (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl M aw o).times.OrdConnected)
    (hIn : ∀ o,
      (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl M aw o).times.Nontrivial)
    (hcompat : RegularPartsCompatible
      (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl M aw))
    (Dg : LimitRowSpacetimeMapsAlong'' (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr M aw hI hIn
      hcompat id),
  ∀ p ∈ limitRowStar (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr M aw hI hIn hcompat,
    (p.time : ℝ) ∈ Icc (-131 : ℝ) (-1) → ∃ r V c₀ : ℝ, 4 * r ^ 2 ≤ 1 ∧ ∀ᶠ k in atTop,
      HeatKernelMeanValueCylinder (X (L.subsequence (ξ (κ₀ k)))) (Dg.map k p)
        ((weakBckwdsDevSlabRows h L hξ hD (κ₀ k)).T + (p.time : ℝ)) r V c₀

/-- **(pt-mv) over (MV-gen) and (MV-cyl).** Eventually the cylinder exists, `Dₖ ≥ 132` (so the
cylinder's window `[Tₖ + t(p) - 4r², Tₖ + t(p)] ⊆ [Tₖ - 132, Tₖ - 1] ⊆ [Tₖ - Dₖ, Tₖ]`), and the
`L²(ν)` bound holds on `[Tₖ - 132, Tₖ - 1/2]`; the mean value inequality gives
`|yₐ(Φₖ(p), Tₖ + t(p))| ≤ √(C C₂ / (c₀ V rⁿ))`. -/
theorem weakBckwdsDevSlabStarSplitMeanValue_of_children
    (hMV : HeatKernelLocalMeanValueStatement.{u} E)
    (hCyl : WeakBckwdsDevSlabStarMeanValueCylinderStatement.{u} E) :
    WeakBckwdsDevSlabStarSplitMeanValueStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h hL2 t ht L hLm ξ hξ hD κ₀ Rl Cr hlim aw M hlt hSet hI hIn
    hcompat Dg p hp hpt a
  obtain ⟨C, hC⟩ := hMV (hn ▸ h2)
  obtain ⟨r, V, c₀, hr4, hcyl⟩ := hCyl n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim
    aw M hlt hSet hI hIn hcompat Dg p hp hpt
  obtain ⟨C₂, hC₂⟩ := hL2 a
  have hκ : Tendsto (fun k => L.subsequence (ξ (κ₀ k))) atTop atTop :=
    (L.strictMono.comp (hξ.comp hlim.1)).tendsto_atTop
  refine ⟨Real.sqrt (C * C₂ / (c₀ * V * r ^ Module.finrank ℝ E)), ?_⟩
  filter_upwards [hcyl, hκ.eventually hC₂, (h.window_tendsto.comp hκ).eventually_ge_atTop 132]
    with k hk hL2k hDk
  set i := L.subsequence (ξ (κ₀ k))
  have hDk' : (132 : ℝ) ≤ D i := hDk
  have hks := h.kernel_start i
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  have hp1 := hpt.1
  have hp2 := hpt.2
  have hwin : Icc ((X i).time + (p.time : ℝ) - 4 * r ^ 2) ((X i).time + (p.time : ℝ)) ⊆
      Icc ((X i).time - D i) (X i).time :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hwin' : Icc ((X i).time + (p.time : ℝ) - 4 * r ^ 2) ((X i).time + (p.time : ℝ)) ⊆
      Icc ((X i).time - 132) ((X i).time - 1 / 2) :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hreg : Icc ((X i).time + (p.time : ℝ) - 4 * r ^ 2) ((X i).time + (p.time : ℝ)) ⊆
      (X i).domain.regular := fun s hs =>
    h.regular i ⟨hks.trans (hwin hs).1, (hwin hs).2⟩
  have hsq := hC (X i) (y i a) (Dg.map k p) ((X i).time + (p.time : ℝ)) r V c₀ C₂
    (by linarith) (by linarith) hreg ((h.smooth i a).mono (prod_mono hwin Subset.rfl))
    (fun s hs x => (h.heat i a s (hwin hs) x).mono hwin) hk
    (fun s hs => hL2k s (hwin' hs))
  exact Real.abs_le_sqrt hsq

/-! ## (gr-∇): the generic gradient estimate, the chain rule and the limit-row inputs -/

/-- **A gradient ball of a row** around `(z, t₀)` at scale `ρ` with sup bound `A`: for all times
`s, s' ∈ [t₀ - ρ², t₀]` and `w ∈ B̄_{g(s')}(z, ρ)`, `|Rm|(w, s) ≤ ρ⁻²`, `|∇Rm|(w, s) ≤ ρ⁻³` and
`|u(w, s)| ≤ A`. (All reference times `s'` are allowed, so that the estimate can use the ball at
any time of the window.) -/
def HeatGradientBall (X : ClosedUnitRicciSource.{u} E) (u : ℝ → X.data.M → ℝ) (z : X.data.M)
    (t₀ ρ A : ℝ) : Prop :=
  ∀ s ∈ Icc (t₀ - ρ ^ 2) t₀, ∀ s' ∈ Icc (t₀ - ρ ^ 2) t₀,
    ∀ w ∈ riemannianClosedBallOf (X.data.S.base.metric s') z ρ,
      curvDerivNorm 0 (X.data.S.base.metric s) w ≤ (ρ ^ 2)⁻¹ ∧
      curvDerivNorm 1 (X.data.S.base.metric s) w ≤ (ρ ^ 3)⁻¹ ∧ |u s w| ≤ A

variable (E) in
/-- **(GR-gen) The interior gradient estimate for a heat solution on a row** (generic: one closed
Ricci flow). There is `C = C(n)` such that for every row `X`, every heat solution `u` on
`[t₀ - ρ², t₀]` (regular times) and every gradient ball `HeatGradientBall X u z t₀ ρ A`,
`ρ² |∇u|²_{g(t₀)}(z, t₀) ≤ C A²` (stated for `n ≥ 2`, the consumers' range).

*Why true.* `RicciFlow.Geometry.HeatGradient.heat_gradNormSq_le_of_compactBall` with `H₁ = 1`,
`q = t₀`: its window `[t₀ - θρ², t₀]`, `θ = compactBallTheta n 1 = 1/(68 c + 1) ≤ 1`, lies in
`[t₀ - ρ², t₀]`; its ball `B̄_{g(t₀ - θρ²)}(z, ρ)` is one of the balls of `HeatGradientBall`
(`s' = t₀ - θρ²`) and is compact (closed manifold); `IsSolutionOn` is `X.data.isSolution`, and the
heat equation in the form `IsHeatOn` follows from the `HasDerivWithinAt` form on the window.
`C = compactBallConst n 1`. Size: 40–80. -/
def HeatLocalGradientStatement : Prop :=
  2 ≤ Module.finrank ℝ E → ∃ C : ℝ, ∀ (X : ClosedUnitRicciSource.{u} E)
    (u : ℝ → X.data.M → ℝ) (z : X.data.M) (t₀ ρ A : ℝ), 0 < ρ →
    Icc (t₀ - ρ ^ 2) t₀ ⊆ X.domain.regular →
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Icc (t₀ - ρ ^ 2) t₀ ×ˢ univ) →
    (∀ s ∈ Icc (t₀ - ρ ^ 2) t₀, ∀ x,
      HasDerivWithinAt (fun s => u s x) (sliceLaplacian X.data.S.base.metric s (u s) x)
        (Icc (t₀ - ρ ^ 2) t₀) s) →
    HeatGradientBall X u z t₀ ρ A →
    ρ ^ 2 * gradNormSq (X.data.S.base.metric t₀) (u t₀) z ≤ C * A ^ 2

variable (E) in
/-- **(GR-chain) Coordinate differential of a composite against the metric gradient** (generic).
If `f : M → ℝ` is differentiable at `F v`, `F : ℝᵐ → M` is differentiable at `v`, and
`g(dF(v) w, dF(v) w) ≤ Λ² ‖w‖²` for all `w`, with `Λ ≥ 0`, then
`‖d(f ∘ F)(v)‖ ≤ Λ |∇f|_g(F v)`.

*Why true.* `d(f ∘ F)(v) w = df(dF(v) w) = g(∇f, dF(v) w)` (`gradientFun` is the metric sharp of
`mfderiv f`, `fderiv = mfderiv` on vector spaces, chain rule), and Cauchy–Schwarz for `g` gives
`|g(∇f, dF(v) w)| ≤ |∇f|_g Λ ‖w‖`. Size: 30–60. -/
def ChartGradientChainBoundStatement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (m : ℕ) (f : M → ℝ)
    (F : EuclideanSpace ℝ (Fin m) → M) (v : EuclideanSpace ℝ (Fin m)) (Λ : ℝ), 0 ≤ Λ →
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f (F v) → MDifferentiableAt (𝓡 m) 𝓘(ℝ, E) F v →
    (∀ w : EuclideanSpace ℝ (Fin m),
      g.inner (F v) (mfderiv (𝓡 m) 𝓘(ℝ, E) F v w) (mfderiv (𝓡 m) 𝓘(ℝ, E) F v w) ≤
        Λ ^ 2 * ‖w‖ ^ 2) →
    ‖fderiv ℝ (fun w => f (F w)) v‖ ≤ Λ * Real.sqrt (gradNormSq g f (F v))

variable (E) in
/-- **(GR-ball) Uniform gradient balls around the images of a chart ball** (limit-row; Bamler III,
proof of `Lem_weak_bckwds_pseudo`, l.7186–7199; Bamler II Theorem 9.31). Binders of (gr-∇); for
every `r` with `B̄(e x, r) ⊆ e.target`, `e = chartAt x`, there are `ρ ∈ (0, 1]` and `A` such that
eventually, for every `v ∈ B̄(e x, r)`, `HeatGradientBall` holds for `yₐ` in row
`L.subsequence (ξ (κ₀ k))` around `(Φₖ(c(e⁻¹ v, s∞)), Tₖ + s∞)` at scale `ρ` with bound `A`.

*Why true.* `K = c(e⁻¹(B̄(e x, r)), s∞)` is a compact subset of `ℛ*` (as in (gr-sm)). The
curvature bounds: `radius_lower` and `joint_metric` (`C^∞` convergence, hence `|∇Rm|` bounds) on
a compact parabolic neighbourhood of `K` in `ℛ*`, which contains the `gₖ`-balls of a fixed radius
around `Φₖ(K)` for large `k` (`C⁰` metric convergence). The sup bound `|yₐ| ≤ A`: (MV-gen) on
mean value cylinders around the points of that neighbourhood (uniform constants by compactness,
as in (MV-cyl)) over the (pt-L²) bound `weakBckwdsRowSplitL2Bound`. Size: 150–250. -/
def WeakBckwdsDevSlabChartGradientBallStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ (c : Rl.flow.RegularChart) (slim : ℝ) (hslim : slim ∈ c.times),
    slim ∈ Icc (-131 : ℝ) (-1) →
  ∀ (aw : ℝ) (M : ℕ), aw < slim →
    (∀ k, (weakBckwdsDevSlabRows h L hξ hD (κ₀ (k + M))).shiftStart < aw) →
    Setting (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl M aw)
      (limitRowWindowCorrespondence (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr M aw)
      (∅ ∩ Ioo aw 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ (hI : ∀ o,
      (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl M aw o).times.OrdConnected)
    (hIn : ∀ o,
      (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl M aw o).times.Nontrivial)
    (hcompat : RegularPartsCompatible
      (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl M aw))
    (Dg : LimitRowSpacetimeMapsAlong'' (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr M aw hI hIn
      hcompat id),
  ∀ (a : Fin (n - 2)) (x : c.Carrier) (r : ℝ),
    Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin c.dim)) x x) r ⊆
      (chartAt (EuclideanSpace ℝ (Fin c.dim)) x).target →
    ∃ ρ A : ℝ, 0 < ρ ∧ ρ ^ 2 ≤ 1 ∧ ∀ᶠ k in atTop,
      ∀ v ∈ Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin c.dim)) x x) r,
        HeatGradientBall (X (L.subsequence (ξ (κ₀ k)))) (y (L.subsequence (ξ (κ₀ k))) a)
          (Dg.map k (c.toSpaceTime ((chartAt (EuclideanSpace ℝ (Fin c.dim)) x).symm v,
            ⟨slim, hslim⟩)))
          ((weakBckwdsDevSlabRows h L hξ hD (κ₀ k)).T + slim) ρ A

variable (E) in
/-- **(GR-metric) The pulled-back row metrics are eventually bounded on a chart ball**
(limit-row; Bamler II Theorem 9.31(a)). Binders of (gr-∇); for every `r` with
`B̄(e x, r) ⊆ e.target` there is `Λ` such that eventually, for `v ∈ B̄(e x, r)` and every `w`,
`gₖ(Tₖ + s∞)(dFₖ(v) w, dFₖ(v) w) ≤ Λ² ‖w‖²`, `Fₖ = Φₖ ∘ c(·, s∞) ∘ e⁻¹`.

*Why true.* `K = c(e⁻¹(B̄), s∞) ⊆ ℛ*` is compact; `slice_metric` with `c' = e`
(`chart_mem_atlas`) and the compact `B̄ ⊆ e.target` gives `C⁰` convergence of the coordinate
pullbacks `rowSliceMetricCoord` to the limit coefficients `sliceMetricCoord (c.metric s∞) e`,
which are bounded on the compact `B̄ × B̄(0, 1)²`; homogeneity in `w`. Where `Fₖ` is not
differentiable, `mfderiv = 0`. Size: 50–90. -/
def WeakBckwdsDevSlabChartPullbackBoundStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (κ₀ : ℕ → ℕ) (Rl : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (Cr : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr →
  ∀ (c : Rl.flow.RegularChart) (slim : ℝ) (hslim : slim ∈ c.times),
    slim ∈ Icc (-131 : ℝ) (-1) →
  ∀ (aw : ℝ) (M : ℕ), aw < slim →
    (∀ k, (weakBckwdsDevSlabRows h L hξ hD (κ₀ (k + M))).shiftStart < aw) →
    Setting (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl M aw)
      (limitRowWindowCorrespondence (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr M aw)
      (∅ ∩ Ioo aw 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ (hI : ∀ o,
      (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl M aw o).times.OrdConnected)
    (hIn : ∀ o,
      (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl M aw o).times.Nontrivial)
    (hcompat : RegularPartsCompatible
      (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl M aw))
    (Dg : LimitRowSpacetimeMapsAlong'' (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr M aw hI hIn
      hcompat id),
  ∀ (x : c.Carrier) (r : ℝ),
    Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin c.dim)) x x) r ⊆
      (chartAt (EuclideanSpace ℝ (Fin c.dim)) x).target →
    ∃ Λ : ℝ, ∀ᶠ k in atTop,
      ∀ v ∈ Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin c.dim)) x x) r,
      ∀ w : EuclideanSpace ℝ (Fin c.dim),
        ((X (L.subsequence (ξ (κ₀ k)))).data.S.base.metric
            ((weakBckwdsDevSlabRows h L hξ hD (κ₀ k)).T + slim)).inner
          (Dg.map k (c.toSpaceTime ((chartAt (EuclideanSpace ℝ (Fin c.dim)) x).symm v,
            ⟨slim, hslim⟩)))
          (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun w' => Dg.map k (c.toSpaceTime
            ((chartAt (EuclideanSpace ℝ (Fin c.dim)) x).symm w', ⟨slim, hslim⟩))) v w)
          (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun w' => Dg.map k (c.toSpaceTime
            ((chartAt (EuclideanSpace ℝ (Fin c.dim)) x).symm w', ⟨slim, hslim⟩))) v w) ≤
          Λ ^ 2 * ‖w‖ ^ 2

/-- **(gr-∇) over (GR-gen), (GR-chain), (GR-ball) and (GR-metric).** Take `r = r₀/2` with
`B(e x, r₀) ⊆ e.target`. Eventually, for `v ∈ B̄(e x, r)`: `Fₖ = Φₖ ∘ c(·, s∞) ∘ e⁻¹` is smooth
at `v` and `yₐ(·, Tₖ + s∞)` is smooth (as in (gr-sm)); (GR-ball) and (GR-gen) give
`|∇yₐ|² ≤ C A² / ρ²` at `Fₖ(v)`; (GR-metric) gives `|dFₖ(v) w| ≤ |Λ| ‖w‖`; (GR-chain) gives
`‖d(yₐ ∘ Fₖ)(v)‖ ≤ |Λ| √(C A² / ρ²)`. -/
theorem weakBckwdsDevSlabChartSplitReadFderivBound_of_children
    (hGen : HeatLocalGradientStatement.{u} E)
    (hChain : ChartGradientChainBoundStatement.{u} E)
    (hBall : WeakBckwdsDevSlabChartGradientBallStatement.{u} E)
    (hMet : WeakBckwdsDevSlabChartPullbackBoundStatement.{u} E) :
    WeakBckwdsDevSlabChartSplitReadFderivBoundStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim c slim hslim hslI aw M haw
    hlt hSet hI hIn hcompat Dg a x
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1
    (chartAt (EuclideanSpace ℝ (Fin c.dim)) x).open_target _
    (mem_chart_target (EuclideanSpace ℝ (Fin c.dim)) x)
  have hsub : Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin c.dim)) x x) (r₀ / 2) ⊆
      (chartAt (EuclideanSpace ℝ (Fin c.dim)) x).target :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball
  obtain ⟨C, hC⟩ := hGen (hn ▸ h2)
  obtain ⟨ρ, A, hρ, hρ1, hgb⟩ := hBall n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim
    c slim hslim hslI aw M haw hlt hSet hI hIn hcompat Dg a x (r₀ / 2) hsub
  obtain ⟨Λ, hΛ⟩ := hMet n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim
    c slim hslim hslI aw M haw hlt hSet hI hIn hcompat Dg x (r₀ / 2) hsub
  refine ⟨r₀ / 2, half_pos hr₀, |Λ| * Real.sqrt (C * A ^ 2 / ρ ^ 2), hsub, ?_⟩
  set e := chartAt (EuclideanSpace ℝ (Fin c.dim)) x with he
  have htol := (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  have hs0 : slim < 0 := by linarith [hslI.2]
  have hstar : ∀ z : c.Carrier, c.toSpaceTime (z, ⟨slim, hslim⟩) ∈
      limitRowStar (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr M aw hI hIn hcompat := fun z =>
    mem_limitRowStar_of_mem_regularPart htol hlim hSet hI hIn hcompat
      (regularChart_toSpaceTime_mem_regularPart c z
        (limitRow_mem_interior_times htol hlim c hslim hs0 ⟨z⟩) hslim) ⟨haw, hs0⟩
  have hcont : Continuous fun z : c.Carrier => c.toSpaceTime (z, ⟨slim, hslim⟩) :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
  have hKc : IsCompact ((fun z : c.Carrier => c.toSpaceTime (z, ⟨slim, hslim⟩)) ''
      (e.symm '' Metric.closedBall (e x) (r₀ / 2))) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hsub)).image
      hcont
  have hev := Dg.exhausts _ hKc (by rintro _ ⟨z, -, rfl⟩; exact hstar z)
  have hκ : Tendsto (fun k => L.subsequence (ξ (κ₀ k))) atTop atTop :=
    (L.strictMono.comp (hξ.comp hlim.1)).tendsto_atTop
  filter_upwards [hev, (h.window_tendsto.comp hκ).eventually_ge_atTop 132, hgb, hΛ]
    with k hk hDk hgk hΛk v hv
  set i := L.subsequence (ξ (κ₀ k))
  have hDk' : (132 : ℝ) ≤ D i := hDk
  have hks := h.kernel_start i
  have hvt : v ∈ e.target := hsub hv
  have hdom : c.toSpaceTime (e.symm v, ⟨slim, hslim⟩) ∈ Dg.domain k :=
    hk ⟨e.symm v, ⟨v, hv, rfl⟩, rfl⟩
  have hρ2 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hwin : Icc ((X i).time + slim - ρ ^ 2) ((X i).time + slim) ⊆
      Icc ((X i).time - D i) (X i).time :=
    Icc_subset_Icc (by linarith [hslI.1]) (by linarith [hslI.2])
  have hreg : Icc ((X i).time + slim - ρ ^ 2) ((X i).time + slim) ⊆ (X i).domain.regular :=
    fun s hs => h.regular i ⟨hks.trans (hwin hs).1, (hwin hs).2⟩
  have hy : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y i a ((X i).time + slim)) := by
    apply contMDiffOn_univ.mp
    exact (h.smooth _ a).comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨hwin ⟨by linarith, le_rfl⟩, mem_univ _⟩)
  have hmap : ContMDiffAt (𝓡 c.dim) 𝓘(ℝ, E) ∞
      (fun z => Dg.map k (c.toSpaceTime (z, ⟨slim, hslim⟩))) (e.symm v) :=
    (Dg.slice_smooth c k slim hslim).contMDiffAt
      (((Dg.domain_open k).preimage hcont).mem_nhds hdom)
  have hsymm : ContMDiffAt (𝓡 c.dim) (𝓡 c.dim) ∞ e.symm v :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds hvt)
  have hF : MDifferentiableAt (𝓡 c.dim) 𝓘(ℝ, E)
      (fun w => Dg.map k (c.toSpaceTime (e.symm w, ⟨slim, hslim⟩))) v :=
    (hmap.comp v hsymm).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (y i a ((X i).time + slim))
      (Dg.map k (c.toSpaceTime (e.symm v, ⟨slim, hslim⟩))) :=
    hy.contMDiffAt.mdifferentiableAt (by simp)
  have hgrad := hC (X i) (y i a) (Dg.map k (c.toSpaceTime (e.symm v, ⟨slim, hslim⟩)))
    ((X i).time + slim) ρ A hρ hreg ((h.smooth i a).mono (prod_mono hwin Subset.rfl))
    (fun s hs z => (h.heat i a s (hwin hs) z).mono hwin) (hgk v hv)
  have hG : gradNormSq ((X i).data.S.base.metric ((X i).time + slim)) (y i a ((X i).time + slim))
      (Dg.map k (c.toSpaceTime (e.symm v, ⟨slim, hslim⟩))) ≤ C * A ^ 2 / ρ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hch := hChain (X i).data.M ((X i).data.S.base.metric ((X i).time + slim)) c.dim
    (y i a ((X i).time + slim)) (fun w => Dg.map k (c.toSpaceTime (e.symm w, ⟨slim, hslim⟩)))
    v |Λ| (abs_nonneg Λ) hf hF (fun w => by rw [sq_abs]; exact hΛk v hv w)
  calc _ ≤ |Λ| * Real.sqrt (gradNormSq ((X i).data.S.base.metric ((X i).time + slim))
        (y i a ((X i).time + slim)) (Dg.map k (c.toSpaceTime (e.symm v, ⟨slim, hslim⟩)))) := hch
    _ ≤ |Λ| * Real.sqrt (C * A ^ 2 / ρ ^ 2) := by gcongr

/-! ## (Q2a-bd) over the six parabolic leaves -/

/-- **(Q2a-bd) over the six leaves** (MV-gen), (MV-cyl), (GR-gen), (GR-chain), (GR-ball),
(GR-metric), through J699's `weakBckwdsDevSlabChartSplitReadBound_of_mv_fderiv` ((pt-L²) and
(gr-sm) being proved). -/
theorem weakBckwdsDevSlabChartSplitReadBound_of_parabolic_leaves
    (hMV : HeatKernelLocalMeanValueStatement.{u} E)
    (hCyl : WeakBckwdsDevSlabStarMeanValueCylinderStatement.{u} E)
    (hGen : HeatLocalGradientStatement.{u} E)
    (hChain : ChartGradientChainBoundStatement.{u} E)
    (hBall : WeakBckwdsDevSlabChartGradientBallStatement.{u} E)
    (hMet : WeakBckwdsDevSlabChartPullbackBoundStatement.{u} E) :
    WeakBckwdsDevSlabChartSplitReadBoundStatement.{u} E :=
  weakBckwdsDevSlabChartSplitReadBound_of_mv_fderiv
    (weakBckwdsDevSlabStarSplitMeanValue_of_children hMV hCyl)
    (weakBckwdsDevSlabChartSplitReadFderivBound_of_children hGen hChain hBall hMet)

end RicciFlow.Bamler.Structure
