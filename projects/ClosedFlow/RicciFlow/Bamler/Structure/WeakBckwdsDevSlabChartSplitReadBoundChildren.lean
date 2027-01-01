/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabChartSplitReadBoundProof

/-! # (bd-pt) and (bd-grad) of (Q2a-bd), each over two named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: proof of `Lem_weak_bckwds_pseudo`,
l.7186–7199. Bamler II Theorem 9.31 (`Thm_smooth_convergence`, (a)).

J682 split (Q2a-bd) over (bd-pt) `WeakBckwdsDevSlabStarSplitBoundStatement` and (bd-grad)
`WeakBckwdsDevSlabChartSplitReadGradStatement`. This file splits each once more.

* (bd-pt) ⇐ (pt-L²) + (pt-mv):
  - (pt-L²) `WeakBckwdsRowSplitL2BoundStatement`: along rows satisfying (i)–(v), every splitting
    coordinate has eventually uniformly bounded `L²(ν_s)` norm for `s ∈ [Tᵢ - 132, Tᵢ - 1/2]`
    (`weakBckwdsRowSplitL2Bounded`). Chart-free and map-free.
  - (pt-mv) `WeakBckwdsDevSlabStarSplitMeanValueStatement`: (bd-pt) given that `L²` bound (the
    mean value inequality for the subsolution `yₐ²` on the radius and kernel floors).
  - Glue `weakBckwdsDevSlabStarSplitBound_of_children` (PROVED).
* (bd-grad) ⇐ (gr-sm) + (gr-∇):
  - (gr-sm) `WeakBckwdsDevSlabChartSplitReadDiffStatement`: for every closed coordinate ball
    inside the chart target, the chart reading is eventually differentiable on the ball.
    PROVED: `weakBckwdsDevSlabChartSplitReadDiff`.
  - (gr-∇) `WeakBckwdsDevSlabChartSplitReadFderivBoundStatement`: on some closed coordinate ball
    inside the chart target, the differential of the reading is eventually bounded by `Λ`.
  - Glue `weakBckwdsDevSlabChartSplitReadGrad_of_children` (PROVED): (gr-∇) gives the ball and
    `Λ`; (gr-sm) on that ball gives the differentiability; the two eventualities are combined.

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

/-! ## (bd-pt): the `L²(ν)` bound and the mean value step -/

/-- **The splitting coordinates have eventually bounded `L²(ν)` norm on `[Tᵢ - 132, Tᵢ - 1/2]`.**
For every coordinate `a` there is `C` with, eventually in `i`,
`∫ yᵢₐ(·, s)² dν_{xᵢ, Tᵢ; s} ≤ C` for all `s ∈ [Tᵢ - 132, Tᵢ - 1/2]`, where `ν` is the conjugate
kernel measure based at the row's `(time, basepoint)` (the measure of `IsStrongSplittingMap`). -/
def weakBckwdsRowSplitL2Bounded {n : ℕ} (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) : Prop :=
  ∀ a : Fin (n - 2), ∃ C : ℝ, ∀ᶠ i in atTop,
    ∀ s ∈ Icc ((X i).time - 132) ((X i).time - 1 / 2),
      ∫ x, y i a s x ^ 2 ∂conjugateKernelMeasure (X i).data.S.base.metric (X i).kernel
        (X i).time (X i).data.basepoint s ≤ C

variable (E) in
/-- **(pt-L²) Uniform `L²(ν)` bound for the splitting coordinates** (Bamler III, proof of
`Lem_weak_bckwds_pseudo`, l.7186–7199; Bamler II Theorem 9.31 strong splitting maps; the
Poincaré inequality for `ν`, Hein–Naber). Rows satisfying (i)–(v) of `Lem_weak_bckwds_pseudo`
satisfy `weakBckwdsRowSplitL2Bounded`.

*Why true.* Eventually `εᵢ < 1/264` and `Dᵢ ≥ 264`, so `[Tᵢ - 132, Tᵢ - 1/2]` lies in the splitting
band `[Tᵢ - εᵢ⁻¹, Tᵢ - εᵢ]` and in the heat window `[Tᵢ - Dᵢ, Tᵢ]`. Let
`F(t) = ∫ |∇yₐ|² dν_t`; along a heat solution and the conjugate heat kernel of a Ricci flow,
`F' = -2 ∫ |∇² yₐ|² dν_t ≤ 0` on `J = [max(Tᵢ - εᵢ⁻¹, Tᵢ - Dᵢ), s]`, so
`F(s) ≤ |J|⁻¹ ∫_J F ≤ |J|⁻¹ (|J| + εᵢ) ≤ 2` by the Gram bound (`IsStrongSplittingMap.gram`, the
`(a, a)` entry). The conjugate mean is `0` (`IsStrongSplittingMap.mean`), so the Poincaré
inequality `∫ f² dν_s ≤ 2 (Tᵢ - s) ∫ |∇f|² dν_s` gives `∫ yₐ(·, s)² dν_s ≤ 2 · 132 · 2`.
Size: 40–70. -/
def WeakBckwdsRowSplitL2BoundStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
    WeakBckwdsRowHyps n Y X D ε y U ψ → weakBckwdsRowSplitL2Bounded X y

variable (E) in
/-- **(pt-mv) The mean value step: an `L²(ν)` bound gives a pointwise bound at `ℛ*`** (Bamler III,
proof of `Lem_weak_bckwds_pseudo`, l.7186–7199). As (bd-pt)
`WeakBckwdsDevSlabStarSplitBoundStatement`, with `weakBckwdsRowSplitL2Bounded X y` as an
additional hypothesis.

*Why true.* Fix `p ∈ ℛ*` with `t(p) ∈ [-131, -1]` and a compact space-time neighbourhood
`K ⊆ ℛ*` of `p` with times in `[t(p) - 1/2, t(p)]` (`ℛ*` is open in the regular part). Eventually
`K ⊆ Dg.domain k` (`exhausts`), with a curvature-radius floor `r₀` (`radius_lower`), a kernel
floor `c₀` (`density_lower`) and `C⁰` convergence of the pulled-back metrics (`joint_metric`), so
`Φₖ(K)` contains a backward parabolic ball `P(Φₖ(p), r)` of fixed radius `r ≤ min(r₀, 1/2)` with
bounded geometry, on which `dν ≥ c₀ dgₖ`. `yₐ²` is a subsolution of the heat equation
(`□ yₐ² = -2 |∇yₐ|² ≤ 0`, `WeakBckwdsRowHyps.heat`), so the parabolic mean value inequality gives
`yₐ(Φₖ(p), Tₖ + t(p))² ≤ C r^{-n-2} ∫∫_P yₐ² dg dt ≤ C r^{-n-2} c₀⁻¹ ∫_{t(p)-1/2}^{t(p)}
∫ yₐ² dν dt`, bounded by the hypothesis (the times `Tₖ + t ∈ [Tₖ - 132, Tₖ - 1/2]`; the rows
`L.subsequence (ξ (κ₀ k))` tend to infinity, and the slab `T` is the row time). Size: 60–90. -/
def WeakBckwdsDevSlabStarSplitMeanValueStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  weakBckwdsRowSplitL2Bounded X y →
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
    (p.time : ℝ) ∈ Icc (-131 : ℝ) (-1) → ∀ a : Fin (n - 2), ∃ B : ℝ, ∀ᶠ k in atTop,
      |y (L.subsequence (ξ (κ₀ k))) a ((weakBckwdsDevSlabRows h L hξ hD (κ₀ k)).T + (p.time : ℝ))
        (Dg.map k p)| ≤ B

/-- **(bd-pt) over (pt-L²) and (pt-mv).** -/
theorem weakBckwdsDevSlabStarSplitBound_of_children
    (hL2 : WeakBckwdsRowSplitL2BoundStatement.{u} E)
    (hMV : WeakBckwdsDevSlabStarSplitMeanValueStatement.{u} E) :
    WeakBckwdsDevSlabStarSplitBoundStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h
  exact hMV n hn h2 Y X D ε y U ψ h (hL2 n hn h2 Y X D ε y U ψ h)

/-! ## (bd-grad): differentiability and the differential bound -/

variable (E) in
/-- **(gr-sm) The chart reading is eventually differentiable on every coordinate ball in the
chart target** (Bamler III, proof of `Lem_weak_bckwds_pseudo`, l.7186–7199; Bamler II
Theorem 9.31(a)). Binders of (bd-grad) `WeakBckwdsDevSlabChartSplitReadGradStatement`; for every
`r` with `B̄(e x, r) ⊆ e.target`, `e = chartAt x`, eventually `v ↦ g k a (e⁻¹ v)` is
differentiable at every `v ∈ B̄(e x, r)`.

*Why true.* `K = c(e⁻¹(B̄(e x, r)), s∞)` is compact (`e⁻¹` is continuous on `e.target`) and lies
in `ℛ*` (chart times `< 0` are interior, `limitRow_mem_interior_times`; regular points of the
window are in `ℛ*`, `mem_limitRowStar_of_mem_regularPart`), so eventually `K ⊆ Dg.domain k`
(`exhausts`). The preimage of the open `Dg.domain k` under `c(·, s∞)` is an open neighbourhood of
`e⁻¹ v`, on which the slice of `Φₖ` is smooth (`slice_smooth`); `yₐ(·, Tₖ + s∞)` is smooth since
`Tₖ + s∞` eventually lies in the heat window (`WeakBckwdsRowHyps.smooth`, `Dᵢ → ∞`); `e⁻¹` is
smooth on `e.target`. The composite is `C¹` at `v`, hence differentiable. Size: 40–60. -/
def WeakBckwdsDevSlabChartSplitReadDiffStatement : Prop :=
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
    ∀ᶠ k in atTop, ∀ v ∈ Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin c.dim)) x x) r,
      DifferentiableAt ℝ (fun w => weakBckwdsDevSlabChartSplitRead Dg c hslim k a
        ((chartAt (EuclideanSpace ℝ (Fin c.dim)) x).symm w)) v

variable (E) in
/-- **(gr-∇) The differential of the chart reading is eventually uniformly bounded on a
coordinate ball** (Bamler III, proof of `Lem_weak_bckwds_pseudo`, l.7186–7199; Bamler II
Theorem 9.31(a)). Binders of (bd-grad); there are `r > 0` with `B̄(e x, r) ⊆ e.target` and `Λ`
such that eventually `‖d(v ↦ g k a (e⁻¹ v))(v)‖ ≤ Λ` on `B̄(e x, r)` (the Fréchet derivative,
`0` where not differentiable).

*Why true.* Take `r` with `B̄(e x, 2r) ⊆ e.target`. On the compact `K = c(e⁻¹(B̄(e x, r)), s∞) ⊆
ℛ*`, eventually inside `Dg.domain k`, the differential is `dyₐ ∘ dΦₖ ∘ d(e⁻¹)`:
`|d(e⁻¹)|` is bounded on the compact ball, `|dΦₖ(w)|_{gₖ} ≤ 2 |w|_{g∞}` eventually by `C⁰`
slice-metric convergence (`slice_metric`), and `|∇yₐ| ≤ C` on `Φₖ(K)` at time `Tₖ + s∞` by the
interior parabolic gradient estimate for the heat solution `yₐ` on backward parabolic balls of
fixed size with bounded geometry (`radius_lower`, `joint_metric`) over the local sup bound of
(pt-mv), itself over the (pt-L²) bound and the kernel floor (`density_lower`). Size: 80–120. -/
def WeakBckwdsDevSlabChartSplitReadFderivBoundStatement : Prop :=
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
  ∀ (a : Fin (n - 2)) (x : c.Carrier), ∃ r : ℝ, 0 < r ∧ ∃ Λ : ℝ,
    Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin c.dim)) x x) r ⊆
      (chartAt (EuclideanSpace ℝ (Fin c.dim)) x).target ∧
    ∀ᶠ k in atTop, ∀ v ∈ Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin c.dim)) x x) r,
      ‖fderiv ℝ (fun w => weakBckwdsDevSlabChartSplitRead Dg c hslim k a
        ((chartAt (EuclideanSpace ℝ (Fin c.dim)) x).symm w)) v‖ ≤ Λ

/-- **(bd-grad) over (gr-sm) and (gr-∇).** (gr-∇) supplies the ball and `Λ`; (gr-sm) on that
ball supplies the eventual differentiability. -/
theorem weakBckwdsDevSlabChartSplitReadGrad_of_children
    (hS : WeakBckwdsDevSlabChartSplitReadDiffStatement.{u} E)
    (hB : WeakBckwdsDevSlabChartSplitReadFderivBoundStatement.{u} E) :
    WeakBckwdsDevSlabChartSplitReadGradStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim c slim hslim hslI aw M haw
    hlt hSet hI hIn hcompat Dg a x
  obtain ⟨r, hr, Λ, hsub, hev⟩ := hB n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim c
    slim hslim hslI aw M haw hlt hSet hI hIn hcompat Dg a x
  refine ⟨r, hr, Λ, hsub, ?_⟩
  filter_upwards [hS n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim c slim hslim hslI
    aw M haw hlt hSet hI hIn hcompat Dg a x r hsub, hev] with k hdk hbk v hv
  exact ⟨hdk v hv, hbk v hv⟩

/-- **(gr-sm) PROVED.** `c(e⁻¹(B̄), s∞)` is a compact subset of `ℛ*`, eventually inside the
open `Dg.domain k`; there the slice of `Φₖ` is smooth, `yₐ(·, Tₖ + s∞)` is smooth once
`Dₖ ≥ 131`, and `e⁻¹` is smooth on `e.target`. -/
theorem weakBckwdsDevSlabChartSplitReadDiff :
    WeakBckwdsDevSlabChartSplitReadDiffStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim c slim hslim hslI aw M haw
    hlt hSet hI hIn hcompat Dg a x r hsub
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
      (e.symm '' Metric.closedBall (e x) r)) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hsub)).image
      hcont
  have hev := Dg.exhausts _ hKc (by rintro _ ⟨z, -, rfl⟩; exact hstar z)
  have hκ : Tendsto (fun k => L.subsequence (ξ (κ₀ k))) atTop atTop :=
    (L.strictMono.comp (hξ.comp hlim.1)).tendsto_atTop
  filter_upwards [hev, (h.window_tendsto.comp hκ).eventually_ge_atTop 131] with k hk hDk v hv
  have hvt : v ∈ e.target := hsub hv
  have hdom : c.toSpaceTime (e.symm v, ⟨slim, hslim⟩) ∈ Dg.domain k :=
    hk ⟨e.symm v, ⟨v, hv, rfl⟩, rfl⟩
  have htime : (X (L.subsequence (ξ (κ₀ k)))).time + slim ∈
      Icc ((X (L.subsequence (ξ (κ₀ k)))).time - D (L.subsequence (ξ (κ₀ k))))
        (X (L.subsequence (ξ (κ₀ k)))).time := by
    have : (131 : ℝ) ≤ D (L.subsequence (ξ (κ₀ k))) := hDk
    constructor <;> linarith [hslI.1, hslI.2]
  have hy : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (y (L.subsequence (ξ (κ₀ k))) a ((X (L.subsequence (ξ (κ₀ k)))).time + slim)) := by
    apply contMDiffOn_univ.mp
    exact (h.smooth _ a).comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨htime, mem_univ _⟩)
  have hmap : ContMDiffAt (𝓡 c.dim) 𝓘(ℝ, E) ∞
      (fun z => Dg.map k (c.toSpaceTime (z, ⟨slim, hslim⟩))) (e.symm v) :=
    (Dg.slice_smooth c k slim hslim).contMDiffAt
      (((Dg.domain_open k).preimage hcont).mem_nhds hdom)
  have hsymm : ContMDiffAt (𝓡 c.dim) (𝓡 c.dim) ∞ e.symm v :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds hvt)
  have hall := (hy.contMDiffAt.comp v (hmap.comp v hsymm)).mdifferentiableAt (by simp)
  exact mdifferentiableAt_iff_differentiableAt.1 hall

/-- **(Q2a-bd) over the four leaves** (pt-L²), (pt-mv), (gr-sm), (gr-∇), through J682's glue. -/
theorem weakBckwdsDevSlabChartSplitReadBound_of_leaves
    (hL2 : WeakBckwdsRowSplitL2BoundStatement.{u} E)
    (hMV : WeakBckwdsDevSlabStarSplitMeanValueStatement.{u} E)
    (hS : WeakBckwdsDevSlabChartSplitReadDiffStatement.{u} E)
    (hB : WeakBckwdsDevSlabChartSplitReadFderivBoundStatement.{u} E) :
    WeakBckwdsDevSlabChartSplitReadBoundStatement.{u} E :=
  weakBckwdsDevSlabChartSplitReadBound_of_children
    (weakBckwdsDevSlabStarSplitBound_of_children hL2 hMV)
    (weakBckwdsDevSlabChartSplitReadGrad_of_children hS hB)

/-- **(bd-grad) over (gr-∇) alone**, (gr-sm) being proved. -/
theorem weakBckwdsDevSlabChartSplitReadGrad_of_fderivBound
    (hB : WeakBckwdsDevSlabChartSplitReadFderivBoundStatement.{u} E) :
    WeakBckwdsDevSlabChartSplitReadGradStatement.{u} E :=
  weakBckwdsDevSlabChartSplitReadGrad_of_children weakBckwdsDevSlabChartSplitReadDiff hB

/-- **(Q2a-bd) over the three open leaves** (pt-L²), (pt-mv), (gr-∇). -/
theorem weakBckwdsDevSlabChartSplitReadBound_of_open_leaves
    (hL2 : WeakBckwdsRowSplitL2BoundStatement.{u} E)
    (hMV : WeakBckwdsDevSlabStarSplitMeanValueStatement.{u} E)
    (hB : WeakBckwdsDevSlabChartSplitReadFderivBoundStatement.{u} E) :
    WeakBckwdsDevSlabChartSplitReadBoundStatement.{u} E :=
  weakBckwdsDevSlabChartSplitReadBound_of_leaves hL2 hMV weakBckwdsDevSlabChartSplitReadDiff hB

end RicciFlow.Bamler.Structure
