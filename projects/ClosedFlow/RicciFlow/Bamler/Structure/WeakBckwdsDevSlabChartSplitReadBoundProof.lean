/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabChartSplitReadProof
import RicciFlow.Bamler.Structure.CentredPastWindowTiedLimitChildren
import RicciFlow.Bamler.Structure.CodimTwoConeLimitCompatibleProof

/-! # (Q2a-bd): the chart reading of the splitting coordinates is bounded and equicontinuous

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: proof of `Lem_weak_bckwds_pseudo`,
l.7186–7199. Bamler II Theorem 9.31 (`Thm_smooth_convergence`, (a)).

J675's (Q2a-bd) `WeakBckwdsDevSlabChartSplitReadBoundStatement` asks that the reading
`g k a x = yₐ(Φₖ(c(x, s∞)), Tₖ + s∞)` through tied glued maps `Φₖ = Dg.map k` be eventually
bounded at every chart point and eventually equicontinuous at every chart point.

Split (both children over the same fixed `Dg`):

* (bd-pt) `WeakBckwdsDevSlabStarSplitBoundStatement`: at every point `p ∈ ℛ*` of the window at a
  time in `[-131, -1]`, `yₐ(Φₖ(p), Tₖ + t(p))` is eventually bounded. Chart-free.
* (bd-grad) `WeakBckwdsDevSlabChartSplitReadGradStatement`: read in the chart `chartAt x` of the
  chart manifold, the reading is eventually differentiable with a uniformly bounded differential
  on a closed coordinate ball about the coordinates of `x`.
* Glue `weakBckwdsDevSlabChartSplitReadBound_of_children` (PROVED): the bound at `x` is (bd-pt)
  at `p = c(x, s∞)`, which lies in `ℛ*` because chart times `< 0` of the limit are interior
  (`limitRow_mem_interior_times`) and regular points of the window lie in `ℛ*`
  (`mem_limitRowStar_of_mem_regularPart`, via the proved `limitRowRegularStar`); equicontinuity
  at `x` is the mean value inequality on the convex coordinate ball, pulled back through the
  chart (continuous at `x`, left inverse on its source).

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

/-! ## The children -/

variable (E) in
/-- **(bd-pt) The coordinates read through the tied maps are eventually bounded at each point of
`ℛ*`** (Bamler III, proof of `Lem_weak_bckwds_pseudo`, l.7186–7199; Bamler II Theorem 9.31(a)).
For tied glued maps `Dg` on a window `(a, 0)` and `p ∈ ℛ*` with `t(p) ∈ [-131, -1]`,
`yⱼ(Φₖ(p), Tₖ + t(p))` is eventually bounded in `k`.

*Why true.* `εᵢ → 0` and `Dᵢ → ∞`, so the splitting band and the heat window eventually contain
`[Tᵢ - 132, Tᵢ - 1/2]`. Conjugate mean `0` and Gram error `≤ εᵢ` (`IsStrongSplittingMap`), the
monotonicity of `∫|∇yⱼ|² dν_t` and the Poincaré inequality of `ν_t` give
`∫ yⱼ² dν_{Tᵢ+s} ≤ 2·132·(1 + o(1))` for `s ∈ [-132, -1/2]`. A compact space-time neighbourhood
`K ⊆ ℛ*` of `p` lies in `Dg.domain k` eventually (`exhausts`) with a curvature-radius floor
(`radius_lower`), a kernel floor (`density_lower`) and `C⁰` metric convergence (`joint_metric`),
so `Φₖ(K)` contains a backward parabolic ball `P(Φₖ(p), r)` of fixed size with bounded geometry
on which `dν ≥ c dg`; `yⱼ²` is a subsolution of the heat equation, so the parabolic mean value
inequality bounds `yⱼ(Φₖ(p), Tₖ + t(p))²` by `C r^{-n-2} c⁻¹ ∫∫ yⱼ² dν dt`. Size: 80–140. Next
split: (pt-L²) the uniform `L²(ν)` bound (40–70); (pt-mv) the mean value step on the floors
(60–90). -/
def WeakBckwdsDevSlabStarSplitBoundStatement : Prop :=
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
    (p.time : ℝ) ∈ Icc (-131 : ℝ) (-1) → ∀ a : Fin (n - 2), ∃ B : ℝ, ∀ᶠ k in atTop,
      |y (L.subsequence (ξ (κ₀ k))) a ((weakBckwdsDevSlabRows h L hξ hD (κ₀ k)).T + (p.time : ℝ))
        (Dg.map k p)| ≤ B

variable (E) in
/-- **(bd-grad) The reading has a uniformly bounded differential in a chart about each point**
(Bamler III, proof of `Lem_weak_bckwds_pseudo`, l.7186–7199; Bamler II Theorem 9.31(a)). For
tied glued maps `Dg` on a window `(a, 0)` with `a < s∞` and a chart point `x`, with
`e = chartAt x` of the chart manifold, there are `r > 0` with `B̄(e x, r) ⊆ e.target` and `Λ`
such that eventually `v ↦ g k j (e⁻¹ v)` is differentiable at every `v ∈ B̄(e x, r)` with
differential of norm `≤ Λ`.

*Why true.* `c(e⁻¹(B̄(e x, r)), s∞)` is a compact subset of `ℛ*` (chart times `< 0` of the limit
are interior, `limitRow_mem_interior_times`), eventually inside the open `Dg.domain k`
(`exhausts`), where the slice of `Φₖ` is smooth (`slice_smooth`); `yⱼ(·, Tₖ + s∞)` is smooth
(`WeakBckwdsRowHyps.smooth`, eventually in the heat window) and `e⁻¹` is smooth on `e.target`.
The differential at `v` is `dyⱼ ∘ dΦₖ ∘ d(e⁻¹)`; `|dΦₖ(w)|_{gₖ} ≤ 2|w|_{g∞}` eventually by `C⁰`
slice-metric convergence (`slice_metric`), `|d(e⁻¹)|` is bounded on the compact ball, and
`|∇yⱼ| ≤ C` on `Φₖ(c(e⁻¹(B̄), s∞))` by interior parabolic gradient estimates over the (bd-pt)
`L²` bound with the radius and kernel floors (`radius_lower`, `density_lower`). Size: 120–180.
Next split: (gr-sm) eventual differentiability (40–60); (gr-∇) the interior gradient bound
(80–120). -/
def WeakBckwdsDevSlabChartSplitReadGradStatement : Prop :=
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
      DifferentiableAt ℝ (fun w => weakBckwdsDevSlabChartSplitRead Dg c hslim k a
        ((chartAt (EuclideanSpace ℝ (Fin c.dim)) x).symm w)) v ∧
      ‖fderiv ℝ (fun w => weakBckwdsDevSlabChartSplitRead Dg c hslim k a
        ((chartAt (EuclideanSpace ℝ (Fin c.dim)) x).symm w)) v‖ ≤ Λ

/-! ## The glue -/

/-- **(Q2a-bd) over (bd-pt) and (bd-grad).** The bound at `x` is (bd-pt) at `c(x, s∞) ∈ ℛ*`;
equicontinuity at `x` is the mean value inequality on the coordinate ball of (bd-grad), pulled
back through `chartAt x`. -/
theorem weakBckwdsDevSlabChartSplitReadBound_of_children
    (hP : WeakBckwdsDevSlabStarSplitBoundStatement.{u} E)
    (hG : WeakBckwdsDevSlabChartSplitReadGradStatement.{u} E) :
    WeakBckwdsDevSlabChartSplitReadBoundStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim c slim hslim hslI aw M haw
    hlt hS hI hIn hcompat Dg
  refine ⟨fun a x => ?_, fun a x η hη => ?_⟩
  · have htol := (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
    have hs0 : slim < 0 := by linarith [hslI.2]
    have hint : slim ∈ interior c.times :=
      limitRow_mem_interior_times htol hlim c hslim hs0 ⟨x⟩
    have hp : c.toSpaceTime (x, ⟨slim, hslim⟩) ∈
        limitRowStar (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr M aw hI hIn hcompat :=
      mem_limitRowStar_of_mem_regularPart htol hlim hS hI hIn hcompat
        (regularChart_toSpaceTime_mem_regularPart c x hint hslim) ⟨haw, hs0⟩
    exact hP n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim aw M hlt hS hI hIn
      hcompat Dg _ hp hslI a
  · obtain ⟨r, hr, Λ, -, hev⟩ := hG n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim c
      slim hslim hslI aw M haw hlt hS hI hIn hcompat Dg a x
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    set e := chartAt (EuclideanSpace ℝ (Fin c.dim)) x with he
    have hxs : x ∈ e.source := mem_chart_source _ x
    set δ := min r (η / (|Λ| + 1)) with hδdef
    have hΛ1 : 0 < |Λ| + 1 := by positivity
    have hδ : 0 < δ := lt_min hr (div_pos hη hΛ1)
    refine ⟨e.source ∩ e ⁻¹' Metric.ball (e x) δ,
      Filter.inter_mem (e.open_source.mem_nhds hxs)
        ((e.continuousAt hxs).preimage_mem_nhds (Metric.ball_mem_nhds _ hδ)), N,
      fun k hk z hz => ?_⟩
    have hzd : dist (e z) (e x) < δ := hz.2
    have hzr : e z ∈ Metric.closedBall (e x) r :=
      Metric.mem_closedBall.2 (le_trans hzd.le (min_le_left _ _))
    have hxr : e x ∈ Metric.closedBall (e x) r := Metric.mem_closedBall_self hr.le
    have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (fun v hv => (hN k hk v hv).1)
      (fun v hv => (hN k hk v hv).2) (convex_closedBall _ _) hxr hzr
    simp only [e.left_inv hz.1, e.left_inv hxs, ← dist_eq_norm] at hmvt
    have hδη : δ ≤ η / (|Λ| + 1) := min_le_right _ _
    calc _ ≤ Λ * dist (e z) (e x) := hmvt
      _ ≤ (|Λ| + 1) * dist (e z) (e x) :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self Λ]) dist_nonneg
      _ < (|Λ| + 1) * (η / (|Λ| + 1)) := by
          gcongr
          exact lt_of_lt_of_le hzd hδη
      _ = η := by field_simp

end RicciFlow.Bamler.Structure
