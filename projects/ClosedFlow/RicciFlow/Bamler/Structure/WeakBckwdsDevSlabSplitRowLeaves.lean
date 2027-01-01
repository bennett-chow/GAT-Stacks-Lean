/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevSlabSplitGenericLimits
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingCoordinateBound

/-! # The limit-row leaves of (Q2a-bd)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: proof of `Lem_weak_bckwds_pseudo`,
l.7186–7199; Bamler II Theorem 9.31(a).

J708 closed (Q2a-bd) `WeakBckwdsDevSlabChartSplitReadBoundStatement` over six parabolic leaves
(`weakBckwdsDevSlabChartSplitReadBound_of_parabolic_leaves`); J720/J733 proved the three generic
ones. This file treats the three limit-row leaves.

* (GR-metric) `WeakBckwdsDevSlabChartPullbackBoundStatement`: PROVED
  (`weakBckwdsDevSlabChartPullbackBound`). `slice_metric` of the glued maps at order `0` in the
  chart `e = chartAt x` on `K = B̄(e x, r)` gives uniform convergence of the coordinate pullbacks
  on `K × B̄(0, 1)²` to the limit coefficients, which are continuous
  (`sliceMetricCoord_contDiffOn`) hence bounded there; the quadratic form scales by `s²`
  (`quadratic_le_of_unitBall`).
* (MV-cyl) `WeakBckwdsDevSlabStarMeanValueCylinderStatement` ⇐ three children, each for all
  small `r` (the reference metric `g(t₀ - 4r²)` moves with `r`, so the children are not stated at
  one scale): (MV-cyl-curv) `WeakBckwdsDevSlabStarCylinderCurvatureStatement`, (MV-cyl-vol)
  `WeakBckwdsDevSlabStarCylinderVolumeStatement`, (MV-cyl-ker)
  `WeakBckwdsDevSlabStarCylinderKernelStatement`; glue
  `weakBckwdsDevSlabStarMeanValueCylinder_of_children` (PROVED).
* (GR-ball) `WeakBckwdsDevSlabChartGradientBallStatement` ⇐ two fixed-scale children:
  (GR-ball-curv) `WeakBckwdsDevSlabChartCurvatureBallStatement` (`|Rm|`, `|∇Rm|`) and
  (GR-ball-sup) `WeakBckwdsDevSlabChartSupBallStatement` (`|yₐ|`); glue
  `weakBckwdsDevSlabChartGradientBall_of_children` (PROVED).
* (Q2a-bd) over (MV-cyl) and (GR-ball): `weakBckwdsDevSlabChartSplitReadBound_of_row_leaves`,
  and over the five children: `weakBckwdsDevSlabChartSplitReadBound_of_row_children` (PROVED).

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

/-- **A quadratic form bounded on the unit ball** is bounded by `C ‖w‖²`: if `Q (s • w) = s² Q w`
and `Q ≤ C` on `B̄(0, 1)`, then `Q w ≤ C ‖w‖²`. -/
theorem quadratic_le_of_unitBall {d : ℕ} (Q : EuclideanSpace ℝ (Fin d) → ℝ) {C : ℝ}
    (hsmul : ∀ (s : ℝ) (w : EuclideanSpace ℝ (Fin d)), Q (s • w) = s * s * Q w)
    (hball : ∀ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ 1 → Q w ≤ C) :
    ∀ w : EuclideanSpace ℝ (Fin d), Q w ≤ C * ‖w‖ ^ 2 := by
  intro w
  rcases eq_or_ne w 0 with rfl | hw
  · have h0 := hsmul 0 0
    simp only [smul_zero, zero_mul] at h0
    simp [h0]
  · have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have h1 : ‖‖w‖⁻¹ • w‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn.ne']
    calc Q w = Q (‖w‖ • (‖w‖⁻¹ • w)) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      _ = ‖w‖ * ‖w‖ * Q (‖w‖⁻¹ • w) := hsmul _ _
      _ ≤ ‖w‖ * ‖w‖ * C := by gcongr; exact hball _ h1
      _ = C * ‖w‖ ^ 2 := by ring

/-- **(GR-metric) PROVED.** See the module docstring. -/
theorem weakBckwdsDevSlabChartPullbackBound :
    WeakBckwdsDevSlabChartPullbackBoundStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim c slim hslim hslI aw M haw
    hlt hSet hI hIn hcompat Dg x r hsub
  set e := chartAt (EuclideanSpace ℝ (Fin c.dim)) x with he
  have htol := (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  have hs0 : slim < 0 := by linarith [hslI.2]
  have hstar : ∀ z ∈ Metric.closedBall (e x) r, c.toSpaceTime (e.symm z, ⟨slim, hslim⟩) ∈
      limitRowStar (weakBckwdsDevSlabRows h L hξ hD) κ₀ Rl Cr M aw hI hIn hcompat := fun z _ =>
    mem_limitRowStar_of_mem_regularPart htol hlim hSet hI hIn hcompat
      (regularChart_toSpaceTime_mem_regularPart c (e.symm z)
        (limitRow_mem_interior_times htol hlim c hslim hs0 ⟨e.symm z⟩) hslim) ⟨haw, hs0⟩
  have hconv := Dg.slice_metric c slim hslim e (chart_mem_atlas _ x) _ hsub
    (isCompact_closedBall _ _) hstar 0
  have hSc : IsCompact (Metric.closedBall (e x) r ×ˢ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1)) :=
    (isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨B, hB⟩ := hSc.exists_bound_of_continuousOn
    ((sliceMetricCoord_contDiffOn (c.metric slim) (chart_mem_atlas _ x)).continuousOn.mono
      (prod_mono hsub (subset_univ _)))
  obtain ⟨k₀, hk₀⟩ := hconv 1 one_pos
  have hBl : ∀ (B' : E →L[ℝ] E →L[ℝ] ℝ) (A : EuclideanSpace ℝ (Fin c.dim) →L[ℝ] E) (s : ℝ)
      (w : EuclideanSpace ℝ (Fin c.dim)), B' (A (s • w)) (A (s • w)) = s * s * B' (A w) (A w) := by
    intro B' A s w
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  refine ⟨Real.sqrt (max B 0 + 1), ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  filter_upwards [eventually_ge_atTop k₀] with k hk v hv
  refine quadratic_le_of_unitBall _ (fun s w => hBl _ _ s w) ?_
  intro w hw
  have hmem : (v, w, w) ∈ Metric.closedBall (e x) r ×ˢ
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1) :=
    ⟨hv, mem_closedBall_zero_iff.mpr hw, mem_closedBall_zero_iff.mpr hw⟩
  have h1 := hk₀ k hk 0 le_rfl _ hmem
  have h2 := hB _ hmem
  rw [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_le] at h1
  rw [Real.norm_eq_abs, abs_le] at h2
  exact (sub_le_iff_le_add.mp h1.2).trans (by linarith [h2.2, le_max_left B 0])

/-! ## (MV-cyl) over three fixed-point children -/

variable (E) in
/-- **(MV-cyl-curv) Curvature on the cylinders around `Φₖ(p)`** (limit-row; Bamler II
Theorem 9.31, `radius_lower`). For `p ∈ ℛ*`, `t(p) ∈ [-131, -1]`, there is `r₁ > 0` such that for
every `r ∈ (0, r₁]` eventually `|Rm|_{g(s)} ≤ r⁻²` on `B̄_{g(t₀ - 4r²)}(Φₖ(p), 4r)` for
`s ∈ [t₀ - 4r², t₀]`, `t₀ = Tₖ + t(p)`.

*Why true.* `radius_lower` on `K = {p}` gives `r_Rm(Φₖ(p), t₀) ≥ r₀` eventually, i.e.
`|Rm| ≤ r₀⁻²` on the backward parabolic ball `P(Φₖ(p), t₀; r₀)`; under that bound the metrics on
`[t₀ - r₀², t₀]` are uniformly equivalent there, so for `r ≤ r₁ = r₀ / C(n)` the ball
`B̄_{g(t₀ - 4r²)}(Φₖ(p), 4r)` lies in `B_{g(t₀)}(Φₖ(p), r₀)`, and `r⁻² ≥ r₀⁻²`. Size: 80–150. -/
def WeakBckwdsDevSlabStarCylinderCurvatureStatement : Prop :=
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
    (p.time : ℝ) ∈ Icc (-131 : ℝ) (-1) →
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r ∈ Ioc (0 : ℝ) r₁, ∀ᶠ k in atTop,
      ∀ s ∈ Icc ((weakBckwdsDevSlabRows h L hξ hD (κ₀ k)).T + (p.time : ℝ) - 4 * r ^ 2)
          ((weakBckwdsDevSlabRows h L hξ hD (κ₀ k)).T + (p.time : ℝ)),
        ∀ z ∈ riemannianClosedBallOf
            ((X (L.subsequence (ξ (κ₀ k)))).data.S.base.metric
              ((weakBckwdsDevSlabRows h L hξ hD (κ₀ k)).T + (p.time : ℝ) - 4 * r ^ 2))
            (Dg.map k p) (4 * r),
          curvDerivNorm 0 ((X (L.subsequence (ξ (κ₀ k)))).data.S.base.metric s) z ≤ (r ^ 2)⁻¹

variable (E) in
/-- **(MV-cyl-vol) Volume of the cylinders' base balls around `Φₖ(p)`** (limit-row). For
`p ∈ ℛ*`, `t(p) ∈ [-131, -1]`, there is `r₂ > 0` such that for every `r ∈ (0, r₂]` there is
`V > 0` with eventually `|B_{g(t₀ - 4r²)}(Φₖ(p), r)| ≥ V rⁿ`, `t₀ = Tₖ + t(p)`.

*Why true.* Bamler II Theorem 9.31: `Φₖ^* gₖ → g^∞` in `C⁰` on a compact neighbourhood of the
worldline of `p` in `ℛ*` (`joint_metric`), and the limit ball of radius `r/2` around the point of
time `t(p) - 4r²` on that worldline has positive volume; alternatively the row's Nash entropy
floor `Y` gives `κ(Y)`-noncollapsing under `|Rm| ≤ r⁻²` (Bamler II Theorem 8.1). Size: 100–200. -/
def WeakBckwdsDevSlabStarCylinderVolumeStatement : Prop :=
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
    (p.time : ℝ) ∈ Icc (-131 : ℝ) (-1) →
    ∃ r₂ : ℝ, 0 < r₂ ∧ ∀ r ∈ Ioc (0 : ℝ) r₂, ∃ V : ℝ, 0 < V ∧ ∀ᶠ k in atTop,
      V * r ^ Module.finrank ℝ E ≤
        (riemannianVolumeMeasure 𝓘(ℝ, E) (X (L.subsequence (ξ (κ₀ k)))).data.M
          ((X (L.subsequence (ξ (κ₀ k)))).data.S.base.metric
            ((weakBckwdsDevSlabRows h L hξ hD (κ₀ k)).T + (p.time : ℝ) - 4 * r ^ 2))).real
          (riemannianBallOf ((X (L.subsequence (ξ (κ₀ k)))).data.S.base.metric
            ((weakBckwdsDevSlabRows h L hξ hD (κ₀ k)).T + (p.time : ℝ) - 4 * r ^ 2)) (Dg.map k p) r)

variable (E) in
/-- **(MV-cyl-ker) Conjugate kernel floor on the cylinders around `Φₖ(p)`** (limit-row). For
`p ∈ ℛ*`, `t(p) ∈ [-131, -1]`, there is `r₃ > 0` such that for every `r ∈ (0, r₃]` there is
`c₀ > 0` with eventually `K(basepoint, time; z, s) ≥ c₀` for `s ∈ [t₀ - 4r², t₀]` and
`z ∈ B_{g(t₀ - 4r²)}(Φₖ(p), 2r)`, `t₀ = Tₖ + t(p)`.

*Why true.* `density_lower` on a compact neighbourhood `K` of `p` in its time slice of `ℛ*`
gives a floor `c` on `Φₖ(K)` at times `t₀ + σ`, `|σ| ≤ η`; for `4r² ≤ η` and `r` small the
`C⁰` convergence of `Φₖ^* gₖ` (`slice_metric`, `joint_metric`), the injectivity of `Φₖ` and the
curvature bound near `Φₖ(p)` put `B_{g(t₀ - 4r²)}(Φₖ(p), 2r)` inside `Φₖ(K)` eventually.
Size: 150–250. -/
def WeakBckwdsDevSlabStarCylinderKernelStatement : Prop :=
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
    (p.time : ℝ) ∈ Icc (-131 : ℝ) (-1) →
    ∃ r₃ : ℝ, 0 < r₃ ∧ ∀ r ∈ Ioc (0 : ℝ) r₃, ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ᶠ k in atTop,
      ∀ s ∈ Icc ((weakBckwdsDevSlabRows h L hξ hD (κ₀ k)).T + (p.time : ℝ) - 4 * r ^ 2)
          ((weakBckwdsDevSlabRows h L hξ hD (κ₀ k)).T + (p.time : ℝ)),
        ∀ z ∈ riemannianBallOf ((X (L.subsequence (ξ (κ₀ k)))).data.S.base.metric
            ((weakBckwdsDevSlabRows h L hξ hD (κ₀ k)).T + (p.time : ℝ) - 4 * r ^ 2))
            (Dg.map k p) (2 * r),
          c₀ ≤ (X (L.subsequence (ξ (κ₀ k)))).kernel (X (L.subsequence (ξ (κ₀ k)))).data.basepoint
            (X (L.subsequence (ξ (κ₀ k)))).time z s

/-- **(MV-cyl) over (MV-cyl-curv), (MV-cyl-vol) and (MV-cyl-ker).** Take
`r = min (min r₁ r₂) (min r₃ (1/2))`, so `4r² ≤ 1`, and `V`, `c₀` of the children at `r`. -/
theorem weakBckwdsDevSlabStarMeanValueCylinder_of_children
    (hCurv : WeakBckwdsDevSlabStarCylinderCurvatureStatement.{u} E)
    (hVol : WeakBckwdsDevSlabStarCylinderVolumeStatement.{u} E)
    (hKer : WeakBckwdsDevSlabStarCylinderKernelStatement.{u} E) :
    WeakBckwdsDevSlabStarMeanValueCylinderStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim aw M hlt hSet hI hIn
    hcompat Dg p hp hpt
  obtain ⟨r₁, hr₁, hc⟩ := hCurv n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim aw M
    hlt hSet hI hIn hcompat Dg p hp hpt
  obtain ⟨r₂, hr₂, hv⟩ := hVol n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim aw M
    hlt hSet hI hIn hcompat Dg p hp hpt
  obtain ⟨r₃, hr₃, hk⟩ := hKer n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim aw M
    hlt hSet hI hIn hcompat Dg p hp hpt
  set r := min (min r₁ r₂) (min r₃ (1 / 2)) with hrdef
  have hr : 0 < r := lt_min (lt_min hr₁ hr₂) (lt_min hr₃ one_half_pos)
  have hrh : r ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨V, hV, hvr⟩ := hv r ⟨hr, (min_le_left _ _).trans (min_le_right _ _)⟩
  obtain ⟨c₀, hc₀, hkr⟩ := hk r ⟨hr, (min_le_right _ _).trans (min_le_left _ _)⟩
  have hr2 : r ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hr.le hrh 2
  refine ⟨r, V, c₀, by linarith, ?_⟩
  filter_upwards [hc r ⟨hr, (min_le_left _ _).trans (min_le_left _ _)⟩, hvr, hkr]
    with k hck hvk hkk
  exact ⟨hr, hV, hc₀, hck, hvk, hkk⟩

/-! ## (GR-ball) over two fixed-scale children -/

variable (E) in
/-- **(GR-ball-curv) Curvature and its derivative on balls around the images of a chart ball**
(limit-row; Bamler II Theorem 9.31). Binders of (GR-ball) without the component `a`: there is
`ρ₁ > 0` such that eventually, for `v ∈ B̄(e x, r)`, `s, s' ∈ [t₀ - ρ₁², t₀]` and
`w ∈ B̄_{g(s')}(Fₖ(v), ρ₁)`, `|Rm|_{g(s)}(w) ≤ ρ₁⁻²` and `|∇Rm|_{g(s)}(w) ≤ ρ₁⁻³`, where
`t₀ = Tₖ + s∞` and `Fₖ = Φₖ ∘ c(·, s∞) ∘ e⁻¹`.

*Why true.* `K = c(e⁻¹(B̄(e x, r)), s∞)` is a compact subset of `ℛ*`. `radius_lower` on `K` gives
`|Rm| ≤ r₀⁻²` on `P(Φₖ(q), t₀; r₀)`, `q ∈ K`, eventually; Shi's local derivative estimate (or the
`C^∞` convergence `joint_metric`) gives `|∇Rm| ≤ C r₀⁻³` on `P(Φₖ(q), t₀; r₀/2)`; for
`ρ₁ = r₀ / C'(n)` the uniform equivalence of the metrics on `[t₀ - r₀², t₀]` puts every ball
`B̄_{g(s')}(Φₖ(q), ρ₁)` inside `B_{g(t₀)}(Φₖ(q), r₀/2)`. Size: 100–200. -/
def WeakBckwdsDevSlabChartCurvatureBallStatement : Prop :=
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
    ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ᶠ k in atTop,
      ∀ v ∈ Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin c.dim)) x x) r,
      ∀ s ∈ Icc ((weakBckwdsDevSlabRows h L hξ hD (κ₀ k)).T + slim - ρ₁ ^ 2)
        ((weakBckwdsDevSlabRows h L hξ hD (κ₀ k)).T + slim),
      ∀ s' ∈ Icc ((weakBckwdsDevSlabRows h L hξ hD (κ₀ k)).T + slim - ρ₁ ^ 2)
        ((weakBckwdsDevSlabRows h L hξ hD (κ₀ k)).T + slim),
      ∀ w ∈ riemannianClosedBallOf ((X (L.subsequence (ξ (κ₀ k)))).data.S.base.metric s')
          (Dg.map k (c.toSpaceTime ((chartAt (EuclideanSpace ℝ (Fin c.dim)) x).symm v,
            ⟨slim, hslim⟩))) ρ₁,
        curvDerivNorm 0 ((X (L.subsequence (ξ (κ₀ k)))).data.S.base.metric s) w ≤ (ρ₁ ^ 2)⁻¹ ∧
        curvDerivNorm 1 ((X (L.subsequence (ξ (κ₀ k)))).data.S.base.metric s) w ≤ (ρ₁ ^ 3)⁻¹

variable (E) in
/-- **(GR-ball-sup) Sup bound for `yₐ` on balls around the images of a chart ball** (limit-row).
Binders of (GR-ball): there are `ρ₂ > 0` and `A` such that eventually, for `v ∈ B̄(e x, r)`,
`s, s' ∈ [t₀ - ρ₂², t₀]` and `w ∈ B̄_{g(s')}(Fₖ(v), ρ₂)`, `|yₐ(w, s)| ≤ A`.

*Why true.* (MV-gen) `heatKernelLocalMeanValue` on mean value cylinders around the points of a
compact parabolic neighbourhood of `K = c(e⁻¹(B̄(e x, r)), s∞)` in `ℛ*` (uniform constants by
compactness, as in (MV-cyl)), over the (pt-L²) bound `weakBckwdsRowSplitL2Bound`; the balls
`B̄_{g(s')}(Fₖ(v), ρ₂)` lie in the image of that neighbourhood for `ρ₂` small. Size: 150–250. -/
def WeakBckwdsDevSlabChartSupBallStatement : Prop :=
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
    ∃ ρ₂ A : ℝ, 0 < ρ₂ ∧ ∀ᶠ k in atTop,
      ∀ v ∈ Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin c.dim)) x x) r,
      ∀ s ∈ Icc ((weakBckwdsDevSlabRows h L hξ hD (κ₀ k)).T + slim - ρ₂ ^ 2)
        ((weakBckwdsDevSlabRows h L hξ hD (κ₀ k)).T + slim),
      ∀ s' ∈ Icc ((weakBckwdsDevSlabRows h L hξ hD (κ₀ k)).T + slim - ρ₂ ^ 2)
        ((weakBckwdsDevSlabRows h L hξ hD (κ₀ k)).T + slim),
      ∀ w ∈ riemannianClosedBallOf ((X (L.subsequence (ξ (κ₀ k)))).data.S.base.metric s')
          (Dg.map k (c.toSpaceTime ((chartAt (EuclideanSpace ℝ (Fin c.dim)) x).symm v,
            ⟨slim, hslim⟩))) ρ₂,
        |y (L.subsequence (ξ (κ₀ k))) a s w| ≤ A

/-- **(GR-ball) over (GR-ball-curv) and (GR-ball-sup).** Take `ρ = min (min ρ₁ ρ₂) 1`; the
windows and balls shrink, and `ρ₁⁻² ≤ ρ⁻²`, `ρ₁⁻³ ≤ ρ⁻³`. -/
theorem weakBckwdsDevSlabChartGradientBall_of_children
    (hCurv : WeakBckwdsDevSlabChartCurvatureBallStatement.{u} E)
    (hSup : WeakBckwdsDevSlabChartSupBallStatement.{u} E) :
    WeakBckwdsDevSlabChartGradientBallStatement.{u} E := by
  intro _ n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim c slim hslim hslI aw M haw
    hlt hSet hI hIn hcompat Dg a x r hsub
  obtain ⟨ρ₁, hρ₁, hc⟩ := hCurv n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim c slim
    hslim hslI aw M haw hlt hSet hI hIn hcompat Dg x r hsub
  obtain ⟨ρ₂, A, hρ₂, hs⟩ := hSup n hn h2 Y X D ε y U ψ h t ht L hLm ξ hξ hD κ₀ Rl Cr hlim c slim
    hslim hslI aw M haw hlt hSet hI hIn hcompat Dg a x r hsub
  set ρ := min (min ρ₁ ρ₂) 1 with hρdef
  have hρ : 0 < ρ := lt_min (lt_min hρ₁ hρ₂) one_pos
  have hρ1 : ρ ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hq1 : ρ ^ 2 ≤ ρ₁ ^ 2 := pow_le_pow_left₀ hρ.le hρ1 2
  have hq2 : ρ ^ 2 ≤ ρ₂ ^ 2 := pow_le_pow_left₀ hρ.le hρ2 2
  refine ⟨ρ, A, hρ, pow_le_one₀ hρ.le (min_le_right _ _), ?_⟩
  filter_upwards [hc, hs] with k hck hsk v hv s hs' s' hs'' w hw
  obtain ⟨hR, hdR⟩ := hck v hv s ⟨by linarith [hs'.1], hs'.2⟩ s' ⟨by linarith [hs''.1], hs''.2⟩
    w (riemannianClosedBallOf_mono _ _ hρ1 hw)
  refine ⟨hR.trans (inv_anti₀ (by positivity) hq1),
    hdR.trans (inv_anti₀ (by positivity) (pow_le_pow_left₀ hρ.le hρ1 3)),
    hsk v hv s ⟨by linarith [hs'.1], hs'.2⟩ s' ⟨by linarith [hs''.1], hs''.2⟩ w
      (riemannianClosedBallOf_mono _ _ hρ2 hw)⟩

/-- **(Q2a-bd) over the two remaining limit-row leaves** (MV-cyl) and (GR-ball): the generic
leaves (MV-gen) `heatKernelLocalMeanValue`, (GR-gen) `heatLocalGradient`, (GR-chain)
`chartGradientChainBound` and (GR-metric) `weakBckwdsDevSlabChartPullbackBound` are proved. -/
theorem weakBckwdsDevSlabChartSplitReadBound_of_row_leaves
    (hCyl : WeakBckwdsDevSlabStarMeanValueCylinderStatement.{u} E)
    (hBall : WeakBckwdsDevSlabChartGradientBallStatement.{u} E) :
    WeakBckwdsDevSlabChartSplitReadBoundStatement.{u} E :=
  weakBckwdsDevSlabChartSplitReadBound_of_parabolic_leaves heatKernelLocalMeanValue hCyl
    heatLocalGradient chartGradientChainBound hBall weakBckwdsDevSlabChartPullbackBound

/-- **(Q2a-bd) over the five fixed-point / fixed-scale row children** (MV-cyl-curv),
(MV-cyl-vol), (MV-cyl-ker), (GR-ball-curv) and (GR-ball-sup). -/
theorem weakBckwdsDevSlabChartSplitReadBound_of_row_children
    (hCCurv : WeakBckwdsDevSlabStarCylinderCurvatureStatement.{u} E)
    (hCVol : WeakBckwdsDevSlabStarCylinderVolumeStatement.{u} E)
    (hCKer : WeakBckwdsDevSlabStarCylinderKernelStatement.{u} E)
    (hBCurv : WeakBckwdsDevSlabChartCurvatureBallStatement.{u} E)
    (hBSup : WeakBckwdsDevSlabChartSupBallStatement.{u} E) :
    WeakBckwdsDevSlabChartSplitReadBoundStatement.{u} E :=
  weakBckwdsDevSlabChartSplitReadBound_of_row_leaves
    (weakBckwdsDevSlabStarMeanValueCylinder_of_children hCCurv hCVol hCKer)
    (weakBckwdsDevSlabChartGradientBall_of_children hBCurv hBSup)

end RicciFlow.Bamler.Structure
