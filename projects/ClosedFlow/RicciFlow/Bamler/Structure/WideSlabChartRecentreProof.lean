/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevWideSlabCentreFlatSplit

/-! # (RC): re-centring a controlled chart

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7262–7268 (moving the flat chart
from the worldline point `z'∞` to the `H_n`-centre). Proves the frozen child
`WideSlabChartRecentreStatement` of `WeakBckwdsDevWideSlabCentreFlatSplit.lean`.

* `wideSlabTranslatePD`, `wideSlabRecentredChart`: the translation `x ↦ x + w` of a normed
  space as a global partial diffeomorphism, and a chart `Φ` precomposed with it and restricted
  to an open set `U`; its source is `U` when `U + w ⊆ Φ.source`, and its differential at `x` is
  the differential of `Φ` at `x + w`.
* `wideSlabChartRecentre`: the lower bound `(1 - η)² ≤ Φ^* g_{T-τ₀}` on `B̄(0, 2K + 1)` puts
  the `g_{T-τ₀}`-ball of radius `(1 - η)(2K + 1) > K` about `z = Φ 0` inside
  `Φ (B(0, 2K + 1))` (`riemannianBallOf_subset_image_ball_of_buffered`), so `c = Φ w` with
  `‖w‖ < 2K + 1`, and `Φ' x = Φ (x + w)` on `B(0, 3r)` has the same bounds for every `τ ∈ S`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-! ## Translated charts (generic) -/

section Generic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F' H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- The translation `x ↦ x + w` of a normed space as a global partial diffeomorphism. -/
def wideSlabTranslatePD (w : F) : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) F F ∞ where
  toFun x := x + w
  invFun x := x - w
  source := univ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := mem_univ _
  left_inv' x _ := add_sub_cancel_right x w
  right_inv' x _ := sub_add_cancel x w
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
  contMDiffOn_invFun := (contDiff_id.sub contDiff_const).contMDiff.contMDiffOn

/-- A chart `Φ` precomposed with the translation by `w` and restricted to the open set `U`. -/
def wideSlabRecentredChart (Φ : PartialDiffeomorph 𝓘(ℝ, F) I F N ∞) (w : F) (U : Set F)
    (hU : IsOpen U) : PartialDiffeomorph 𝓘(ℝ, F) I F N ∞ :=
  DifferentialGeometry.Topology.PartialDiffeomorph.restrict
    ((wideSlabTranslatePD w).trans Φ) U hU

theorem wideSlabRecentredChart_apply (Φ : PartialDiffeomorph 𝓘(ℝ, F) I F N ∞) (w : F)
    (U : Set F) (hU : IsOpen U) (x : F) :
    wideSlabRecentredChart Φ w U hU x = Φ (x + w) := rfl

theorem wideSlabRecentredChart_source (Φ : PartialDiffeomorph 𝓘(ℝ, F) I F N ∞) (w : F)
    (U : Set F) (hU : IsOpen U) (hUw : ∀ x ∈ U, x + w ∈ Φ.source) :
    (wideSlabRecentredChart Φ w U hU).source = U := by
  ext x
  change ((x ∈ (univ : Set F) ∧ x + w ∈ Φ.source) ∧ x ∈ U) ↔ x ∈ U
  exact ⟨fun h => h.2, fun h => ⟨⟨mem_univ _, hUw x h⟩, h⟩⟩

theorem wideSlabRecentredChart_mfderiv (Φ : PartialDiffeomorph 𝓘(ℝ, F) I F N ∞) (w : F)
    (U : Set F) (hU : IsOpen U) {x : F} (hx : x + w ∈ Φ.source) :
    mfderiv 𝓘(ℝ, F) I (wideSlabRecentredChart Φ w U hU) x = mfderiv 𝓘(ℝ, F) I Φ (x + w) := by
  have hfun : (wideSlabRecentredChart Φ w U hU : F → N) = (Φ : F → N) ∘ fun y => y + w := rfl
  have hΦ : MDifferentiableAt 𝓘(ℝ, F) I Φ (x + w) := Φ.mdifferentiableAt (by decide) hx
  have hT : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) (fun y : F => y + w) x :=
    ((differentiable_id.add_const w) x).mdifferentiableAt
  have hT' : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) (fun y : F => y + w) x = ContinuousLinearMap.id ℝ F :=
    ((hasFDerivAt_add_const_iff (f := fun y : F => y) w).2 (hasFDerivAt_id x)).hasMFDerivAt.mfderiv
  rw [hfun, mfderiv_comp x hΦ hT, hT']
  rfl

end Generic

/-! ## (RC) -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(RC) re-centring a controlled chart.** -/
theorem wideSlabChartRecentre : WideSlabChartRecentreStatement.{u} E := by
  intro X S τ₀ hτ₀ η K r ρ hη hη2 hr hρ z c Φ hsrc h0 hΦ hzc
  obtain ⟨w, hw, hwc⟩ : ∃ w ∈ Metric.ball
      (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (2 * K + 1),
      Φ w = (c : ModelChanged E X.data.M) := by
    have hK0 : 0 ≤ K := le_trans ENNReal.toReal_nonneg hzc
    have hL : (0 : ℝ) ≤ 2 * K + 1 := by linarith
    have hcpt : IsCompact (riemannianClosedBallOf
        (DifferentialGeometry.euclideanMetric
          (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) 0 (2 * K + 1)) := by
      rw [riemannianClosedBallOf_euclideanMetric' _ hL]
      exact isCompact_closedBall _ _
    have hsrcL : riemannianClosedBallOf
        (DifferentialGeometry.euclideanMetric
          (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) 0 (2 * K + 1) ⊆ Φ.source := by
      rw [riemannianClosedBallOf_euclideanMetric' _ hL, hsrc]
      exact Metric.closedBall_subset_ball (by linarith)
    have hlower : ∀ y ∈ riemannianClosedBallOf
        (DifferentialGeometry.euclideanMetric
          (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) 0 (2 * K + 1),
        ∀ v : TangentSpace (𝓡 (Module.finrank ℝ E)) y,
        (1 - η) ^ 2 * (DifferentialGeometry.euclideanMetric
            (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).inner y v v ≤
          (modelChangedMetric (X.data.S.base.metric (X.time - τ₀))).inner (Φ y)
            (mfderiv (𝓡 (Module.finrank ℝ E)) (𝓡 (Module.finrank ℝ E)) Φ y v)
            (mfderiv (𝓡 (Module.finrank ℝ E)) (𝓡 (Module.finrank ℝ E)) Φ y v) := by
      intro y hy v
      have h := ((hΦ τ₀ hτ₀).1 y (hsrcL hy) v).1
      have hv : (DifferentialGeometry.euclideanMetric
          (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).inner y v v =
          @norm (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) _ v ^ 2 :=
        real_inner_self_eq_norm_sq (show EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) from v)
      rw [hv]
      exact h
    have hb := DifferentialGeometry.riemannianBallOf_subset_image_ball_of_buffered
      (DifferentialGeometry.euclideanMetric (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
      (modelChangedMetric (X.data.S.base.metric (X.time - τ₀))) Φ 0 (L := 2 * K + 1) (lam := η)
      (by linarith) hcpt hsrcL
      hlower
    have hfin : riemannianEDistOf (X.data.S.base.metric (X.time - τ₀)) z c ≠ ⊤ :=
      DifferentialGeometry.riemannianEDistOf_ne_top _ _ _
    have hpos : 0 < (1 - η) * (2 * K + 1) := by
      have : 0 < 1 - η := by linarith
      positivity
    have hKlt : K < (1 - η) * (2 * K + 1) := by
      nlinarith [mul_nonneg hK0 (show (0 : ℝ) ≤ 1 - 2 * η by linarith)]
    have hc : (c : ModelChanged E X.data.M) ∈ riemannianBallOf
        (modelChangedMetric (X.data.S.base.metric (X.time - τ₀))) (Φ 0)
        ((1 - η) * (2 * K + 1)) := by
      rw [h0]
      have hed := modelChangedMetric_edist (X.data.S.base.metric (X.time - τ₀))
        (z : ModelChanged E X.data.M) (c : ModelChanged E X.data.M)
      have hlt : riemannianEDistOf (X.data.S.base.metric (X.time - τ₀)) z c <
          ENNReal.ofReal ((1 - η) * (2 * K + 1)) := by
        rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff hpos]
        exact lt_of_le_of_lt hzc hKlt
      exact hed.trans_lt hlt
    obtain ⟨w, hw, hwc⟩ := hb hc
    rw [riemannianBallOf_euclideanMetric] at hw
    exact ⟨w, hw, hwc⟩
  have hsub : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (3 * r),
      x + w ∈ Φ.source := by
    intro x hx
    rw [hsrc, mem_ball_zero_iff]
    rw [mem_ball_zero_iff] at hx hw
    calc ‖x + w‖ ≤ ‖x‖ + ‖w‖ := norm_add_le _ _
      _ < ρ := by linarith
  have hsrc' := wideSlabRecentredChart_source Φ w _ Metric.isOpen_ball hsub
  refine ⟨wideSlabRecentredChart Φ w _ Metric.isOpen_ball, hsrc', ?_, ?_⟩
  · rw [wideSlabRecentredChart_apply, zero_add, hwc]
  · intro τ hτ
    obtain ⟨hctl, hscal⟩ := hΦ τ hτ
    refine ⟨fun x hx v => ?_, fun x hx => ?_⟩
    · rw [hsrc'] at hx
      rw [wideSlabRecentredChart_mfderiv Φ w _ Metric.isOpen_ball (hsub x hx)]
      exact hctl (x + w) (hsub x hx) v
    · rw [hsrc'] at hx
      exact hscal (x + w) (hsub x hx)

/-- **(F) over (WC) alone**: (RC) is now proved. -/
theorem weakBckwdsDevWideSlabCentreFlat_of_worldlineChart
    (hWC : WeakBckwdsDevWideSlabWorldlineChartStatement.{u} E) :
    WeakBckwdsDevWideSlabCentreFlatStatement.{u} E :=
  weakBckwdsDevWideSlabCentreFlat_of_children hWC wideSlabChartRecentre

end RicciFlow.Bamler.Structure
