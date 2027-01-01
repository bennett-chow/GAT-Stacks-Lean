/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevPseudolocalFlatBallProof
import RicciFlow.Bamler.Structure.WideSlabChartRecentreProof

/-! # (SC-P): the children (P1) and (P2), proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7278–7283. Proves the two frozen children of `WeakBckwdsDevPseudolocalFlatBallProof.lean`
and hence (SC-P) `WeakBckwdsDevPseudolocalFlatBallStatement`.

* **(P1)** `weakBckwdsDevChartPointInitialGeometry`: the chart `Ψ u = Φ (v + u)` on `B(0, 3r)`
  (`wideSlabRecentredChart`, same differential) is controlled with the same constant, and the
  scalar bound `R ≥ -1/r²` at `Φ (u + v)` is `ricciFlowPointwiseMetricDrift` on the degenerate
  slab `[s, s]` at `λ = 1/r²`; `initialGeometryOfControlledChart` concludes.
* **(P2)** `weakBckwdsDevLaterChartBallCapture`: at every `s' ∈ [T - 131, T]` the pulled-back
  metric is `≥ (1/2)² δ` on `B̄(0, 2ρ)` (for `s' ≤ t₀` from `(1 - κ)² ≥ 1/4`; for `s' > t₀` from
  `ricciFlowPointwiseMetricDrift` on `[t₀, s']` at `λ = 1/4` and `(3/4)³ ≥ 1/4`), and
  `riemannianBallOf_subset_image_ball_of_buffered` (`λ = 1/2`, `L = 2ρ`) captures `B_{s'}(z, ρ)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Geometry.ModelChange
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## (P1) -/

/-- **Child (P1), proved.** `η₁ = min η κ`, `η` from `initialGeometryOfControlledChart` at `δ`,
`κ` from `ricciFlowPointwiseMetricDrift` at `λ = 1/r²` (used on the slab `[s, s]`). -/
theorem weakBckwdsDevChartPointInitialGeometry :
    WeakBckwdsDevChartPointInitialGeometryStatement.{u} E := by
  intro hn δ hδ r hr
  obtain ⟨η, hη, hη2, hconv⟩ := initialGeometryOfControlledChart (E := E) hn δ hδ
  obtain ⟨κ, hκ, hdrift⟩ := ricciFlowPointwiseMetricDrift (E := E) (1 / r ^ 2) (by positivity)
  have hm0 : 0 < min η κ := lt_min hη hκ
  have hmη : min η κ ≤ η := min_le_left _ _
  have hmκ : min η κ ≤ κ := min_le_right _ _
  refine ⟨min η κ, hm0, hmη.trans hη2, ?_⟩
  intro X s R₀ hs Φ hsrc hctl hRm v hv
  have hsub : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (3 * r),
      x + v ∈ Φ.source := by
    intro x hx
    rw [hsrc, mem_ball_zero_iff]
    rw [mem_ball_zero_iff] at hx
    calc ‖x + v‖ ≤ ‖x‖ + ‖v‖ := norm_add_le _ _
      _ < R₀ := by linarith
  have hsrc' := wideSlabRecentredChart_source Φ v _ Metric.isOpen_ball hsub
  have hctlη : WideSlabChartControlled X s η Φ := hctl.mono hm0.le hmη (by linarith)
  have hreg : Icc s s ⊆ X.domain.regular := by
    rw [Icc_self]
    exact singleton_subset_iff.mpr hs
  refine hconv X s r hr (Φ v) (wideSlabRecentredChart Φ v _ Metric.isOpen_ball) hsrc'
    (by rw [wideSlabRecentredChart_apply, zero_add]) (fun x hx w => ?_) (fun x hx => ?_)
  · rw [hsrc'] at hx
    rw [wideSlabRecentredChart_mfderiv Φ v _ Metric.isOpen_ball (hsub x hx)]
    exact hctlη (x + v) (hsub x hx) w
  · rw [hsrc'] at hx
    have hq : x + v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) R₀ := by
      rw [← hsrc]
      exact hsub x hx
    have h := (hdrift X s s le_rfl (by simp) hreg (Φ (x + v)) (fun s' hs' => by
      rw [Icc_self, mem_singleton_iff] at hs'
      subst hs'
      exact (hRm (x + v) hq).trans hmκ)).2
    rw [wideSlabRecentredChart_apply]
    exact h

/-! ## (P2) -/

/-- **Child (P2), proved.** `κ = min (1/4) κ_d`, `κ_d` from `ricciFlowPointwiseMetricDrift` at
`λ = 1/4`; the buffered lemma at `λ = 1/2`, `L = 2ρ`. -/
theorem weakBckwdsDevLaterChartBallCapture :
    WeakBckwdsDevLaterChartBallCaptureStatement.{u} E := by
  intro ρ hρ
  obtain ⟨κd, hκd, hdrift⟩ := ricciFlowPointwiseMetricDrift (E := E) (1 / 4) (by norm_num)
  have hm0 : 0 < min (1 / 4 : ℝ) κd := lt_min (by norm_num) hκd
  have hm4 : min (1 / 4 : ℝ) κd ≤ 1 / 4 := min_le_left _ _
  have hmd : min (1 / 4 : ℝ) κd ≤ κd := min_le_right _ _
  refine ⟨min (1 / 4) κd, hm0, by linarith, ?_⟩
  intro X hreg t₀ ht₀ z R₀ Φ hsrc hR₀ h0 hctl hRm s' hs' w hw
  have h2ρ : (0 : ℝ) ≤ 2 * ρ := by positivity
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (2 * ρ) ⊆
      Metric.ball 0 (4 * ρ) := Metric.closedBall_subset_ball (by linarith)
  have hsubS : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (2 * ρ) ⊆
      Φ.source := by
    rw [hsrc]
    exact hsub.trans (Metric.ball_subset_ball hR₀)
  have hcpt : IsCompact (riemannianClosedBallOf
      (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) 0 (2 * ρ)) := by
    rw [riemannianClosedBallOf_euclideanMetric' _ h2ρ]
    exact isCompact_closedBall _ _
  have hsrc' : riemannianClosedBallOf
      (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) 0 (2 * ρ) ⊆ Φ.source := by
    rw [riemannianClosedBallOf_euclideanMetric' _ h2ρ]
    exact hsubS
  -- the pulled-back time-`s'` metric is at least `(1/2)²` times the Euclidean one on `B̄(0, 2ρ)`
  have hquarter : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (2 * ρ), ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      (1 - 1 / 2 : ℝ) ^ 2 * ‖v‖ ^ 2 ≤
        (modelChangedMetric (X.data.S.base.metric s')).inner (Φ x)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            (𝓡 (Module.finrank ℝ E)) Φ x v)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            (𝓡 (Module.finrank ℝ E)) Φ x v) := by
    intro x hx v
    have hv0 : 0 ≤ ‖v‖ ^ 2 := by positivity
    have hm1 : (1 - 1 / 2 : ℝ) ^ 2 ≤ (1 - min (1 / 4) κd) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 2
    rcases le_or_gt s' t₀ with hst | hst
    · have h := ((hctl s' ⟨hs'.1, hst⟩) x (hsubS hx) v).1
      exact (mul_le_mul_of_nonneg_right hm1 hv0).trans h
    · have hab : t₀ ≤ s' := hst.le
      have hba : s' - t₀ ≤ 2 := by linarith [ht₀.1, hs'.2]
      have hreg' : Icc t₀ s' ⊆ X.domain.regular := fun σ hσ =>
        hreg ⟨by linarith [hσ.1, ht₀.1], by linarith [hσ.2, hs'.2]⟩
      have hd := (hdrift X t₀ s' hab hba hreg' (Φ x) (fun σ hσ =>
        (hRm σ ⟨hσ.1, hσ.2.trans hs'.2⟩ x (hsub hx)).trans hmd)).1
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
          (𝓡 (Module.finrank ℝ E)) Φ x v)
      have hb : t₀ ∈ Icc (X.time - 131) t₀ := ⟨by linarith [ht₀.1], le_rfl⟩
      have h := ((hctl t₀ hb) x (hsubS hx) v).1
      have hm2 : (1 - 1 / 2 : ℝ) ^ 2 ≤ (1 - 1 / 4) * (1 - min (1 / 4) κd) ^ 2 := by
        have : (3 / 4 : ℝ) ^ 2 ≤ (1 - min (1 / 4) κd) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) (by linarith) 2
        nlinarith
      calc (1 - 1 / 2 : ℝ) ^ 2 * ‖v‖ ^ 2
          ≤ (1 - 1 / 4) * ((1 - min (1 / 4) κd) ^ 2 * ‖v‖ ^ 2) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hm2 hv0
        _ ≤ (1 - 1 / 4) * (modelChangedMetric (X.data.S.base.metric t₀)).inner (Φ x)
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
                (𝓡 (Module.finrank ℝ E)) Φ x v)
              (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
                (𝓡 (Module.finrank ℝ E)) Φ x v) :=
            mul_le_mul_of_nonneg_left h (by norm_num)
        _ ≤ _ := hd.1
  have hlower : ∀ x ∈ riemannianClosedBallOf
      (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) 0 (2 * ρ),
      ∀ v : TangentSpace (𝓡 (Module.finrank ℝ E)) x,
      (1 - 1 / 2 : ℝ) ^ 2 * (DifferentialGeometry.euclideanMetric
          (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).inner x v v ≤
        (modelChangedMetric (X.data.S.base.metric s')).inner (Φ x)
          (mfderiv (𝓡 (Module.finrank ℝ E)) (𝓡 (Module.finrank ℝ E)) Φ x v)
          (mfderiv (𝓡 (Module.finrank ℝ E)) (𝓡 (Module.finrank ℝ E)) Φ x v) := by
    intro x hx v
    have hv : (DifferentialGeometry.euclideanMetric
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).inner x v v =
        @norm (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) _ v ^ 2 :=
      real_inner_self_eq_norm_sq (show EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) from v)
    rw [hv]
    rw [riemannianClosedBallOf_euclideanMetric' _ h2ρ] at hx
    exact hquarter x hx v
  have hb := DifferentialGeometry.riemannianBallOf_subset_image_ball_of_buffered
    (DifferentialGeometry.euclideanMetric (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (modelChangedMetric (X.data.S.base.metric s')) Φ 0 (L := 2 * ρ) (lam := 1 / 2)
    (by norm_num) hcpt hsrc' hlower
  have hfin : riemannianEDistOf (X.data.S.base.metric s') z w ≠ ⊤ :=
    DifferentialGeometry.riemannianEDistOf_ne_top _ _ _
  have hw' : (w : ModelChanged E X.data.M) ∈ riemannianBallOf
      (modelChangedMetric (X.data.S.base.metric s')) (Φ 0) ((1 - 1 / 2) * (2 * ρ)) := by
    rw [h0]
    have hed := modelChangedMetric_edist (X.data.S.base.metric s')
      (z : ModelChanged E X.data.M) (w : ModelChanged E X.data.M)
    have hlt : riemannianEDistOf (X.data.S.base.metric s') z w <
        ENNReal.ofReal ((1 - 1 / 2) * (2 * ρ)) := by
      rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      have : (1 - 1 / 2 : ℝ) * (2 * ρ) = ρ := by ring
      rw [this]
      exact hw
    exact hed.trans_lt hlt
  obtain ⟨x, hx, hxw⟩ := hb hw'
  rw [riemannianBallOf_euclideanMetric] at hx
  exact ⟨x, hx, hxw⟩

/-! ## (SC-P) -/

/-- **(SC-P) `WeakBckwdsDevPseudolocalFlatBallStatement`, proved** from (P1) and (P2). -/
theorem weakBckwdsDevPseudolocalFlatBall :
    WeakBckwdsDevPseudolocalFlatBallStatement.{u} E :=
  weakBckwdsDevPseudolocalFlatBall_of_children weakBckwdsDevChartPointInitialGeometry
    weakBckwdsDevLaterChartBallCapture

end RicciFlow.Bamler.Structure
