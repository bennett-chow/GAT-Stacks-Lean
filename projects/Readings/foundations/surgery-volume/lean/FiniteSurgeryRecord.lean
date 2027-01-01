/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors (Codex-assisted)

Save this file beside lakefile.toml in DifferentialGeometry revision
bafefb7ce5ce7e40417641d67e6e95727b7bba1f and run: lake lean FiniteSurgeryRecord.lean
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryEventVolumeBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MetricCutCapVolumeDebit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalVolume

open Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
open scoped ENNReal

namespace RicciFlow.Book.SurgeryRecord

universe u

private local instance (P : OrientedThreeStage.{u}) : MeasurableSpace P.Carrier := borel P.Carrier
private local instance (P : OrientedThreeStage.{u}) : BorelSpace P.Carrier := ⟨rfl⟩
private local instance {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
    MeasurableSpace G.terminalRegularOpen := borel G.terminalRegularOpen
private local instance {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
    BorelSpace G.terminalRegularOpen := ⟨rfl⟩
private local instance {P : OrientedThreeStage.{u}} {a s : ℝ} (G : P.IncomingSlab a s) :
    SigmaCompactSpace G.terminalRegularOpen :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ThreeModel
      G.terminalRegularOpen.isOpen)

#check MetricCutCapEvent.exists_compact_volume_debit_of_finiteFullPreparedMetric
#check OrientedThreeStage.IncomingSlab.TerminalLimitMetric.tendsto_riemannianVolumeMeasure_compact
#check ObservedHistory.exp_mul_volume_add_sum_debit_le_initial_volume

-- BEGIN READER cube_of_radius
/-- A curvature scale h⁻² gives the volume scale h³. -/
theorem cube_of_radius (h : ℝ) (hh : 0 < h) :
    ((h ^ 2)⁻¹) ^ (-3 / 2 : ℝ) = h ^ 3 := by
  have hscale : (h ^ 2)⁻¹ = h ^ (-2 : ℝ) := by
    rw [Real.rpow_neg hh.le]
    norm_num
  rw [hscale, ← Real.rpow_mul hh.le]
  norm_num
-- END READER cube_of_radius

-- BEGIN READER uniform_finite_event_bound
/-- Choose the bound before the particular finite observation. It applies to
every finite initial segment with the stated scalar and terminal volume bounds. -/
theorem uniform_finite_event_bound (c₀ : ℕ) (V₀ K T hmin : ℝ)
    (hK : 0 ≤ K) (hhmin : 0 < hmin) :
    ∃ N : ℕ, ∀ (H : ObservedHistory.{u}) (h : Fin H.eventCount → ℝ),
      (∀ i, hmin ≤ h i) → H.horizon ≤ T →
      Nat.card (ConnectedComponents (H.stage 0).Carrier) ≤ c₀ →
      (riemannianVolumeMeasure ThreeModel (H.stage 0).Carrier
        (H.initialMetric 0) univ).toReal ≤ V₀ →
      (∀ i : Fin H.eventCount, ∀ t ∈ Ico (H.time i.castSucc) (H.time i.succ),
        ∀ x : (H.stage i.castSucc).Carrier,
        -K ≤ metricScalarAt ((H.event i).incoming.flow.base.metric t) x) →
      (∀ i : Fin H.eventCount, ∃ F : Set (H.event i).incoming.terminalRegularOpen,
        IsCompact F ∧
        riemannianVolumeMeasure ThreeModel (H.stage i.succ).Carrier (H.event i).outputMetric univ +
          ENNReal.ofReal ((Nat.card (H.event i).transition.trace.tubes.Index : ℝ) * ((h i ^ 2)⁻¹) ^ (-3 / 2 : ℝ)) ≤
        riemannianVolumeMeasure ThreeModel (H.event i).incoming.terminalRegularOpen
          (H.event i).terminal.metric F) →
      H.eventCount ≤ N := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((c₀ : ℝ) + 2 * (Real.exp (K * T) * V₀ / hmin ^ 3))
  refine ⟨N, ?_⟩
  intro H h hscale hT hcomp hvol hscalar hcap
  have hc : (Nat.card (ConnectedComponents (H.stage 0).Carrier) : ℝ) ≤ c₀ := by
    exact_mod_cast hcomp
  have hv : 0 < hmin ^ 3 := pow_pos hhmin _
  have hb := H.eventCount_le_card_initial_add_volume_bound hv hK hT hscalar (by
    intro i
    obtain ⟨F, hF, hvolF⟩ := hcap i
    refine ⟨F, hF, le_trans ?_ hvolF⟩
    apply add_le_add_right
    apply ENNReal.ofReal_le_ofReal
    rw [cube_of_radius _ (hhmin.trans_le (hscale i))]
    gcongr
    exact hscale i)
  have hbound : (H.eventCount : ℝ) ≤ N := by
    refine hb.trans (le_trans ?_ hN)
    gcongr
  exact_mod_cast hbound
-- END READER uniform_finite_event_bound

end RicciFlow.Book.SurgeryRecord
