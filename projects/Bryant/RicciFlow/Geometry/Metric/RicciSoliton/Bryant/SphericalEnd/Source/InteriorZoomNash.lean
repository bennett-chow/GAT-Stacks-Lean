/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorZoomCorrespondence

/-! # The entropy bound and limit belong to the measured compact Ricci slabs -/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact nonzero
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (E : InteriorTangentSequence B t Q)

/-- Dilation preserves pointed Nash entropy for all pairs of actual times, at every pole. -/
theorem slab_nash_eq (i : ℕ) {v w : ℝ} (hv : v ∈ E.window i) (hw : w ∈ E.window i)
    (hvw : v < w) (x : S.Space) :
    pointedNashEntropy (E.slabSolution i).base.metric (E.zoomKernel i) v w x =
      pointedNashEntropy (B.originalSolution (E.index i)).base.metric
        (B.normalizedKernel (E.index i))
        (t+v/(E.scale i : ℝ)^2) (t+w/(E.scale i : ℝ)^2) x := by
  let a := (E.scale i : ℝ)^2
  have ha : 0 < a := sq_pos_of_pos (E.scale_pos i)
  have h := add_lt_add_right (div_lt_div_of_pos_right hvw ha) t
  have hK := B.rescaled (E.index i) _ _ h (ordConnected_Ioc.out
    (E.pretime_mem i hv) (E.pretime_mem i hw))
  have he := pointedNashEntropy_parabolic_rescale hK le_rfl h le_rfl a ha t x
  simp only [add_sub_cancel_left, mul_comm a, div_mul_cancel₀ _ ha.ne'] at he
  exact he

/-- Perelman's compact-flow lower bound controls the entropy at every pole of every slab. -/
theorem exists_slab_entropy_floor : ∃ A : ℝ, ∀ i : ℕ, ∀ v ∈ E.window i,
    ∀ w ∈ E.window i, v < w → ∀ x : S.Space,
      A ≤ pointedNashEntropy (E.slabSolution i).base.metric (E.zoomKernel i) v w x := by
  obtain ⟨A,hA⟩ := B.exists_original_entropy_floor
  refine ⟨A,?_⟩
  intro i v hv w hw h x
  rw [E.slab_nash_eq i hv hw h]
  exact hA _ _ (E.pretime_mem i hv) _ (E.pretime_mem i hw)
    (add_lt_add_right (div_lt_div_of_pos_right h (sq_pos_of_pos (E.scale_pos i))) _) x

theorem slab_nash_tendsto {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun i => pointedNashEntropy (E.slabSolution i).base.metric
      (E.zoomKernel i) (-τ) 0 (E.point i).val) atTop (𝓝 E.entropy) := by
  apply ((E.tendstoUniformlyOn_nash hτ).tendsto_at (right_mem_Icc.mpr le_rfl)).congr'
  filter_upwards [E.eventually_subset_window (-τ) 0 (fun _ h => h.2)] with i hi
  have h := E.slab_nash_eq i (hi (left_mem_Icc.mpr (neg_nonpos.mpr hτ.le))) (E.greatest i).1
    (neg_neg_of_pos hτ) (E.point i).val
  change B.interiorNash _ t _ (τ/(E.scale i : ℝ)^2) = _
  simpa only [interiorNash, zero_div, add_zero, neg_div, sub_eq_add_neg] using h.symm

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
