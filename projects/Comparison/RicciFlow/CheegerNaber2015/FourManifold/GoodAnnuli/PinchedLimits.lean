/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.PinchedCharts
import RicciFlow.Geometry.Metric.PointedLimitIsometry

/-! Blowups of original metrics on expanding pinched volume windows are full pointed cones. -/
noncomputable section
open Manifold Filter Set Metric
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
local notation "E" => EuclideanSpace ℝ (Fin 4)
variable (M : ℕ → Type) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, ConnectedSpace (M i)]

/-- Rescale the original smooth metrics by sᵢ⁻². Two-point volume pinching over a
diverging window about sᵢ gives a complete metric cone with its original base at the tip. -/
theorem exists_conical_blowup_of_pinched_volume_windows
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (hRic : ∀ i, RicciBoundedBelow (g i) (-3)) (o : ∀ i, M i) {s L δ : ℕ → ℝ}
    (hs : ∀ i, 0 < s i) (hs₁ : ∀ i, s i ≤ 1) (ht : Tendsto s atTop (𝓝 0))
    (hL : Tendsto L atTop atTop) (hδ : Tendsto δ atTop (𝓝 0))
    (hpin : ∀ i, logVolumeRatio (g i) 1 (o i) (L i * s i) -
      logVolumeRatio (g i) 1 (o i) (s i / L i) ≤ δ i) :
    let G i := scaleMetric ((s i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (hs i))) (g i)
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (G i).toPseudoMetricSpace
    ∃ (φ : ℕ → ℕ) (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z), StrictMono φ ∧
      TendstoPointedGromovHausdorff (fun j => M (φ j)) (fun j => o (φ j))
        (SplitCone.vertex : SplitCone 0 Z) := by
  let G i := scaleMetric ((s i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (hs i))) (g i)
  obtain ⟨P, hr, hpairs⟩ := exists_uniform_radial_pairs_of_pinched_window M (by decide : 2 ≤ 4)
    g hg hRic o hs ht hL hδ hpin
  obtain ⟨φ, hφ, Y, mY, pY, b, h⟩ := exists_pointed_limit_at_scales M (by decide : 1 ≤ 4)
    g hg hRic o hs hs₁
  let : ∀ i, MetricSpace (M i) := fun i => (g i).metricSpaceAtScale (s i) (hs i)
  have hd := hasApproximateDilations_of_forward_reverse o P hr hpairs
  let D := h.coneDilationsOfApproximate (hd.comp hφ.tendsto_atTop)
  let e := (SplitCone.zeroIsometry D.UnitLink).trans D.polarIsometry
  have hh : TendstoPointedGromovHausdorff (fun j => M (φ j)) (fun j => o (φ j))
      (SplitCone.vertex : SplitCone 0 D.UnitLink) := by
    have he : e SplitCone.vertex = b := D.polarIsometry_vertex
    simpa only [← he, e.symm_apply_apply] using h.map_target_isometryEquiv e.symm
  refine ⟨φ, D.UnitLink, inferInstance, inferInstance, hφ, ?_⟩
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  have heq : (fun j => (G (φ j)).toPseudoMetricSpace) =
      (fun j => ((g (φ j)).metricSpaceAtScale (s (φ j)) (hs (φ j))).toPseudoMetricSpace) :=
    funext fun j => (g (φ j)).toPseudoMetricSpace_tangent_scale (s (φ j)) (hs (φ j))
  exact Eq.mpr (congrArg (fun m => @TendstoPointedGromovHausdorff
    (fun j => M (φ j)) m (fun j => o (φ j)) (SplitCone 0 D.UnitLink) _ SplitCone.vertex) heq) hh

end DifferentialGeometry.FourManifold
