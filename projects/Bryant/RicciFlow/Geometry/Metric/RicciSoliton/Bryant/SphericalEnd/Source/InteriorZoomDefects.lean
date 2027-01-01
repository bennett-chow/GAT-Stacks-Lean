/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorZoomSlabs

/-! # Fixed-band entropy and shrinker defects on the actual infinitesimal zoom -/
noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Bamler.Structure
open scoped Topology ENNReal NNReal Manifold
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact nonzero
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (E : InteriorTangentSequence B t Q)

/-- On every fixed scale band, the integral of the squared shrinker tensor and the
timewise scalar bracket error converge to zero for the same sequence of physical kernels. -/
theorem zoom_defects_tendsto {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) :
    Tendsto (fun j => selfsimilarTensorError (E.slabSolution j).family.metric
      (E.zoomKernel j) 0 θ r (E.point j).val) atTop (𝓝 0) ∧
    ∀ s ∈ Icc (splittingStart 0 θ r) (splittingEnd 0 θ r),
      Tendsto (fun j => selfsimilarScalarError (E.slabSolution j).family.metric
        (E.zoomKernel j) 0 r (E.point j).val s) atTop (𝓝 0) := by
  have hh {d : ℝ} (hd : 0 < d) :
      ∃ c ∈ Ioo (0 : ℝ) 1, c ≤ d ∧
        Icc (splittingStart 0 θ r) (splittingEnd 0 θ r) ⊆
        Icc (splittingStart 0 c r) (splittingEnd 0 c r) := by
    let c := min (min θ d) (1/2)
    have hc : 0 < c := lt_min (lt_min hθ hd) (by norm_num)
    have hcθ : c ≤ θ := (min_le_left _ _).trans (min_le_left _ _)
    refine ⟨c,⟨hc,(min_le_right _ _).trans_lt (by norm_num)⟩,
      (min_le_left _ _).trans (min_le_right _ _),?_⟩
    exact Icc_subset_Icc (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (inv_anti₀ hc hcθ) (sq_nonneg r)) 0)
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hcθ (sq_nonneg r)) 0)
  constructor
  · apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    obtain ⟨d,_,hd,hdε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    obtain ⟨c,hc,hcd,hcc⟩ := hh (ENNReal.ofReal_pos.mp hd)
    filter_upwards [E.eventually_zoom_isAlmostSelfsimilar hc hr] with i hi
    exact ((lintegral_mono_set hcc).trans hi.tensor_error).trans
      ((ENNReal.ofReal_le_ofReal hcd).trans hdε.le)
  · intro s hs
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    obtain ⟨d,_,hd,hdε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    obtain ⟨c,hc,hcd,hcc⟩ := hh (ENNReal.ofReal_pos.mp hd)
    filter_upwards [E.eventually_zoom_isAlmostSelfsimilar hc hr] with i hi
    exact (hi.scalar_error s (hcc hs)).trans ((ENNReal.ofReal_le_ofReal hcd).trans hdε.le)

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
