/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSignedHeightDistance
import RicciFlow.Bamler.MetricFlow.RegularChart
import DifferentialGeometry.Geometry.Metric.RestrictionDistance

/-! # Local metric segments in the actual closed-limit time slice

The distance on the open chart, the distance on its carrier, and the
ambient metric-flow distance agree near the starting point. A signed
gradient trajectory therefore gives a true isometric interval there.
-/

noncomputable section
open Set Filter TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator Bamler Bamler.MetricFlow
open scoped Topology ContDiff Manifold
namespace RicciFlow.VolumeDichotomy
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- A calibrated trajectory in a prescribed open regular chart is locally
isometric in the ambient metric of the prescribed slice. -/
theorem closedRegularChart_signed_translation_isometric_interval
    (φ : F.RegularChart) (s : φ.times) (U : Opens φ.Carrier) (f : U → ℝ)
    (hf : ContMDiff (𝓡 φ.dim) 𝓘(ℝ) ∞ f)
    (unit : ∀ x, normGradSqFun ((φ.metric s).restrictOpen U) f x = 1)
    {γ : ℝ → U} {a b c : ℝ} (zero : 0 ∈ Ioo a b)
    (curve : IsMIntegralCurveOn γ (gradientFun ((φ.metric s).restrictOpen U) f) (Ioo a b))
    (height : ∀ t ∈ Ioo a b, f (γ t) = c + t) :
    ∃ l r : ℝ, 0 ∈ Ioo l r ∧ Ioo l r ⊆ Ioo a b ∧
      Isometry (fun t : Ioo l r => φ.slice s (γ t).val) := by
  let p := γ 0
  let : LocallyCompactSpace φ.Carrier :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin φ.dim)) _
  obtain ⟨V,hV,hrestrict⟩ := exists_mem_nhds_riemannianEDistOf_restrictOpen_eq (φ.metric s) U p
  obtain ⟨W,hW,hphys⟩ := φ.localIsometry s p.val
  have cont : ContinuousAt (fun t => (γ t).val) 0 := continuous_subtype_val.continuousAt.comp
    ((curve.continuousOn 0 zero).continuousAt (isOpen_Ioo.mem_nhds zero))
  have near : (Ioo a b ∩ (fun t => (γ t).val) ⁻¹' (V ∩ W)) ∈ 𝓝 0 :=
    inter_mem (isOpen_Ioo.mem_nhds zero) (cont (inter_mem hV hW))
  obtain ⟨l,r,h0,inside⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  refine ⟨l,r,h0,fun _ hx => (inside hx).1,?_⟩
  intro x y
  have hx := inside x.property
  have hy := inside y.property
  rw [hphys _ hx.2.2 _ hy.2.2, ← hrestrict _ _ hx.2.1 hy.2.1]
  exact closedLine_signed_translation_distance _ f hf unit curve height ⟨x.val,hx.1⟩ ⟨y.val,hy.1⟩

end RicciFlow.VolumeDichotomy
