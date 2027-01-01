/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.CotangentGaugeMap
import DifferentialGeometry.Tensor.Multilinear.BundleComp

/-! Spatial regularity of the constructed cotangent gauge acting on
covectors along arbitrary smooth maps. No frame is chosen. -/

noncomputable section
open Bundle Set DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry.Metric
open scoped Manifold ContDiff Bundle

namespace RicciFlow.Geometry.Flow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

variable (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s ≤ t)
  (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (Icc s t ×ˢ (univ : Set M)))
  (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s t) r)

/-- Every inverse tangent-gauge slice is spatially smooth. -/
theorem ricciFlowTangentGauge_symm_slice_contMDiff (r : ℝ) (hr : r ∈ Icc s t) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M => (⟨x,
        (ricciFlowTangentGauge g hst hg hflow r x).symm.toContinuousLinearMap⟩ :
          TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))) := by
  rw [← contMDiffOn_univ]
  exact (ricciFlowTangentGauge_symm_contMDiffOn g hst hg hflow).comp
    (contMDiffOn_const.prodMk contMDiffOn_id) (fun x _ => ⟨hr, mem_univ x⟩)

variable {F G B : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace B] [ChartedSpace G B]

/-- The constructed cotangent gauge preserves smooth covectors along a
smooth parameter map at each time in the original slab. -/
theorem ricciFlowCovectorGauge_apply_contMDiff (r : ℝ) (hr : r ∈ Icc s t)
    (bmap : B → M) (hb : ContMDiff J I ∞ bmap)
    (A : ∀ p : B, Tensor0SSpace 1 I (bmap p))
    (hA : ContMDiff J (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun p => (⟨bmap p, A p⟩ :
        TotalSpace (Tensor0SModel 1 ℝ E) (fun x => Tensor0SSpace 1 I x)))) :
    ContMDiff J (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun p => (⟨bmap p, ricciFlowCovectorGauge g hst hg hflow r (bmap p) (A p)⟩ :
        TotalSpace (Tensor0SModel 1 ℝ E) (fun x => Tensor0SSpace 1 I x))) :=
  hA.multilinear_bundle_comp (fun _ =>
    (ricciFlowTangentGauge_symm_slice_contMDiff g hst hg hflow r hr).comp hb)

/-- Inverse transport to the fixed terminal metric also preserves smooth
covectors along an arbitrary smooth parameter map. -/
theorem ricciFlowCovectorGauge_symm_apply_contMDiff (r : ℝ) (hr : r ∈ Icc s t)
    (bmap : B → M) (hb : ContMDiff J I ∞ bmap)
    (A : ∀ p : B, Tensor0SSpace 1 I (bmap p))
    (hA : ContMDiff J (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun p => (⟨bmap p, A p⟩ :
        TotalSpace (Tensor0SModel 1 ℝ E) (fun x => Tensor0SSpace 1 I x)))) :
    ContMDiff J (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun p => (⟨bmap p, (ricciFlowCovectorGauge g hst hg hflow r (bmap p)).symm (A p)⟩ :
        TotalSpace (Tensor0SModel 1 ℝ E) (fun x => Tensor0SSpace 1 I x))) :=
  hA.multilinear_bundle_comp (fun _ =>
    (ricciFlowTangentGauge_slice_contMDiff g hst hg hflow r hr).comp hb)

end RicciFlow.Geometry.Flow
