/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.CotangentGaugeMap
import RicciFlow.Geometry.Flow.RicciFlow.FixedBundleOneForm
import RicciFlow.Analysis.Heat.Evolving.HodgePropagator

/-! The constructed Hodge evolution in the constructed fixed metric
bundle. Both the solution and the gauge are produced from the original
closed Ricci-flow slab; neither is a supplied solution of the desired equation. -/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry.Flow RicciFlow.Geometry.Metric
open scoped Manifold ContDiff Bundle

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

variable (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s t))
  (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s t) r)

omit [FiniteDimensional ℝ E] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
include hg in
private theorem metric_swap :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc s t ×ˢ (univ : Set M)) :=
  hg.comp (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ hp => ⟨hp.2, hp.1⟩)

/-- The actual heat evolution transported to the terminal metric bundle. -/
def oneFormHeatFixedBundleEvolution (η : Tensor0SField (I := I) (M := M) ∞ 1)
    (r : ℝ) (x : M) : Tensor0SSpace 1 I x :=
  (ricciFlowCovectorGauge g hst.le (metric_swap g hg) hflow r x).symm
    (oneFormHeatEvolution g hst hg hflow η r x)

/-- The fixed-bundle evolution is jointly smooth on the entire closed slab. -/
theorem oneFormHeatFixedBundleEvolution_contMDiffOn
    (η : Tensor0SField (I := I) (M := M) ∞ 1) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun p : ℝ × M => (⟨p.2, oneFormHeatFixedBundleEvolution g hst hg hflow η p.1 p.2⟩ :
        TotalSpace (Tensor0SModel 1 ℝ E) (fun x => Tensor0SSpace 1 I x)))
      (Icc s t ×ˢ (univ : Set M)) :=
  (oneFormHeatEvolution_isSolution g hst hg hflow η).smooth.multilinear_bundle_comp
    (fun _ => ricciFlowTangentGauge_contMDiffOn g hst.le (metric_swap g hg) hflow)

/-- The actual initial value in the fixed bundle is the inverse-gauge
image of the prescribed original one-form. -/
theorem oneFormHeatFixedBundleEvolution_initial
    (η : Tensor0SField (I := I) (M := M) ∞ 1) (x : M) :
    oneFormHeatFixedBundleEvolution g hst hg hflow η s x =
      (ricciFlowCovectorGauge g hst.le (metric_swap g hg) hflow s x).symm (η x) := by
  unfold oneFormHeatFixedBundleEvolution
  rw [oneFormHeatEvolution_initial]

/-- At the terminal time the fixed-bundle solution is the actual
Hodge propagator, because the constructed gauge is the identity there. -/
theorem oneFormHeatFixedBundleEvolution_terminal
    (η : Tensor0SField (I := I) (M := M) ∞ 1) (x : M) :
    oneFormHeatFixedBundleEvolution g hst hg hflow η t x =
      oneFormHeatMap g hst hg hflow η x := by
  unfold oneFormHeatFixedBundleEvolution
  rw [ricciFlowCovectorGauge_terminal]
  rfl

/-- The constructed fixed-bundle evolution satisfies pure connection
heat for the actual pulled-back spatial connection and the evolving base
metric. The Levi-Civita correction in the Hessian is retained. -/
theorem oneFormHeatFixedBundleEvolution_equation
    (η : Tensor0SField (I := I) (M := M) ∞ 1) (r : ℝ) (hr : r ∈ Ioo s t)
    (x : M) (v : TangentSpace I x) :
    HasDerivAt (fun q => oneFormHeatFixedBundleEvolution g hst hg hflow η q x (fun _ => v))
      ((rawBundleConnLap (g r)
        (oneFormGaugeConnection (g r)
          (ricciFlowTangentGauge g hst.le (metric_swap g hg) hflow r)
          ((ricciFlowTangentGauge_slice_contMDiff g hst.le (metric_swap g hg) hflow r
            ⟨hr.1.le, hr.2.le⟩).of_le (by simp)))
        (oneFormHeatFixedBundleEvolution g hst hg hflow η r) x) (fun _ => v)) r := by
  have he := oneForm_heat_gauge_time_derivative g (oneFormHeatEvolution g hst hg hflow η)
    (fun q => ricciFlowTangentGauge g hst.le (metric_swap g hg) hflow q x)
    (fun w => (ricciFlowTangentGauge_equation g hst.le (metric_swap g hg) hflow r
      ⟨hr.1.le, hr.2.le⟩ x w).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
    ((oneFormHeatEvolution_isSolution g hst hg hflow η).equation r hr x) v
  have hl := oneForm_gauge_laplacian (g r)
    (ricciFlowTangentGauge g hst.le (metric_swap g hg) hflow r)
    ((ricciFlowTangentGauge_slice_contMDiff g hst.le (metric_swap g hg) hflow r
      ⟨hr.1.le, hr.2.le⟩).of_le (by simp))
    (oneFormHeatEvolution g hst hg hflow η r) x
  convert he using 1
  · funext q
    rfl
  · exact congrArg (fun A : Tensor0SSpace 1 I x => A (fun _ => v)) hl

end RicciFlow.Analysis.Heat.Evolving
