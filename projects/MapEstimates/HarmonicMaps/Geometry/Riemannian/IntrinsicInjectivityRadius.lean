/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Comparison.InjectivityRadius.Intrinsic

/-!
# Positivity of the actual framed intrinsic injectivity radius

The pinned intrinsic exponential diffeomorphism has an open source containing
zero. A model ball in this source is an actual injectivity ball for the same
framed intrinsic exponential. This proves pointwise positivity of its existing
supremum definition, without a uniform radius or a cut-locus identification.
-/
noncomputable section
open Bundle Manifold Set
open scoped ContDiff Manifold Topology ENNReal

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
variable [IsRiemannianManifold I M] [CompleteSpace M]
variable [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- The actual framed intrinsic injectivity radius is positive at every point
of a complete positive-dimensional smooth Riemannian manifold with the retained
metric-norm compatibility. No curvature bound is required. -/
theorem intrinsicInjRadius_pos
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g) (p : M) :
    0 < intrinsicInjRadius (I := I) g hEnorm p := by
  let Φ := intrinsicFrameDiffeo (I := I) g hEnorm p
  have hzero : (0 : E) ∈ Φ.source := zero_mem_intrFrame_source (I := I) g hEnorm p
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp Φ.open_source 0 hzero
  have hinj : Set.InjOn (intrinsicFramedExp (I := I) g hEnorm p)
      (Metric.ball (0 : E) r) := by
    intro v hv w hw heq
    apply Φ.injOn (hball hv) (hball hw)
    exact (intrinsicFrameDiffeo_apply (I := I) g (fun x z => hEnorm x z) p v).trans
      (heq.trans (intrinsicFrameDiffeo_apply (I := I) g (fun x z => hEnorm x z) p w).symm)
  have hmem : ENNReal.ofReal r ∈ intrinsicInjRadiusSet (I := I) g hEnorm p := by
    change Set.InjOn (intrinsicFramedExp (I := I) g hEnorm p)
      (Metric.eball (0 : E) (ENNReal.ofReal r))
    rw [Metric.eball_ofReal]
    exact hinj
  exact (ENNReal.ofReal_pos.mpr hr).trans_le (le_intrInjRadius (I := I) g hEnorm p hmem)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
end
