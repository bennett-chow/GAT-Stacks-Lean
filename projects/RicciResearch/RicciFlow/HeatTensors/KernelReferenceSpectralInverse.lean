/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.ReferenceWeightedMetricChange
import RicciFlow.HeatTensors.KernelSpectralInverse

/-! The actual heat-weighted Poisson isomorphism on any fixed smooth
reference metric's Sobolev scale. Metric change preserves scalar functions. -/

noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open RicciFlow.Analysis RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
  (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
  (hg : MetricFamilyLocallySmoothOn g a b)
  (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
    -2 * ricciTensor (g r) y V V ≤ deriv (fun r' => (g r').inner y V V) r)

/-- For every reference metric and integer order, the actual heat-weighted
operator has a bounded inverse with precisely two derivatives of gain. -/
def kernelReferencePoissonHsEquiv (q : SmoothRiemannianMetric I M) (x : M) (k : ℕ) :
    TensorHs q 0 0 ((k + 2 : ℕ) : ℝ) ≃L[ℝ] TensorHs q 0 0 (k : ℝ) :=
  ((scalarHsMetricEquiv q (g s) (k + 2)).trans
    (kernelPoissonHsEquiv hK has hst htb hg hSR x k)).trans
      (scalarHsMetricEquiv (g s) q k)

/-- The isomorphism realizes the specified differential operator and the
original heat-measure averaging term on the reference spaces. -/
theorem kernelReferencePoissonHsEquiv_apply (q : SmoothRiemannianMetric I M)
    (x : M) (k : ℕ) (u : TensorHs q 0 0 ((k + 2 : ℕ) : ℝ)) :
    kernelReferencePoissonHsEquiv hK has hst htb hg hSR q x k u =
      referenceWeightedPoissonHsOperator q (g s) (kernelLogWeight hK has hst htb x) k u := by
  rw [referenceWeightedPoissonHsOperator_conjugate]
  rfl

/-- The inverse on any reference scale gives the original normalized
transport potential when applied to the original source score. -/
theorem kernelReferencePotentialHs_eq_inverse [ConnectedSpace M]
    (q : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) (k : ℕ) :
    smoothScalarToHs q ((k + 2 : ℕ) : ℝ) (kernelPotential hK has hst htb hg hSR x v) =
      (kernelReferencePoissonHsEquiv hK has hst htb hg hSR q x k).symm
        (smoothScalarToHs q (k : ℝ) (kernelScoreMeanZero hK has hst htb x v).val) := by
  change _ = (scalarHsMetricEquiv q (g s) (k + 2)).symm
    ((kernelPoissonHsEquiv hK has hst htb hg hSR x k).symm
      ((scalarHsMetricEquiv (g s) q k).symm _))
  rw [scalarHsMetricEquiv_symm, scalarHsMetricEquiv_symm,
    scalarHsMetricEquiv_smoothScalarToHs,
    ← kernelPotentialHs_eq_inverse hK has hst htb hg hSR x v k,
    scalarHsMetricEquiv_smoothScalarToHs]

end RicciFlow.HeatTensors
