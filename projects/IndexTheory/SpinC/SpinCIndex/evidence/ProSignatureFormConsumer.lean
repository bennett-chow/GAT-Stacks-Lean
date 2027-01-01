import SpinCIndex.evidence.ProPontryaginConsumer
import SpinCIndex.evidence.ProSignatureCarrierConsumer
import SpinCIndex.evidence.AyushSignatureConsumer

/-!
The original supplied-class signature comparison, expressed using the SAME
smooth Pro Pontryagin form consumed by the index assembly. The natural class
map, its calibrated integration property, and the pairing-preserving natural
cohomology equivalence remain explicit Pro producer outputs. No choice of a
replacement fundamental class or topological Pontryagin class is made here.
-/

noncomputable section
open Manifold DifferentialGeometry
open IndexTheory.Index IndexTheory.Analysis IndexTheory.DeRham
open IndexTheory.SpinCIndex.ProSignatureCarrierConsumer
open scoped Manifold ContDiff TensorProduct

namespace IndexTheory.SpinCIndex.ProSignatureFormConsumer

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- Equality of the two original SMOOTH forms, not merely their densities. -/
theorem metricPontryaginFourForm_eq_pontryaginForm
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) :
    metricPontryaginFourForm g = pontryaginForm g o := by
  apply ContMDiffSection.ext
  intro x
  exact ProPontryaginConsumer.metricPontryaginFourForm_eq_pontryaginFormAt g o x

/-- The actual integral is identical, without a fundamental-class premise. -/
theorem integral_metricPontryaginFourForm_eq
    [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) :
    integralTopForm g o (metricPontryaginFourForm g) =
      integralTopForm g o (pontryaginForm g o) := by
  rw [metricPontryaginFourForm_eq_pontryaginForm g o]

/-- Natural comparison inputs give the original integer signature candidate
and the SAME curvature integral used by I02a, while deriving finite dimension
and symmetry. The hypotheses must be produced for the image of the supplied u. -/
theorem original_signature_eq_metricPontryagin_of_comparison
    [CompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4)
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (μ : smoothSingularHomology 𝓘(ℝ, Euclidean4) M 4)
    (hμ : IsDeRhamFundamentalClass g o μ)
    (Ψ : (ℝ ⊗[ℤ] Donaldson.IntegralH2 M) ≃ₗ[ℝ]
      smoothSingularCohomology 𝓘(ℝ, Euclidean4) M 2)
    (hB : ∀ a b, cupPairing μ (Ψ a) (Ψ b) = realIntersection u a b) :
    FiniteDimensional ℝ (ℝ ⊗[ℤ] Donaldson.IntegralH2 M) ∧
      (∀ a b, realIntersection u a b = realIntersection u b a) ∧
      (integralSignature u : ℝ) =
        (1 / 3 : ℝ) * integralTopForm g o (metricPontryaginFourForm g) := by
  simpa only [integralSignature, metricPontryaginFourForm_eq_pontryaginForm g o] using
    AyushSignatureConsumer.signature_eq_pontryagin_of_compared_pairing
      g o μ hμ (realIntersection u) Ψ hB

#check @metricPontryaginFourForm_eq_pontryaginForm
#check @integral_metricPontryaginFourForm_eq
#check @original_signature_eq_metricPontryagin_of_comparison
#print axioms metricPontryaginFourForm_eq_pontryaginForm
#print axioms integral_metricPontryaginFourForm_eq
#print axioms original_signature_eq_metricPontryagin_of_comparison

end IndexTheory.SpinCIndex.ProSignatureFormConsumer
