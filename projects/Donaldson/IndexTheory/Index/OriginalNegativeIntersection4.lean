import IndexTheory.Index.IntegralRealNegativeInertia
import IndexTheory.Donaldson.IntegralFiniteGeneration
import IndexTheory.SpinCIndex.Applications.IntegralRealDeRhamPairing4
import Mathlib.Tactic.Linter

/-! Negative definiteness on the original supplied-u integral intersection
form gives actual negative definiteness and the rank/signature formula on
its real tensor extension. No de Rham or orientation calibration is needed
for these algebraic conclusions. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
namespace IndexTheory.Index.OriginalNegativeIntersection4
open Module TensorProduct
open scoped Manifold ContDiff TensorProduct
open DifferentialGeometry.Topology IndexTheory.Donaldson
open IndexTheory.SpinCIndex.ProSignatureCarrierConsumer
open IntegralRealTensorDefinite IntegralRealNegativeInertia
local notation "I₄" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [SimplyConnectedSpace M]
  (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
  (hneg : PositiveDefinite (-intersectionForm u))

include hu hneg in
theorem real_negative :
    (-(realIntersection u).toQuadraticMap).PosDef := by
  let : Module.Free ℤ (IntegralH2 M) := integralH2_free u hu
  let : Module.Finite ℤ (IntegralH2 M) := integralH2_finite u hu
  exact baseChange_negative (Module.finBasis ℤ (IntegralH2 M)) (intersectionForm u)
    (intersectionForm_isSymm u) hneg

include hu hneg in
theorem real_inertia :
    sigPos (realIntersection u).toQuadraticMap = 0 ∧
      sigNeg (realIntersection u).toQuadraticMap = Module.finrank ℤ (IntegralH2 M) := by
  let : Module.Free ℤ (IntegralH2 M) := integralH2_free u hu
  let : Module.Finite ℤ (IntegralH2 M) := integralH2_finite u hu
  exact negative_baseChange_inertia (Module.finBasis ℤ (IntegralH2 M)) (intersectionForm u)
    (intersectionForm_isSymm u) hneg

include hu hneg in
theorem original_signature :
    integralSignature u = -(Module.finrank ℤ (IntegralH2 M) : ℤ) := by
  obtain ⟨hp,hn⟩ := real_inertia u hu hneg
  simp only [integralSignature,hp,hn,Nat.cast_zero,zero_sub]

end IndexTheory.Index.OriginalNegativeIntersection4
#lint- only unusedArguments simpNF checkType synTaut
