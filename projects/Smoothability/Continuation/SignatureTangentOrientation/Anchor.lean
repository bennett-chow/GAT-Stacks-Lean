import Continuation.SignatureOrientationDerivative.Transition
import Continuation.DiracOriginalIntegral.OrientationLaws
import Continuation.DeterminantThom.Calibration.Primitivity.EuclideanPrimitivity
import Smoothability.Topology.LocalDegree
import Smoothability.Topology.TopFundamentalClassGluing

/-! The original signed tangent-chart condition and normalization at a point. -/
noncomputable section
open CategoryTheory TopologicalSpace Set Bundle
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.Donaldson Smoothability
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open LocalHomologyTransition IntegralEuclideanModelSimplex IntegralPositiveFundamentalClass4
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]

open Classical in
def IntegralTangentChartCalibration4 (o : ManifoldOrientation I₄ M 4)
    (u : integralSingularHomology 4 M) : Prop :=
  ∀ (p x : M) (hx : x ∈ (chartAt E₄ p).source),
    (normalizedLocalHomologyIso 4 (chartAt E₄ p) x hx).hom.hom
      (integralAbsoluteToRelative 4 ({x}ᶜ : Set M) u) =
      if Orientation.map _
          ((trivializationAt E₄ (TangentSpace I₄) p).continuousLinearEquivAt ℝ x
            (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).toLinearEquiv
          (o.orientation x) = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
      then integralEuclideanModelSimplex 3 else -integralEuclideanModelSimplex 3

open Classical in
/-- The signed model generator selected by the actual tangent orientation at the chart point. -/
def signedChartGenerator (o : ManifoldOrientation I₄ M 4)
    (p x : M) (hx : x ∈ (chartAt E₄ p).source) : integralLocalHomology 4 (0 : E₄) :=
  if Orientation.map _
      ((trivializationAt E₄ (TangentSpace I₄) p).continuousLinearEquivAt ℝ x
        (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).toLinearEquiv
      (o.orientation x) = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
  then integralEuclideanModelSimplex 3 else -integralEuclideanModelSimplex 3

private theorem primitive_neg {V : Type*} [AddCommGroup V] (a : V)
    (ha : Function.Bijective (fun k : ℤ => k • a)) :
    Function.Bijective (fun k : ℤ => k • -a) := by
  have he : (fun k : ℤ => k • -a) = (Equiv.neg V) ∘ (fun k : ℤ => k • a) :=
    funext fun k => smul_neg k a
  rw [he]
  exact (Equiv.neg V).bijective.comp ha

omit [T2Space M] in
/-- Either chart orientation selects a primitive model generator. -/
theorem signedChartGenerator_primitive (o : ManifoldOrientation I₄ M 4)
    (p x : M) (hx : x ∈ (chartAt E₄ p).source) :
    Function.Bijective (fun k : ℤ => k • signedChartGenerator o p x hx) := by
  classical
  unfold signedChartGenerator
  split_ifs
  · exact integralEuclideanModelSimplex_generator 3
  · exact primitive_neg _ (integralEuclideanModelSimplex_generator 3)

/-- The given four-manifold has a unique fundamental class with the prescribed sign at this
actual chart point. -/
theorem existsUnique_fundamentalClass4_at_chart [CompactSpace M] [SimplyConnectedSpace M]
    (o : ManifoldOrientation I₄ M 4) (p x : M) (hx : x ∈ (chartAt E₄ p).source) :
    ∃! v : integralSingularHomology 4 M, IsFundamentalClass4 v ∧
      (normalizedLocalHomologyIso 4 (chartAt E₄ p) x hx).hom.hom
        (integralAbsoluteToRelative 4 ({x}ᶜ : Set M) v) = signedChartGenerator o p x hx := by
  let N := (normalizedLocalHomologyIso 4 (chartAt E₄ p) x hx).toLinearEquiv
  let F := integralAbsoluteToRelative 4 ({x}ᶜ : Set M)
  obtain ⟨u, hu⟩ := exists_fundamentalClass4 M
  have hd : Module.finrank ℝ E₄ ≤ 4 := by simp
  have hF : Function.Bijective F :=
    integralAbsoluteToRelative_bijective_of_local_generators (E := E₄) 4 hd u hu x
  obtain ⟨v, hv⟩ := hF.2 (N.symm (signedChartGenerator o p x hx))
  have hNv : N (F v) = signedChartGenerator o p x hx := by rw [hv, N.apply_symm_apply]
  refine ⟨v, ⟨isFundamentalClass4_of_local_generator_at v x ?_, hNv⟩, ?_⟩
  · have he := N.symm.bijective.comp (signedChartGenerator_primitive o p x hx)
    change Function.Bijective (fun k : ℤ => k • F v)
    simpa only [Function.comp_def, map_zsmul, hv] using he
  · intro w hw
    exact hF.1 (N.injective (hw.2.trans hNv.symm))

end IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
