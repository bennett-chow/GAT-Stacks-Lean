import SpinCIndex.evidence.ProParameterCoefficientConsumer
import SpinCIndex.evidence.FamilyEngineProbe
import IndexTheory.Index.SpinCBundleConnection4
import IndexTheory.SpinCIndex.ParameterCoframeHom
import IndexTheory.Analysis.BundleHeatCoefficientCoordinates

/-! Genuine joint smoothness of the SAME cut-off recursive coefficients
in the original chiral output fibers. Local coefficient smoothness is derived
from the existing recursion and frame maps. Topological support justifies the
extension. The original connection and full-square potential remain inputs. -/

noncomputable section
open Bundle DifferentialGeometry Set
open DifferentialGeometry.Analysis.HeatEquation
open IndexTheory.Index.Spin4
open scoped Manifold ContDiff
open IndexTheory.SpinCIndex.ProParameterCoefficientConsumer
open IndexTheory.SpinCIndex.FamilyCutoffProbe
namespace IndexTheory.SpinCIndex.ProCutoffCoefficientConsumer
private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)
local instance : FiniteDimensional ℝ positiveSpinors := FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors := FiniteDimensional.trans ℝ ℂ negativeSpinors

/-- The actual cut-off recursive coefficient is jointly smooth in the original output bundle. -/
theorem originalPositiveCutoffCoefficient_smooth
    (g : SmoothRiemannianMetric I M)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    {Φ : P → Model4 → M} {Ψ : P → M → Model4} {J : P → Model4 → ℝ}
    (q : P → ∀ y, C.positiveCore.Fiber y ≃L[ℂ] positiveSpinors) {a : P → positiveSpinors}
    {U : Set Model4} {D : Set (P × M)}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hD : IsOpen D)
    (hΦ : ContMDiffOn (IP.prod 𝓘(ℝ, Model4)) I ∞ (Function.uncurry Φ) (univ ×ˢ U))
    (hΨ : ContMDiffOn (IP.prod I) 𝓘(ℝ, Model4) ∞ (Function.uncurry Ψ) D)
    (hJ : ContMDiffOn (IP.prod 𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry J) (univ ×ˢ U))
    (hJpos : ∀ z ∈ univ ×ˢ U, 0 < J z.1 z.2)
    (hΦD : MapsTo (fun z : P × Model4 => (z.1, Φ z.1 z.2)) (univ ×ˢ U) D)
    (hΨU : MapsTo (fun z : P × M => (z.1, Ψ z.1 z.2)) D (univ ×ˢ U))
    (hq : ContMDiffOn (IP.prod (I.prod 𝓘(ℝ, positiveSpinors))) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : P × TotalSpace positiveSpinors C.positiveCore.Fiber =>
        (z.2.proj, q z.1 z.2.proj z.2.snd)) {z | (z.1, z.2.proj) ∈ D})
    (hqi : ContMDiffOn (IP.prod (I.prod 𝓘(ℝ, positiveSpinors))) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : P × (M × positiveSpinors) =>
        (⟨z.2.1, (q z.1 z.2.1).symm z.2.2⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber))
      {z | (z.1, z.2.1) ∈ D})
    (ha : ContMDiff IP 𝓘(ℝ, positiveSpinors) ∞ a)
    (η : P × M → ℝ) (hη : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ η D)
    (hsupport : tsupport η ⊆ D) (k : ℕ) :
    ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : P × M => (⟨z.2, η z • bundleHeatCoefficientInCoordinates g A.positiveCovariantDerivative K
        (Φ z.1) (Ψ z.1) (J z.1) (fun y => (q z.1 y).symm.restrictScalars ℝ)
        (a z.1) k z.2⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) := by
  have hcoeff := originalPositiveParameterCoefficient_smooth A g hcov hK q
    isOpen_univ hU hstar hD hΦ hΨ hJ hJpos hΦD hΨU hq hqi ha.contMDiffOn k
  exact contMDiff_parameter_cutoff_section η
    (fun z => bundleHeatCoefficientInCoordinates g A.positiveCovariantDerivative K
      (Φ z.1) (Ψ z.1) (J z.1) (fun y => (q z.1 y).symm.restrictScalars ℝ)
      (a z.1) k z.2) hD hη hcoeff hsupport

#check @originalPositiveCutoffCoefficient_smooth
#print axioms originalPositiveCutoffCoefficient_smooth

/-- The actual cut-off recursive coefficient is jointly smooth in the original output bundle. -/
theorem originalNegativeCutoffCoefficient_smooth
    (g : SmoothRiemannianMetric I M)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    {Φ : P → Model4 → M} {Ψ : P → M → Model4} {J : P → Model4 → ℝ}
    (q : P → ∀ y, C.negativeCore.Fiber y ≃L[ℂ] negativeSpinors) {a : P → negativeSpinors}
    {U : Set Model4} {D : Set (P × M)}
    (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hD : IsOpen D)
    (hΦ : ContMDiffOn (IP.prod 𝓘(ℝ, Model4)) I ∞ (Function.uncurry Φ) (univ ×ˢ U))
    (hΨ : ContMDiffOn (IP.prod I) 𝓘(ℝ, Model4) ∞ (Function.uncurry Ψ) D)
    (hJ : ContMDiffOn (IP.prod 𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry J) (univ ×ˢ U))
    (hJpos : ∀ z ∈ univ ×ˢ U, 0 < J z.1 z.2)
    (hΦD : MapsTo (fun z : P × Model4 => (z.1, Φ z.1 z.2)) (univ ×ˢ U) D)
    (hΨU : MapsTo (fun z : P × M => (z.1, Ψ z.1 z.2)) D (univ ×ˢ U))
    (hq : ContMDiffOn (IP.prod (I.prod 𝓘(ℝ, negativeSpinors))) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : P × TotalSpace negativeSpinors C.negativeCore.Fiber =>
        (z.2.proj, q z.1 z.2.proj z.2.snd)) {z | (z.1, z.2.proj) ∈ D})
    (hqi : ContMDiffOn (IP.prod (I.prod 𝓘(ℝ, negativeSpinors))) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : P × (M × negativeSpinors) =>
        (⟨z.2.1, (q z.1 z.2.1).symm z.2.2⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber))
      {z | (z.1, z.2.1) ∈ D})
    (ha : ContMDiff IP 𝓘(ℝ, negativeSpinors) ∞ a)
    (η : P × M → ℝ) (hη : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ η D)
    (hsupport : tsupport η ⊆ D) (k : ℕ) :
    ContMDiff (IP.prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : P × M => (⟨z.2, η z • bundleHeatCoefficientInCoordinates g A.negativeCovariantDerivative K
        (Φ z.1) (Ψ z.1) (J z.1) (fun y => (q z.1 y).symm.restrictScalars ℝ)
        (a z.1) k z.2⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) := by
  have hcoeff := originalNegativeParameterCoefficient_smooth A g hcov hK q
    isOpen_univ hU hstar hD hΦ hΨ hJ hJpos hΦD hΨU hq hqi ha.contMDiffOn k
  exact contMDiff_parameter_cutoff_section η
    (fun z => bundleHeatCoefficientInCoordinates g A.negativeCovariantDerivative K
      (Φ z.1) (Ψ z.1) (J z.1) (fun y => (q z.1 y).symm.restrictScalars ℝ)
      (a z.1) k z.2) hD hη hcoeff hsupport

#check @originalNegativeCutoffCoefficient_smooth
#print axioms originalNegativeCutoffCoefficient_smooth

end IndexTheory.SpinCIndex.ProCutoffCoefficientConsumer
