import IndexTheory.Index.SpinCBundleConnection4
import IndexTheory.SpinCIndex.ParameterCoframeHom
import IndexTheory.Analysis.BundleHeatCoefficientCoordinates

/-! Joint coefficient regularity on BOTH original chiral bundles from the
actual joint evaluation maps. This is an interface specialization, not a
construction of a family of exponential charts, radial frames or cutoffs.
The parameter, output point and SAME coordinate/frame functions are retained. -/

noncomputable section
open Bundle DifferentialGeometry Set
open DifferentialGeometry.Analysis.HeatEquation
open IndexTheory.Index.Spin4
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.ProParameterCoefficientConsumer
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

/-- The original positive recursion is jointly smooth from the SAME
joint frame evaluation maps; hom-section inputs are derived. -/
theorem originalPositiveParameterCoefficient_smooth
    (g : SmoothRiemannianMetric I M)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    {Φ : P → Model4 → M} {Ψ : P → M → Model4} {J : P → Model4 → ℝ}
    (q : P → ∀ y, C.positiveCore.Fiber y ≃L[ℂ] positiveSpinors) {a : P → positiveSpinors}
    {S : Set P} {U : Set Model4} {D : Set (P × M)}
    (hS : IsOpen S) (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hD : IsOpen D)
    (hΦ : ContMDiffOn (IP.prod 𝓘(ℝ, Model4)) I ∞ (Function.uncurry Φ) (S ×ˢ U))
    (hΨ : ContMDiffOn (IP.prod I) 𝓘(ℝ, Model4) ∞ (Function.uncurry Ψ) D)
    (hJ : ContMDiffOn (IP.prod 𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry J) (S ×ˢ U))
    (hJpos : ∀ z ∈ S ×ˢ U, 0 < J z.1 z.2)
    (hΦD : MapsTo (fun z : P × Model4 => (z.1, Φ z.1 z.2)) (S ×ˢ U) D)
    (hΨU : MapsTo (fun z : P × M => (z.1, Ψ z.1 z.2)) D (S ×ˢ U))
    (hq : ContMDiffOn (IP.prod (I.prod 𝓘(ℝ, positiveSpinors))) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : P × TotalSpace positiveSpinors C.positiveCore.Fiber =>
        (z.2.proj, q z.1 z.2.proj z.2.snd)) {z | (z.1, z.2.proj) ∈ D})
    (hqi : ContMDiffOn (IP.prod (I.prod 𝓘(ℝ, positiveSpinors))) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : P × (M × positiveSpinors) =>
        (⟨z.2.1, (q z.1 z.2.1).symm z.2.2⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber))
      {z | (z.1, z.2.1) ∈ D})
    (ha : ContMDiffOn IP 𝓘(ℝ, positiveSpinors) ∞ a S) (k : ℕ) :
    ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : P × M => (⟨z.2, bundleHeatCoefficientInCoordinates g A.positiveCovariantDerivative K
        (Φ z.1) (Ψ z.1) (J z.1) (fun y => (q z.1 y).symm.restrictScalars ℝ)
        (a z.1) k z.2⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) D := by
  have hT := contMDiffOn_parameterInverseCoframe_hom_of_map
    (fun p y => (q p y).restrictScalars ℝ) hqi
  have hTi := contMDiffOn_parameterCoframe_hom_of_map
    (fun p y => (q p y).restrictScalars ℝ) hq
  exact contMDiffOn_bundleHeatCoefficientInCoordinates_partial g A.positiveCovariantDerivative hcov hK
    (T := fun p y => (q p y).symm.restrictScalars ℝ) (a := a)
    hS hU hstar hD hΦ hΨ hJ hJpos hΦD hΨU hT hTi ha k

#check @originalPositiveParameterCoefficient_smooth
#print axioms originalPositiveParameterCoefficient_smooth

/-- The original negative recursion is jointly smooth from the SAME
joint frame evaluation maps; hom-section inputs are derived. -/
theorem originalNegativeParameterCoefficient_smooth
    (g : SmoothRiemannianMetric I M)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    {Φ : P → Model4 → M} {Ψ : P → M → Model4} {J : P → Model4 → ℝ}
    (q : P → ∀ y, C.negativeCore.Fiber y ≃L[ℂ] negativeSpinors) {a : P → negativeSpinors}
    {S : Set P} {U : Set Model4} {D : Set (P × M)}
    (hS : IsOpen S) (hU : IsOpen U) (hstar : StarConvex ℝ 0 U) (hD : IsOpen D)
    (hΦ : ContMDiffOn (IP.prod 𝓘(ℝ, Model4)) I ∞ (Function.uncurry Φ) (S ×ˢ U))
    (hΨ : ContMDiffOn (IP.prod I) 𝓘(ℝ, Model4) ∞ (Function.uncurry Ψ) D)
    (hJ : ContMDiffOn (IP.prod 𝓘(ℝ, Model4)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry J) (S ×ˢ U))
    (hJpos : ∀ z ∈ S ×ˢ U, 0 < J z.1 z.2)
    (hΦD : MapsTo (fun z : P × Model4 => (z.1, Φ z.1 z.2)) (S ×ˢ U) D)
    (hΨU : MapsTo (fun z : P × M => (z.1, Ψ z.1 z.2)) D (S ×ˢ U))
    (hq : ContMDiffOn (IP.prod (I.prod 𝓘(ℝ, negativeSpinors))) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : P × TotalSpace negativeSpinors C.negativeCore.Fiber =>
        (z.2.proj, q z.1 z.2.proj z.2.snd)) {z | (z.1, z.2.proj) ∈ D})
    (hqi : ContMDiffOn (IP.prod (I.prod 𝓘(ℝ, negativeSpinors))) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : P × (M × negativeSpinors) =>
        (⟨z.2.1, (q z.1 z.2.1).symm z.2.2⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber))
      {z | (z.1, z.2.1) ∈ D})
    (ha : ContMDiffOn IP 𝓘(ℝ, negativeSpinors) ∞ a S) (k : ℕ) :
    ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : P × M => (⟨z.2, bundleHeatCoefficientInCoordinates g A.negativeCovariantDerivative K
        (Φ z.1) (Ψ z.1) (J z.1) (fun y => (q z.1 y).symm.restrictScalars ℝ)
        (a z.1) k z.2⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) D := by
  have hT := contMDiffOn_parameterInverseCoframe_hom_of_map
    (fun p y => (q p y).restrictScalars ℝ) hqi
  have hTi := contMDiffOn_parameterCoframe_hom_of_map
    (fun p y => (q p y).restrictScalars ℝ) hq
  exact contMDiffOn_bundleHeatCoefficientInCoordinates_partial g A.negativeCovariantDerivative hcov hK
    (T := fun p y => (q p y).symm.restrictScalars ℝ) (a := a)
    hS hU hstar hD hΦ hΨ hJ hJpos hΦD hΨU hT hTi ha k

#check @originalNegativeParameterCoefficient_smooth
#print axioms originalNegativeParameterCoefficient_smooth

end IndexTheory.SpinCIndex.ProParameterCoefficientConsumer
