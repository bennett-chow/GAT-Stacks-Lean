import SpinCIndex.evidence.ProLocalResidualIdentityConsumer
import SpinCIndex.evidence.ProLocalResidualSupportConsumer
import SpinCIndex.evidence.ProLocalTerminalAmplitudeConsumer
import SpinCIndex.evidence.ProLocalCommutatorAmplitudeConsumer
import SpinCIndex.evidence.ProLocalPhaseAmplitudeConsumer
import SpinCIndex.evidence.ProGaussianCommutatorAssemblyConsumer
noncomputable section
open Bundle DifferentialGeometry Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProMetricCoframeFamilyConsumer
open IndexTheory.SpinCIndex.ProFramedBranchConsumer
open IndexTheory.SpinCIndex.ProFramedDensityConsumer
open IndexTheory.SpinCIndex.ProFramedParameterConsumer
open IndexTheory.SpinCIndex.ProOriginalCoordinateFamilyConsumer
open scoped Manifold ContDiff Topology
open IndexTheory.SpinCIndex.ProOriginalFramedFamilyConsumer
open IndexTheory.SpinCIndex.ProOpenParameterCutoffConsumer
open IndexTheory.SpinCIndex.ProOriginalLocalFamilyConsumer
open IndexTheory.SpinCIndex.ProLocalFamilyDataConsumer
open IndexTheory.SpinCIndex.ProLocalFrameDataConsumer
open IndexTheory.SpinCIndex.ProOpenCoefficientConsumer
open IndexTheory.SpinCIndex.ProJointSmoothL2Consumer
open IndexTheory.Index.HermitianSectionL2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.HeatEquation MeasureTheory
open Filter DifferentialGeometry.Geometry.Connection
open IndexTheory.SpinCIndex.ProLocalCoefficientDataConsumer
open IndexTheory.SpinCIndex.ProLocalSourceParameterConsumer
open IndexTheory.SpinCIndex.ProLocalCompactGeometryConsumer
open IndexTheory.SpinCIndex.ProFramedPhaseConsumer
open IndexTheory.SpinCIndex.ProCutoffPhaseGapConsumer
open IndexTheory.SpinCIndex.ProSupportedSectionConsumer
open IndexTheory.SpinCIndex.FamilyCutoffProbe
open IndexTheory.SpinCIndex.ProLocalGaussianSmoothConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixTimeConsumer
open IndexTheory.SpinCIndex.ProJointL2ContinuityConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixDerivativeConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixResidualConsumer
open IndexTheory.SpinCIndex.ProLocalNativeTransportConsumer
open IndexTheory.SpinCIndex.ProLocalNativeCoefficientConsumer
open IndexTheory.SpinCIndex.ProLocalChartConsumer
open DifferentialGeometry.Geometry.Operator
open IndexTheory.SpinCIndex.ProLocalResidualIdentityConsumer
open IndexTheory.SpinCIndex.ProLocalResidualSupportConsumer
open IndexTheory.SpinCIndex.ProLocalTerminalAmplitudeConsumer
open IndexTheory.SpinCIndex.ProLocalCommutatorAmplitudeConsumer
open IndexTheory.SpinCIndex.ProLocalPhaseAmplitudeConsumer
open IndexTheory.SpinCIndex.ProGaussianCommutatorAssemblyConsumer
namespace IndexTheory.SpinCIndex.ProLocalResidualAssemblyConsumer

private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
private local instance : NeZero (Module.finrank ℝ Model4) := ⟨by simp [Model4]⟩
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun p : M => TangentSpace I p)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle Model4 (fun p : M => TangentSpace I p)]
  (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
  (q : ∀ p, MetricTangentCoframe g p) {c : M}
  (B : DiagonalInverseBranch g hEnorm c)
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)


variable {g hEnorm q B A} {i : ι}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local instance : FiniteDimensional ℝ positiveSpinors := FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors := FiniteDimensional.trans ℝ ℂ negativeSpinors


/-- The independently defined actual residual, globally collected into its
terminal, cutoff and phase amplitudes. All finite coefficients and signs remain. -/
theorem localPositiveParametrixResidual_amplitude_expansion
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (N : ℕ) (p : d.centerDomain × positiveSpinors) (t : positiveTimeDomain) (y : M) :
    let e := jointBranchPhase g hEnorm B ((p.1 : M), y)
    let pref := (4 * Real.pi * (t : ℝ)) ^ ((-4 : ℝ) / 2)
    localPositiveParametrixResidual d K N (p, t) y =
      (-pref * (t : ℝ)^N) •
        (Real.exp (-e / (2 * (t : ℝ))) • localPositiveTerminalAmplitude d K N p y) +
      ∑ k ∈ Finset.range (N + 1), (pref * (t : ℝ)^k) •
        (Real.exp (-e / (2 * (t : ℝ))) • localPositiveCutoffCommutatorAmplitude d K k p y +
          ((t : ℝ)⁻¹ * Real.exp (-e / (2 * (t : ℝ)))) •
            localPositivePhaseAmplitude d K k p y) := by
  by_cases hy : ((p.1 : M), y) ∈ d.outputDomain
  · have hyn : y ∈ (localFamilyChart d p.1).target := by
      rw [localFamilyChart_target]
      exact hy
    let e := fun z => jointBranchPhase g hEnorm B ((p.1 : M), z)
    let χ := fun z => d.cutoff (p.1, z)
    let b := localPositiveNativeCoefficient d K p.1 p.2
    let G := bundleGaussianPolynomial 4 e b N (t : ℝ)
    let pref := (4 * Real.pi * (t : ℝ)) ^ ((-4 : ℝ) / 2)
    have heOn : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ e (localFamilyChart d p.1).target :=
      (localFamily_phase_smooth d).comp
        ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
        (fun z hz => by simpa [localFamilyChart_target] using hz)
    have he : ContMDiffAt I 𝓘(ℝ, ℝ) 2 e y :=
      (heOn.contMDiffAt ((localFamilyChart d p.1).open_target.mem_nhds hyn)).of_le (by simp)
    have hb (k : ℕ) (_hk : k ≤ N) : ContMDiffAt I (I.prod 𝓘(ℝ, positiveSpinors)) 2
        (fun z => (⟨z, b k z⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) y :=
      ((localPositiveNativeCoefficient_smooth d hcov hK p.1 p.2 k).contMDiffAt
        ((localFamilyChart d p.1).open_target.mem_nhds hyn)).of_le (by simp)
    have hg := gaussianPolynomial_cutoff_terms g A.positiveCovariantDerivative
      (χ := χ) b N he hb (t : ℝ)
    have hr := localPositiveParametrixResidual_on_chart d hcov hK N p t hyn
    change localPositiveParametrixResidual d K N (p, t) y =
      χ y • ((-(pref * Real.exp (-e y / (2 * (t : ℝ))))) * (t : ℝ)^N) •
        (rawBundleConnLap g A.positiveCovariantDerivative (b N) y - K y (b N y)) -
      (2 : ℝ) • A.positiveCovariantDerivative G y (gradientFun g χ y) -
      laplacian (LeviCivita g) g χ y • G y at hr
    rw [hr]
    change _ = (-pref * (t : ℝ)^N) •
      (Real.exp (-e y / (2 * (t : ℝ))) • localPositiveTerminalAmplitude d K N p y) + _
    calc
      _ = (-pref * (t : ℝ)^N) •
          (Real.exp (-e y / (2 * (t : ℝ))) • localPositiveTerminalAmplitude d K N p y) +
          ((-2 : ℝ) • A.positiveCovariantDerivative G y (gradientFun g χ y) -
            laplacian (LeviCivita g) g χ y • G y) := by
        unfold localPositiveTerminalAmplitude
        change _ = (-pref * (t : ℝ)^N) •
          (Real.exp (-e y / (2 * (t : ℝ))) • (χ y •
            (rawBundleConnLap g A.positiveCovariantDerivative (b N) y - K y (b N y)))) + _
        module
      _ = _ := by rw [hg]; rfl
  · have hout : (p.1, y) ∉ tsupport d.cutoff := fun hs => hy (d.cutoff_domain hs)
    have hzero := family_cutoff_slice_eventually_zero d.cutoff hout
    have hder := laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g hzero
    have hr := localPositiveParametrixResidual_iterate_eq_zero_outside d hcov K N 0 (p, t) hy
    simp only [Function.iterate_zero, id_eq] at hr
    simp only [hr, localPositiveTerminalAmplitude, localPositiveCutoffCommutatorAmplitude,
      localPositivePhaseAmplitude, hzero.self_of_nhds, hder.1, hder.2,
      map_zero, zero_smul, smul_zero, sub_zero, add_zero, Finset.sum_const_zero]

#check @localPositiveParametrixResidual_amplitude_expansion
#print axioms localPositiveParametrixResidual_amplitude_expansion

/-- The independently defined actual residual, globally collected into its
terminal, cutoff and phase amplitudes. All finite coefficients and signs remain. -/
theorem localNegativeParametrixResidual_amplitude_expansion
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (N : ℕ) (p : d.centerDomain × negativeSpinors) (t : positiveTimeDomain) (y : M) :
    let e := jointBranchPhase g hEnorm B ((p.1 : M), y)
    let pref := (4 * Real.pi * (t : ℝ)) ^ ((-4 : ℝ) / 2)
    localNegativeParametrixResidual d K N (p, t) y =
      (-pref * (t : ℝ)^N) •
        (Real.exp (-e / (2 * (t : ℝ))) • localNegativeTerminalAmplitude d K N p y) +
      ∑ k ∈ Finset.range (N + 1), (pref * (t : ℝ)^k) •
        (Real.exp (-e / (2 * (t : ℝ))) • localNegativeCutoffCommutatorAmplitude d K k p y +
          ((t : ℝ)⁻¹ * Real.exp (-e / (2 * (t : ℝ)))) •
            localNegativePhaseAmplitude d K k p y) := by
  by_cases hy : ((p.1 : M), y) ∈ d.outputDomain
  · have hyn : y ∈ (localFamilyChart d p.1).target := by
      rw [localFamilyChart_target]
      exact hy
    let e := fun z => jointBranchPhase g hEnorm B ((p.1 : M), z)
    let χ := fun z => d.cutoff (p.1, z)
    let b := localNegativeNativeCoefficient d K p.1 p.2
    let G := bundleGaussianPolynomial 4 e b N (t : ℝ)
    let pref := (4 * Real.pi * (t : ℝ)) ^ ((-4 : ℝ) / 2)
    have heOn : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ e (localFamilyChart d p.1).target :=
      (localFamily_phase_smooth d).comp
        ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
        (fun z hz => by simpa [localFamilyChart_target] using hz)
    have he : ContMDiffAt I 𝓘(ℝ, ℝ) 2 e y :=
      (heOn.contMDiffAt ((localFamilyChart d p.1).open_target.mem_nhds hyn)).of_le (by simp)
    have hb (k : ℕ) (_hk : k ≤ N) : ContMDiffAt I (I.prod 𝓘(ℝ, negativeSpinors)) 2
        (fun z => (⟨z, b k z⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) y :=
      ((localNegativeNativeCoefficient_smooth d hcov hK p.1 p.2 k).contMDiffAt
        ((localFamilyChart d p.1).open_target.mem_nhds hyn)).of_le (by simp)
    have hg := gaussianPolynomial_cutoff_terms g A.negativeCovariantDerivative
      (χ := χ) b N he hb (t : ℝ)
    have hr := localNegativeParametrixResidual_on_chart d hcov hK N p t hyn
    change localNegativeParametrixResidual d K N (p, t) y =
      χ y • ((-(pref * Real.exp (-e y / (2 * (t : ℝ))))) * (t : ℝ)^N) •
        (rawBundleConnLap g A.negativeCovariantDerivative (b N) y - K y (b N y)) -
      (2 : ℝ) • A.negativeCovariantDerivative G y (gradientFun g χ y) -
      laplacian (LeviCivita g) g χ y • G y at hr
    rw [hr]
    change _ = (-pref * (t : ℝ)^N) •
      (Real.exp (-e y / (2 * (t : ℝ))) • localNegativeTerminalAmplitude d K N p y) + _
    calc
      _ = (-pref * (t : ℝ)^N) •
          (Real.exp (-e y / (2 * (t : ℝ))) • localNegativeTerminalAmplitude d K N p y) +
          ((-2 : ℝ) • A.negativeCovariantDerivative G y (gradientFun g χ y) -
            laplacian (LeviCivita g) g χ y • G y) := by
        unfold localNegativeTerminalAmplitude
        change _ = (-pref * (t : ℝ)^N) •
          (Real.exp (-e y / (2 * (t : ℝ))) • (χ y •
            (rawBundleConnLap g A.negativeCovariantDerivative (b N) y - K y (b N y)))) + _
        module
      _ = _ := by rw [hg]; rfl
  · have hout : (p.1, y) ∉ tsupport d.cutoff := fun hs => hy (d.cutoff_domain hs)
    have hzero := family_cutoff_slice_eventually_zero d.cutoff hout
    have hder := laplacian_gradient_eq_zero_of_eventuallyEq_const (LeviCivita g) g hzero
    have hr := localNegativeParametrixResidual_iterate_eq_zero_outside d hcov K N 0 (p, t) hy
    simp only [Function.iterate_zero, id_eq] at hr
    simp only [hr, localNegativeTerminalAmplitude, localNegativeCutoffCommutatorAmplitude,
      localNegativePhaseAmplitude, hzero.self_of_nhds, hder.1, hder.2,
      map_zero, zero_smul, smul_zero, sub_zero, add_zero, Finset.sum_const_zero]

#check @localNegativeParametrixResidual_amplitude_expansion
#print axioms localNegativeParametrixResidual_amplitude_expansion

end IndexTheory.SpinCIndex.ProLocalResidualAssemblyConsumer
