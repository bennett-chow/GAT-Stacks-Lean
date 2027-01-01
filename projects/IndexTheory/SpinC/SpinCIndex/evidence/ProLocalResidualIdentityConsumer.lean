import SpinCIndex.evidence.ProLocalParametrixResidualConsumer
import SpinCIndex.evidence.ProLocalNativeTransportConsumer
import IndexTheory.Analysis.BundleGaussianCutoff
import SpinCIndex.evidence.ProLocalGaussianSmoothConsumer
import SpinCIndex.evidence.ProLocalParametrixConsumer
import SpinCIndex.evidence.ProLocalParametrixTimeConsumer
import SpinCIndex.evidence.ProLocalParametrixDerivativeConsumer

/-! The actual finite parametrix residual retains EVERY cutoff term.

The proof identifies the existing P_N with the native polynomial multiplied
by its SAME cutoff, then uses the proved native transport cancellation.
Uniform estimates and global Dirac-square identification are not inferred. -/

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
namespace IndexTheory.SpinCIndex.ProLocalResidualIdentityConsumer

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

/-- Global equality of the EXISTING time-dependent parametrix with the
SAME native Gaussian polynomial times its original cutoff, for every real time. -/
theorem localPositiveParametrixTime_eq_cutoff_native
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (N : ℕ) (p : d.centerDomain × positiveSpinors) (t : ℝ) (y : M) :
    localPositiveParametrixTime d K N p t y = d.cutoff (p.1, y) •
      bundleGaussianPolynomial 4 (fun y => jointBranchPhase g hEnorm B ((p.1 : M), y))
        (localPositiveNativeCoefficient d K p.1 p.2) N t y := by
  unfold localPositiveParametrixTime bundleGaussianPolynomial
  simp_rw [← localPositiveNativeCoefficient_cutoff_eq d hcov hK p.1 p.2]
  simp only [Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  ring

/-- Exact actual residual on the retained chart: terminal source AND both
cutoff commutators. No transport equation or desired residual is a hypothesis. -/
theorem localPositiveParametrixResidual_on_chart
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (N : ℕ) (p : d.centerDomain × positiveSpinors) (t : positiveTimeDomain) {y : M} (hy : y ∈ (localFamilyChart d p.1).target) :
    let e := fun y => jointBranchPhase g hEnorm B ((p.1 : M), y)
    let χ := fun y => d.cutoff (p.1, y)
    let b := localPositiveNativeCoefficient d K p.1 p.2
    let G := bundleGaussianPolynomial 4 e b N (t : ℝ)
    localPositiveParametrixResidual d K N (p, t) y =
      χ y • ((-((4 * Real.pi * (t : ℝ)) ^ ((-4 : ℝ) / 2) * Real.exp (-e y / (2 * (t : ℝ)))) *
        (t : ℝ) ^ N) • (rawBundleConnLap g A.positiveCovariantDerivative (b N) y - K y (b N y))) -
      (2 : ℝ) • A.positiveCovariantDerivative G y (gradientFun g χ y) -
      laplacian (LeviCivita g) g χ y • G y := by
  let : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞ := hcov
  let e := fun y => jointBranchPhase g hEnorm B ((p.1 : M), y)
  let χ := fun y => d.cutoff (p.1, y)
  let b := localPositiveNativeCoefficient d K p.1 p.2
  have heOn : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ e (localFamilyChart d p.1).target :=
    (localFamily_phase_smooth d).comp
      ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      (fun z hz => by simpa [localFamilyChart_target] using hz)
  have he := (heOn.contMDiffAt ((localFamilyChart d p.1).open_target.mem_nhds hy)).of_le
    (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hχ : ContMDiffAt I 𝓘(ℝ, ℝ) 2 χ y :=
    ((d.cutoff_smooth.comp (contMDiff_const.prodMk contMDiff_id)).contMDiffAt).of_le (by simp)
  have hb (k : ℕ) (_hk : k ≤ N) : ContMDiffAt I (I.prod 𝓘(ℝ, positiveSpinors)) 2
      (fun z => (⟨z, b k z⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) y :=
    ((localPositiveNativeCoefficient_smooth d hcov hK p.1 p.2 k).contMDiffAt
      ((localFamilyChart d p.1).open_target.mem_nhds hy)).of_le (by simp)
  have htime (r : ℝ) : localPositiveParametrixTime d K N p r =
      fun z => χ z • bundleGaussianPolynomial 4 e b N r z :=
    funext (fun z => localPositiveParametrixTime_eq_cutoff_native d hcov hK N p r z)
  have hcut := bundleGaussianPolynomial_cutoff_residual g A.positiveCovariantDerivative
    K 4 e χ b N he hχ hb t.property
  have hnative := localPositiveNativeCoefficient_gaussian_residual d hcov hK p.1 p.2
    ((localFamilyChart d p.1).map_target hy) N t.property
  have hnative' : deriv (fun s => bundleGaussianPolynomial 4 e b N s y) (t : ℝ) -
      (rawBundleConnLap g A.positiveCovariantDerivative (bundleGaussianPolynomial 4 e b N t) y -
        K y (bundleGaussianPolynomial 4 e b N t y)) =
      (-((4 * Real.pi * (t : ℝ)) ^ ((-4 : ℝ) / 2) * Real.exp (-e y / (2 * (t : ℝ)))) * (t : ℝ) ^ N) •
        (rawBundleConnLap g A.positiveCovariantDerivative (b N) y - K y (b N y)) := by
    let R : M → Prop := fun z => deriv (fun s => bundleGaussianPolynomial 4 e b N s z) (t : ℝ) -
      (rawBundleConnLap g A.positiveCovariantDerivative (bundleGaussianPolynomial 4 e b N t) z -
        K z (bundleGaussianPolynomial 4 e b N t z)) =
      (-((4 * Real.pi * (t : ℝ)) ^ ((-4 : ℝ) / 2) * Real.exp (-e z / (2 * (t : ℝ)))) * (t : ℝ) ^ N) •
        (rawBundleConnLap g A.positiveCovariantDerivative (b N) z - K z (b N z))
    have hR : R (localFamilyChart d p.1 ((localFamilyChart d p.1).symm y)) := hnative
    exact (congrArg R ((localFamilyChart d p.1).right_inv hy)).mp hR
  rw [hnative'] at hcut
  rw [localPositiveParametrixResidual_eq_deriv_sub]
  simp_rw [htime]
  exact hcut

#check @localPositiveParametrixTime_eq_cutoff_native
#print axioms localPositiveParametrixTime_eq_cutoff_native
#check @localPositiveParametrixResidual_on_chart
#print axioms localPositiveParametrixResidual_on_chart

/-- Global equality of the EXISTING time-dependent parametrix with the
SAME native Gaussian polynomial times its original cutoff, for every real time. -/
theorem localNegativeParametrixTime_eq_cutoff_native
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (N : ℕ) (p : d.centerDomain × negativeSpinors) (t : ℝ) (y : M) :
    localNegativeParametrixTime d K N p t y = d.cutoff (p.1, y) •
      bundleGaussianPolynomial 4 (fun y => jointBranchPhase g hEnorm B ((p.1 : M), y))
        (localNegativeNativeCoefficient d K p.1 p.2) N t y := by
  unfold localNegativeParametrixTime bundleGaussianPolynomial
  simp_rw [← localNegativeNativeCoefficient_cutoff_eq d hcov hK p.1 p.2]
  simp only [Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  ring

/-- Exact actual residual on the retained chart: terminal source AND both
cutoff commutators. No transport equation or desired residual is a hypothesis. -/
theorem localNegativeParametrixResidual_on_chart
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (N : ℕ) (p : d.centerDomain × negativeSpinors) (t : positiveTimeDomain) {y : M} (hy : y ∈ (localFamilyChart d p.1).target) :
    let e := fun y => jointBranchPhase g hEnorm B ((p.1 : M), y)
    let χ := fun y => d.cutoff (p.1, y)
    let b := localNegativeNativeCoefficient d K p.1 p.2
    let G := bundleGaussianPolynomial 4 e b N (t : ℝ)
    localNegativeParametrixResidual d K N (p, t) y =
      χ y • ((-((4 * Real.pi * (t : ℝ)) ^ ((-4 : ℝ) / 2) * Real.exp (-e y / (2 * (t : ℝ)))) *
        (t : ℝ) ^ N) • (rawBundleConnLap g A.negativeCovariantDerivative (b N) y - K y (b N y))) -
      (2 : ℝ) • A.negativeCovariantDerivative G y (gradientFun g χ y) -
      laplacian (LeviCivita g) g χ y • G y := by
  let : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞ := hcov
  let e := fun y => jointBranchPhase g hEnorm B ((p.1 : M), y)
  let χ := fun y => d.cutoff (p.1, y)
  let b := localNegativeNativeCoefficient d K p.1 p.2
  have heOn : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ e (localFamilyChart d p.1).target :=
    (localFamily_phase_smooth d).comp
      ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
      (fun z hz => by simpa [localFamilyChart_target] using hz)
  have he := (heOn.contMDiffAt ((localFamilyChart d p.1).open_target.mem_nhds hy)).of_le
    (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hχ : ContMDiffAt I 𝓘(ℝ, ℝ) 2 χ y :=
    ((d.cutoff_smooth.comp (contMDiff_const.prodMk contMDiff_id)).contMDiffAt).of_le (by simp)
  have hb (k : ℕ) (_hk : k ≤ N) : ContMDiffAt I (I.prod 𝓘(ℝ, negativeSpinors)) 2
      (fun z => (⟨z, b k z⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) y :=
    ((localNegativeNativeCoefficient_smooth d hcov hK p.1 p.2 k).contMDiffAt
      ((localFamilyChart d p.1).open_target.mem_nhds hy)).of_le (by simp)
  have htime (r : ℝ) : localNegativeParametrixTime d K N p r =
      fun z => χ z • bundleGaussianPolynomial 4 e b N r z :=
    funext (fun z => localNegativeParametrixTime_eq_cutoff_native d hcov hK N p r z)
  have hcut := bundleGaussianPolynomial_cutoff_residual g A.negativeCovariantDerivative
    K 4 e χ b N he hχ hb t.property
  have hnative := localNegativeNativeCoefficient_gaussian_residual d hcov hK p.1 p.2
    ((localFamilyChart d p.1).map_target hy) N t.property
  have hnative' : deriv (fun s => bundleGaussianPolynomial 4 e b N s y) (t : ℝ) -
      (rawBundleConnLap g A.negativeCovariantDerivative (bundleGaussianPolynomial 4 e b N t) y -
        K y (bundleGaussianPolynomial 4 e b N t y)) =
      (-((4 * Real.pi * (t : ℝ)) ^ ((-4 : ℝ) / 2) * Real.exp (-e y / (2 * (t : ℝ)))) * (t : ℝ) ^ N) •
        (rawBundleConnLap g A.negativeCovariantDerivative (b N) y - K y (b N y)) := by
    let R : M → Prop := fun z => deriv (fun s => bundleGaussianPolynomial 4 e b N s z) (t : ℝ) -
      (rawBundleConnLap g A.negativeCovariantDerivative (bundleGaussianPolynomial 4 e b N t) z -
        K z (bundleGaussianPolynomial 4 e b N t z)) =
      (-((4 * Real.pi * (t : ℝ)) ^ ((-4 : ℝ) / 2) * Real.exp (-e z / (2 * (t : ℝ)))) * (t : ℝ) ^ N) •
        (rawBundleConnLap g A.negativeCovariantDerivative (b N) z - K z (b N z))
    have hR : R (localFamilyChart d p.1 ((localFamilyChart d p.1).symm y)) := hnative
    exact (congrArg R ((localFamilyChart d p.1).right_inv hy)).mp hR
  rw [hnative'] at hcut
  rw [localNegativeParametrixResidual_eq_deriv_sub]
  simp_rw [htime]
  exact hcut

#check @localNegativeParametrixTime_eq_cutoff_native
#print axioms localNegativeParametrixTime_eq_cutoff_native
#check @localNegativeParametrixResidual_on_chart
#print axioms localNegativeParametrixResidual_on_chart

end IndexTheory.SpinCIndex.ProLocalResidualIdentityConsumer
