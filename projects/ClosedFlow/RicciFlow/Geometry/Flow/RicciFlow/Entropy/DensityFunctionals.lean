/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.ConjugateExpectation
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity
import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.MetricShift
import DifferentialGeometry.Geometry.Connection.MetricTrace.Connection

/-! # Canonical density entropy functionals and the Ricci-Hessian square

N, A and W are actual density integrals with dimension finrank R E. The logarithmic
potential is the pinned Perelman potential. Probability normalization is explicit.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.PDE.RicciFlow
namespace DifferentialGeometry.PDE.RicciFlow.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Actual density representation of normalized Nash entropy. -/
def densityNashEntropy (g : SmoothRiemannianMetric I M) (tau : ℝ) (u : M → ℝ) : ℝ :=
  (∫ x, u x * perelmanPotential (Module.finrank ℝ E) tau u x
    ∂riemannianVolumeMeasure (I := I) (M := M) g) - (Module.finrank ℝ E : ℝ) / 2

/-- Actual density representation of Perelman's target energy. -/
def densityPerelmanEnergy (g : SmoothRiemannianMetric I M) (tau : ℝ) (u : M → ℝ) : ℝ :=
  ∫ x, u x * (normGradSqFun g (perelmanPotential (Module.finrank ℝ E) tau u) x +
    metricScalarAt g x) ∂riemannianVolumeMeasure (I := I) (M := M) g

/-- Actual density representation of Perelman's W entropy. -/
def densityWEntropy (g : SmoothRiemannianMetric I M) (tau : ℝ) (u : M → ℝ) : ℝ :=
  ∫ x, u x * (tau * (normGradSqFun g (perelmanPotential (Module.finrank ℝ E) tau u) x +
    metricScalarAt g x) + perelmanPotential (Module.finrank ℝ E) tau u x -
      (Module.finrank ℝ E : ℝ)) ∂riemannianVolumeMeasure (I := I) (M := M) g

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless] in
/-- Positive smooth densities have the canonical smooth logarithmic potential. -/
theorem perelmanPotential_contMDiff (n : ℕ) {tau : ℝ} (htau : 0 < tau)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    ContMDiff I 𝓘(ℝ) ∞ (perelmanPotential n tau u) := by
  intro x
  have hd := (hu.contMDiffAt (x := x)).div_const (perelmanDensityPrefactor n tau)
  exact ((Real.contDiffAt_log.2 (div_pos (hpos x) (prefactor_pos n htau)).ne').comp_contMDiffAt (f
    := fun y : M => u y / perelmanDensityPrefactor n tau) hd).neg

/-- The actual W functional splits into energy and normalized Nash entropy. -/
theorem densityWEntropy_eq (g : SmoothRiemannianMetric I M) {tau : ℝ} (htau : 0 < tau)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x)
    (hmass : (∫ x, u x ∂riemannianVolumeMeasure (I := I) (M := M) g) = 1) :
    densityWEntropy g tau u = tau * densityPerelmanEnergy g tau u +
      densityNashEntropy g tau u - (Module.finrank ℝ E : ℝ) / 2 := by
  let : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let n := Module.finrank ℝ E
  let f := perelmanPotential n tau u
  have hf := perelmanPotential_contMDiff n htau hu hpos
  have hq := normGradSqFun_contMDiff g hf
  have hR := metricScalar_smooth g
  have hiA := ((hu.mul (hq.add hR)).continuous).integrable_of_hasCompactSupport (μ :=
    riemannianVolumeMeasure (I := I) (M := M) g)
    (HasCompactSupport.of_compactSpace _)
  have hiN := ((hu.mul hf).continuous).integrable_of_hasCompactSupport (μ := riemannianVolumeMeasure
    (I := I) (M := M) g)
    (HasCompactSupport.of_compactSpace _)
  have hiu := hu.continuous.integrable_of_hasCompactSupport (μ := riemannianVolumeMeasure (I := I)
    (M := M) g) (HasCompactSupport.of_compactSpace _)
  unfold densityWEntropy densityPerelmanEnergy densityNashEntropy
  have he (x : M) : u x * (tau * (normGradSqFun g f x + metricScalarAt g x) + f x - (n: ℝ)) =
      tau * (u x * (normGradSqFun g f x + metricScalarAt g x)) + u x * f x - (n: ℝ) * u x := by ring
  change (∫ x, u x * (tau * (normGradSqFun g f x + metricScalarAt g x) + f x - (n: ℝ))
    ∂riemannianVolumeMeasure (I := I) (M := M) g) = _
  simp_rw [he]
  rw [integral_sub (f := fun x => tau * (u x * (normGradSqFun g f x + metricScalarAt g x)) + u x * f
    x) ((hiA.const_mul tau).add hiN) (hiu.const_mul (n: ℝ)),
    integral_add (f := fun x => tau * (u x * (normGradSqFun g f x + metricScalarAt g x))) (g := fun
      x => u x * f x) (hiA.const_mul tau) hiN, integral_const_mul, integral_const_mul, hmass]
  dsimp only [n]
  ring
omit [I.Boundaryless] in
/-- The density integral is precisely the pinned canonical W functional. -/
theorem densityWEntropy_eq_wFunctional
    (g : SmoothRiemannianMetric I M) {tau : ℝ} (htau : 0 < tau)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) :
    densityWEntropy g tau u = wFunctional
      (riemannianVolumeMeasure (I := I) (M := M) g) (Module.finrank ℝ E) tau
      (metricScalarAt g) (normGradSqFun g (perelmanPotential (Module.finrank ℝ E) tau u))
      (perelmanPotential (Module.finrank ℝ E) tau u) := by
  have hd := density_potential (Module.finrank ℝ E) u htau hpos
  have hm : AEMeasurable (fun x => ENNReal.ofReal
      (perelmanDensity (Module.finrank ℝ E) tau
        (perelmanPotential (Module.finrank ℝ E) tau u) x))
        (riemannianVolumeMeasure (I := I) (M := M) g) := by
    rw [hd]
    exact (ENNReal.continuous_ofReal.comp hu.continuous).aemeasurable
  rw [wFunctional_base _ _ _ _ _ _ htau.le hm, hd]
  unfold densityWEntropy
  apply integral_congr_ae
  filter_upwards with x
  unfold wEntropyBracket
  ring

/-- The integrated actual Ricci-Hessian square with an arbitrary metric shift.
The mass factor is explicit; no probability normalization is needed here. -/
theorem integral_density_ricciHessian_shift
    (g : SmoothRiemannianMetric I M) {tau : ℝ} (htau : 0 < tau)
    {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hpos : ∀ x, 0 < u x) (c : ℝ) :
    let f := perelmanPotential (Module.finrank ℝ E) tau u
    let hf := perelmanPotential_contMDiff (Module.finrank ℝ E) htau hu hpos
    let A := metricRicci g + hessianSec (metricCov g) (metricCov_smooth g) f hf
    (∫ x, u x * normSq0S g x 2 (A x - c • metricTensor0S g x)
      ∂riemannianVolumeMeasure (I := I) (M := M) g) =
    (∫ x, u x * normSq0S g x 2 (A x) ∂riemannianVolumeMeasure (I := I) (M := M) g) -
      2 * c * densityPerelmanEnergy g tau u + c ^ 2 * (Module.finrank ℝ E : ℝ)*
        (∫ x, u x ∂riemannianVolumeMeasure (I := I) (M := M) g) := by
  dsimp only
  let n := Module.finrank ℝ E
  let f := perelmanPotential n tau u
  have hf := perelmanPotential_contMDiff n htau hu hpos
  let A := metricRicci g + hessianSec (metricCov g) (metricCov_smooth g) f hf
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let L := laplacian (LeviCivita g) g f
  let q := normGradSqFun g f
  let R := metricScalarAt g
  have hL := contMDiff_laplacian_leviCivita g hf
  have hq := normGradSqFun_contMDiff g hf
  have hR := metricScalar_smooth g
  have hiL : Integrable (fun x => u x * L x) μ :=
    (hu.mul hL).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiq : Integrable (fun x => u x * q x) μ :=
    (hu.mul hq).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiR : Integrable (fun x => u x * R x) μ :=
    (hu.mul hR).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hiA : Integrable (fun x => u x * normSq0S g x 2 (A x)) μ :=
    (hu.mul (DifferentialGeometry.Tensor.RSTensor.normSq02_smooth g
      A)).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hiu : Integrable u μ :=
    hu.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have htrace (x : M) : metricTracePair0SAt g (A x) = R x + L x := by
    change metricTracePair0SAt g (metricRicciAt g x+
      hessianSec (metricCov g) (metricCov_smooth g) f hf x) = _
    rw [metricTracePair0SAt_add]
    have hh := (scalarLap_smooth (metricCov g) (metricCov_smooth g) g
      (leviCivitaConnectionOfMetric_isMetricCompatible g) f hf).eq_trace (x := x)
    change L x = metricTracePair0SAt g _ at hh
    rw [← hh]
    rfl
  have hIBP : (∫ x, u x * L x ∂μ) = ∫ x, u x * q x ∂μ :=
    integral_density_laplacian_potential g n htau hu hpos hf
  have hRL : (∫ x, u x * (R x + L x) ∂μ) = densityPerelmanEnergy g tau u := by
    unfold densityPerelmanEnergy
    change _ = ∫ x, u x * (q x + R x) ∂μ
    simp_rw [mul_add]
    rw [integral_add hiR hiL, integral_add hiq hiR, hIBP, add_comm]
  have hiRL : Integrable (fun x => u x * (R x + L x)) μ := by
    exact (hiR.add hiL).congr (Eventually.of_forall fun x => by dsimp; ring)
  change (∫ x, u x * normSq0S g x 2 (A x - c • metricTensor0S g x) ∂μ) = _
  calc
    _ = ∫ x, (u x * normSq0S g x 2 (A x) - 2 * c * (u x * (R x + L x)))+
        (c ^ 2 * (n: ℝ)) * u x ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [normSq0S_sub_smul_metricTensor0S, htrace]
      ring
    _ = _ := by
      rw [integral_add (f := fun x => u x * normSq0S g x 2 (A x) - 2 * c * (u x * (R x + L x)))
        (hiA.sub (hiRL.const_mul (2 * c))) (hiu.const_mul _),
        integral_sub hiA (hiRL.const_mul (2 * c)), integral_const_mul, integral_const_mul, hRL]

end DifferentialGeometry.PDE.RicciFlow.Entropy
