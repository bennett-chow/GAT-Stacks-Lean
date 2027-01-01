import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.IntegrationByParts.Divergence
import DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.Pairing
import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.Agreement.Tensor0SRSCovariantDerivativeAgreement
import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.Agreement.Nabla0SFunAgreement
import DifferentialGeometry.Geometry.Operator.CovariantTensor
import DifferentialGeometry.Geometry.Operator.MetricTraceOrthonormalFrame
import DifferentialGeometry.Analysis.Calculus.CompactSupportSection

/-! # Compact boundaryless tensor divergence integration

The unit-scalar tensor lifts and their derivative agreements follow the upstream
weighted-divergence adapters, here using only a normed model space.
-/

open DifferentialGeometry.TensorMetric (tensorInnerPointwise tensorInnerPointwise_add_left
  tensorInnerPointwise_eq_inner0S tensorInnerPointwise_smul_left tensorInnerPointwise_symm)


noncomputable section
set_option autoImplicit false

namespace IndexTheory
open DifferentialGeometry DifferentialGeometry.Analysis.Elliptic

open Bundle Manifold MeasureTheory Set Filter
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.TensorRSNabla DifferentialGeometry.PDE.RicciFlow
open scoped Manifold Topology ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

private theorem covariant_derivative_lift_unit (g : SmoothRiemannianMetric I M)
    {s : ℕ} (T : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) s)
    (x : M) (v : TangentSpace I x) (slots : Fin s → TangentSpace I x) :
    (tensorRSCovariantDerivative I M 0 s (LeviCivita (I := I) g)
      (fun y => unitScalarRSLiftCₛ (I := I) T y) x v)
      (unitZeroSec (I := I) x) slots =
        metricNabla0S (I := I) g T x (Fin.cons v slots) := by
  rw [← tensor0SCovariantDerivative_eq_tensorRSCovariantDerivative (I := I) g s T x v]
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x v
  subst hX
  rw [← nabla0SFun_eq_tensor0SCovariantDerivative (I := I) g s X T x]
  exact (totalNabla0SFun_apply_section (I := I) s (LeviCivita (I := I) g)
    X T x slots).symm

private theorem covariant_derivative_unit_of_eventuallyEq
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (T : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) s)
    (Tc : Cₛ^∞⟮I; TensorRSModel 0 s ℝ E, fun y : M => TensorRSSpace 0 s I y⟯)
    {x : M} (h : ∀ᶠ y in 𝓝 x, Tc y = unitScalarRSLiftCₛ (I := I) T y)
    (v : TangentSpace I x) (slots : Fin s → TangentSpace I x) :
    (tensorRSCovariantDerivative I M 0 s (LeviCivita (I := I) g) Tc x v)
      (unitZeroSec (I := I) x) slots =
        metricNabla0S (I := I) g T x (Fin.cons v slots) := by
  rw [tensorRSCovariantDerivative_congr_of_eventuallyEq (I := I) g 0 s h
    (Tc.contMDiff.mdifferentiableAt (by simp))
    ((unitScalarRSLiftCₛ (I := I) T).contMDiff.mdifferentiableAt (by simp))]
  exact covariant_derivative_lift_unit g T x v slots


private theorem covGrad_unit_of_eventuallyEq
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (T : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) s)
    (Tc : SmoothCcTensor g 0 s)
    {x : M} (h : ∀ᶠ y in 𝓝 x, Tc.toSection y = unitScalarRSLiftCₛ (I := I) T y) :
    (covGrad (I := I) g 0 s Tc).toSection x (unitZeroSec (I := I) x) =
      metricNabla0S (I := I) g T x := by
  apply tensor0SSpace_ext
  intro slots
  rw [covGrad_toSection_apply]
  change Tensor0SSpace.eval
    ((covGradBundleEquiv (I := I) 0 s x
      (tensorRSCovariantDerivative I M 0 s (LeviCivita (I := I) g) Tc.toSection x))
      (unitZeroSec (I := I) x)) slots = _
  rw [covGradBundleEquiv_apply_eval]
  have hv := covariant_derivative_unit_of_eventuallyEq g T Tc.toSection h
    (slots 0) (Matrix.vecTail slots)
  change (((tensorRSCovariantDerivative I M 0 s (LeviCivita (I := I) g)
    Tc.toSection x) (slots 0)) (unitZeroSec (I := I) x)) (Matrix.vecTail slots) = _
  rw [hv]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [Matrix.vecTail]

variable [NeZero (Module.finrank ℝ E)]

private theorem covDivergence_unit_of_eventuallyEq
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (V : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) (s + 1))
    (Vc : SmoothCcTensor g 0 (s + 1))
    {x : M} (h : ∀ᶠ y in 𝓝 x, Vc.toSection y = unitScalarRSLiftCₛ (I := I) V y) :
    (covDivergence (I := I) g s Vc).toSection x (unitZeroSec (I := I) x) =
      covDiv0SField (I := I) g V x := by
  classical
  apply tensor0SSpace_ext
  intro slots
  rw [covDiv0SField, metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_smoothOrthoFrame]
  change ((∑ i : Fin (Module.finrank ℝ E),
    covDivergenceBilinear (I := I) g s Vc x
      (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x i x))
      (unitZeroSec (I := I) x)) slots = _
  rw [sum_apply, Tensor0SSpace.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hsmooth := (smoothOrthoFrame_smooth (I := I) g x i).contMDiffAt.mdifferentiableAt (x := x)
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  rw [codiffPsi_apply (I := I) g s Vc x hsmooth hsmooth]
  exact covariant_derivative_unit_of_eventuallyEq g V Vc.toSection h
    (smoothOrthoFrame (I := I) g x i x)
    (Fin.cons (smoothOrthoFrame (I := I) g x i x) slots)

variable [CompactSpace M]

/-- Covariant divergence and negative covariant derivative are formal adjoints
on a compact boundaryless manifold, in every covariant tensor rank. -/
theorem integral_covDiv0SField_eq_neg_metricNabla0S
    (g : SmoothRiemannianMetric I M) (s : ℕ)
    (T : Tensor0SField (I := I) (M := M) (n := ∞) s)
    (V : Tensor0SField (I := I) (M := M) (n := ∞) (s + 1)) :
    (∫ x, inner0S g x s (covDiv0SField g V x) (T x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)) =
      -(∫ x, inner0S g x (s + 1) (metricNabla0S g T x) (V x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g)) := by
  let Tc : SmoothCcTensor g 0 s :=
    ⟨unitScalarRSLiftCₛ (I := I) T, HasCompactSupport.of_compactSpace _⟩
  let Vc : SmoothCcTensor g 0 (s + 1) :=
    ⟨unitScalarRSLiftCₛ (I := I) V, HasCompactSupport.of_compactSpace _⟩
  have hT (x : M) : ∀ᶠ y in 𝓝 x, Tc.toSection y = unitScalarRSLiftCₛ (I := I) T y :=
    Filter.Eventually.of_forall (fun _ => rfl)
  have hV (x : M) : ∀ᶠ y in 𝓝 x, Vc.toSection y = unitScalarRSLiftCₛ (I := I) V y :=
    Filter.Eventually.of_forall (fun _ => rfl)
  have hgrad (x : M) : tensorInnerPointwise g 0 (s + 1) x
      ((covGrad g 0 s Tc).toFun x) (Vc.toFun x) =
        inner0S g x (s + 1) (metricNabla0S g T x) (V x) := by
    rw [SmoothCcTensor.toFun_apply, SmoothCcTensor.toFun_apply,
      tensorInnerPointwise_eq_inner0S, covGrad_unit_of_eventuallyEq g T Tc (hT x)]
    change inner0S g x (s + 1) _ ((unitScalarRSLiftCₛ (I := I) V x) _) = _
    rw [unitScalarRSLiftCₛ_apply, unitScalarRSLiftSection_apply_unit]
  have hdiv (x : M) : tensorInnerPointwise g 0 s x
      (Tc.toFun x) ((covDivergence g s Vc).toFun x) =
        inner0S g x s (covDiv0SField g V x) (T x) := by
    rw [SmoothCcTensor.toFun_apply, SmoothCcTensor.toFun_apply,
      tensorInnerPointwise_eq_inner0S, covDivergence_unit_of_eventuallyEq g V Vc (hV x)]
    change inner0S g x s ((unitScalarRSLiftCₛ (I := I) T x) _) _ = _
    rw [unitScalarRSLiftCₛ_apply, unitScalarRSLiftSection_apply_unit]
    exact inner0S_symm g x _ _
  have h := tensorL2Inner_covGrad_eq_neg_tensorL2Inner_covDivergence g s Tc Vc
  unfold tensorL2Inner at h
  simp_rw [hgrad, hdiv] at h
  linarith

end IndexTheory
