/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.HeatTensors.HodgeFixedBundleEnergy
import RicciFlow.Analysis.Integration.FiniteDimensionalOperator

/-! The source cotangent endomorphism of the parallel-transport tensor
is the actual Bochner integral of P composed with its geometric adjoint. -/

noncomputable section
open Set Bundle MeasureTheory DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2
open RicciFlow.Analysis RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Operator
open RicciFlow.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff InnerProductSpace

namespace RicciFlow.HeatTensors

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s < t)
  (hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun z : M × ℝ => (⟨z.1, (g z.2).inner z.1⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (univ ×ˢ Icc s t))
  (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s t) r)
  {K : KernelFunction M} (hK : IsEvolvingHeatKernel g s t K)

@[reducible] private local instance (x : M) : NormedAddCommGroup (Tensor0SSpace 1 I x) :=
  tensor0SSpaceNormedAddCommGroup 1 x
@[reducible] private local instance (x : M) : NormedSpace ℝ (Tensor0SSpace 1 I x) :=
  tensor0SSpaceNormedSpace 1 x
@[reducible] private local instance (x : M) : TopologicalSpace (Tensor0SSpace 1 I x) :=
  (tensor0SSpaceNormedAddCommGroup 1 x).toUniformSpace.toTopologicalSpace

@[reducible] private local instance (x : M) :
    NormedAddCommGroup (Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x) :=
  ContinuousLinearMap.toNormedAddCommGroup
@[reducible] private local instance (x : M) :
    NormedSpace ℝ (Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x) :=
  ContinuousLinearMap.toNormedSpace
@[reducible] private local instance (x : M) :
    TopologicalSpace (Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x) :=
  (ContinuousLinearMap.toNormedAddCommGroup :
    NormedAddCommGroup (Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x)).toUniformSpace
      |>.toTopologicalSpace

private def evaluateCovector (x : M) :
    Tensor0SField (I := I) (M := M) ∞ 1 →ₗ[ℝ] Tensor0SSpace 1 I x where
  toFun η := η x
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- The actual cotangent energy operator applies Hodge heat to the
smooth target form of the metric-raised input covector. The integral
and Gram identities below identify it with the stated transport tensor. -/
def hodgeHeatCovectorOperator (x : M) : Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x :=
  LinearMap.toContinuousLinearMap
    ((evaluateCovector x).comp ((oneFormHeatMap g hst hg hflow).comp
      ((oneFormHeatTargetForm g hst hg hflow hK x).comp (cotangentSharpLinear (g t) x))))

/-- Evaluation uses the actual Hodge propagator and the actual smooth target form. -/
theorem hodgeHeatCovectorOperator_apply (x : M) (a : Tensor0SSpace 1 I x) :
    hodgeHeatCovectorOperator g hst hg hflow hK x a =
      oneFormHeatMap g hst hg hflow
        (oneFormHeatTargetForm g hst hg hflow hK x (cotangentSharp (g t) x a)) x := rfl

/-- The actual pointwise covariance endomorphism P P*. Rebundling its
linear map selects the standard operator topology on the fixed source fiber. -/
def hodgeHeatKernelCovariance (x y : M) : Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x :=
  LinearMap.toContinuousLinearMap
    ((oneFormHeatNormalizedKernel g hst hg hflow K x y).toLinearMap.comp
      (oneFormHeatNormalizedKernelAdjoint g hst hg hflow hK x y).toLinearMap)

/-- The covariance map is exactly composition of the two actual kernel maps. -/
theorem hodgeHeatKernelCovariance_apply (x y : M) (a : Tensor0SSpace 1 I x) :
    hodgeHeatKernelCovariance g hst hg hflow hK x y a =
      oneFormHeatNormalizedKernel g hst hg hflow K x y
        (oneFormHeatNormalizedKernelAdjoint g hst hg hflow hK x y a) := rfl

/-- The pointwise covariance operators form a Bochner-integrable function
with values in the endomorphisms of the fixed terminal cotangent fiber. -/
theorem hodgeHeatKernelCovariance_integrable (x : M) :
    Integrable (hodgeHeatKernelCovariance g hst hg hflow hK x)
      (conjugateKernelMeasure g K t x s) := by
  apply (integrable_operator_iff_eval _).2
  intro a
  have hi := oneFormHeatNormalizedKernel_integrand_integrable g hst hg hflow hK x
    (oneFormHeatTargetForm g hst hg hflow hK x (cotangentSharp (g t) x a))
  exact hi.congr (Filter.Eventually.of_forall (fun _ => rfl))

/-- The actual cotangent operator is exactly the Bochner integral of
P times its geometric adjoint, as an equality of continuous linear maps. -/
theorem hodgeHeatCovectorOperator_eq_integral (x : M) :
    hodgeHeatCovectorOperator g hst hg hflow hK x =
      ∫ y, hodgeHeatKernelCovariance g hst hg hflow hK x y
        ∂conjugateKernelMeasure g K t x s := by
  apply ContinuousLinearMap.ext
  intro a
  rw [ContinuousLinearMap.integral_apply (hodgeHeatKernelCovariance_integrable g hst hg hflow hK x)]
  exact (oneFormHeatNormalizedKernel_integral g hst hg hflow hK x
    (oneFormHeatTargetForm g hst hg hflow hK x (cotangentSharp (g t) x a))).symm

/-- Its metric pairing is precisely the established energy form, under
the musical identification of source covectors and source vectors. -/
theorem hodgeHeatCovectorOperator_pairing (x : M) (a b : Tensor0SSpace 1 I x) :
    inner0S (g t) x 1 (hodgeHeatCovectorOperator g hst hg hflow hK x a) b =
      hodgeHeatEnergyForm g hst hg hflow hK x
        (cotangentSharp (g t) x a) (cotangentSharp (g t) x b) := by
  rw [inner0S_one_eq_eval_sharp_right, cotangentToDual_apply,
    hodgeHeatCovectorOperator_apply,
    ← oneFormHeatTargetForm_pairing g hst hg hflow hK x (cotangentSharp (g t) x b),
    hodgeHeatEnergyForm_eq_integral_target]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => inner0S_symm (g s) y _ _)

/-- Pulling the covector operator back by the terminal metric dual gives
exactly the tensor A on the same tangent space as Fisher and Wasserstein. -/
theorem hodgeHeatCovectorOperator_flat_pairing (x : M) (v w : TangentSpace I x) :
    inner0S (g t) x 1
      (hodgeHeatCovectorOperator g hst hg hflow hK x
        (dualToCotangent (tangentFlatLinear (g t) x v)))
      (dualToCotangent (tangentFlatLinear (g t) x w)) =
        hodgeHeatEnergyForm g hst hg hflow hK x v w := by
  rw [hodgeHeatCovectorOperator_pairing, cotangentSharp_dualToCotangent_tangentFlat,
    cotangentSharp_dualToCotangent_tangentFlat]

/-- The actual source cotangent operator is self-adjoint for g(t). -/
theorem hodgeHeatCovectorOperator_selfAdjoint (x : M) (a b : Tensor0SSpace 1 I x) :
    inner0S (g t) x 1 (hodgeHeatCovectorOperator g hst hg hflow hK x a) b =
      inner0S (g t) x 1 a (hodgeHeatCovectorOperator g hst hg hflow hK x b) := by
  rw [inner0S_symm (g t) x a, hodgeHeatCovectorOperator_pairing,
    hodgeHeatCovectorOperator_pairing]
  exact (hodgeHeatEnergyForm_isPosSemidef g hst hg hflow hK x).isSymm.eq _ _

/-- The quadratic-form operator inequalities 0 <= A <= Id hold for the
actual terminal cotangent metric in every dimension and without Ricci sign. -/
theorem hodgeHeatCovectorOperator_bounds (x : M) (a : Tensor0SSpace 1 I x) :
    0 ≤ inner0S (g t) x 1 (hodgeHeatCovectorOperator g hst hg hflow hK x a) a ∧
      inner0S (g t) x 1 (hodgeHeatCovectorOperator g hst hg hflow hK x a) a ≤
        normSq0S (g t) x 1 a := by
  rw [hodgeHeatCovectorOperator_pairing, normSq0S_eq_inner,
    inner0S_one_eq_cotangent, cotangentInner_eq_sharp]
  exact hodgeHeatEnergyForm_bounds g hst hg hflow hK x (cotangentSharp (g t) x a)

/-- The constructed fixed-bundle identifications cancel before integration:
the two pointwise covariance endomorphisms are the same actual source map. -/
theorem hodgeHeatFixedBundleKernelCovariance_eq (x y : M) :
    (oneFormHeatFixedBundleNormalizedKernel g hst hg hflow K x y).comp
      (oneFormHeatFixedBundleNormalizedKernelAdjoint g hst hg hflow hK x y) =
    (oneFormHeatNormalizedKernel g hst hg hflow K x y).comp
      (oneFormHeatNormalizedKernelAdjoint g hst hg hflow hK x y) := by
  apply ContinuousLinearMap.ext
  intro a
  change oneFormHeatNormalizedKernel g hst hg hflow K x y
    ((RicciFlow.Geometry.Flow.ricciFlowCovectorGauge g hst.le
      (hg.comp (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ hp => ⟨hp.2, hp.1⟩)) hflow s y)
      ((RicciFlow.Geometry.Flow.ricciFlowCovectorGauge g hst.le
        (hg.comp (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun _ hp => ⟨hp.2, hp.1⟩))
        hflow s y).symm (oneFormHeatNormalizedKernelAdjoint g hst hg hflow hK x y a))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- The pointwise covariance map is equally P P* in the constructed
fixed metric bundle, with no residual initial-fiber gauge factor. -/
theorem hodgeHeatKernelCovariance_eq_fixedBundle (x y : M) :
    hodgeHeatKernelCovariance g hst hg hflow hK x y =
      (oneFormHeatFixedBundleNormalizedKernel g hst hg hflow K x y).comp
        (oneFormHeatFixedBundleNormalizedKernelAdjoint g hst hg hflow hK x y) := by
  rw [hodgeHeatFixedBundleKernelCovariance_eq]
  apply ContinuousLinearMap.ext
  intro a
  rfl

end RicciFlow.HeatTensors
