import IndexTheory.Geometry.AngularBoundaryExpression4
import IndexTheory.Integration.EuclideanVolumeForm
import IndexTheory.Integration.SphereRadialIntegral
import DifferentialGeometry.Geometry.Connection.LeviCivita.AlongCurve
import DifferentialGeometry.Geometry.Connection.LeviCivita.Christoffel.Euclidean
import DifferentialGeometry.Geometry.Curvature.Coordinates.RiemannTensorBridge

/-! # The actual Euclidean radial angular form -/

noncomputable section
open Bundle Manifold Metric Set Module DifferentialGeometry
open DifferentialGeometry.MetricUnitTangent
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology
namespace IndexTheory.AngularForm

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
local notation "SU4" => 𝓘(ℝ, Fin (finrank ℝ (E4 × E4) - finrank ℝ ℝ) → ℝ)
private instance : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨by simp⟩

/-- The actual Euclidean radial unit vector based at the same point of S³. -/
def euclideanRadialUnitSection :
    C^∞⟮𝓡 3, S3; SU4, MetricUnitTangent (euclideanMetric (E := E4))⟯ := by
  let f : S3 → MetricUnitTangent (euclideanMetric (E := E4)) := fun x =>
    ⟨⟨(x : E4), (x : E4)⟩, by
      change (euclideanMetric (E := E4)).inner (x : E4) (x : E4) (x : E4) = 1
      change inner ℝ (x : E4) (x : E4) = 1
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
      norm_num⟩
  refine ⟨f, (MetricUnitTangent.contMDiff_iff _ f).mpr ?_⟩
  exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓡 4)).comp
    ((contMDiff_coe_sphere (m := ∞)).prodMk_space contMDiff_coe_sphere)

@[simp] theorem base_euclideanRadialUnitSection (x : S3) :
    base (euclideanRadialUnitSection x) = (x : E4) := rfl

@[simp] theorem vec_euclideanRadialUnitSection (x : S3) :
    vec (euclideanRadialUnitSection x) = (x : E4) := rfl

private theorem connectionForm_euclidean (x : E4) (X v : E4) :
    (leviCivitaConnectionOfMetric (euclideanMetric (E := E4))).connectionForm
      (trivializationAt E4 (TangentSpace (𝓡 4)) x) x X v = 0 := by
  change (LeviCivita (euclideanMetric (E := E4))).connectionForm _ x X v = 0
  exact (connectionForm_leviCivita_apply (euclideanMetric (E := E4)) x
    (self_mem_chartLeviCivitaGoodSet x) X v).trans
    (chartChristoffelContraction_euclideanMetric _ _ _ _)

-- This thin calculation uses the same chart identity as upstream
-- Geometry/Metric/RicciSoliton/Models, without its unrelated soliton closure.
private theorem metricRm04At_euclidean (x : E4) :
    metricRm04At (I := 𝓡 4) (euclideanMetric (E := E4)) x = 0 := by
  have hR (i j k l : Fin (finrank ℝ E4)) :
      chartRiemannTensor (euclideanMetric (E := E4)) x i j k l = 0 := by
    funext y
    rw [chartRiemannTensor_def]
    simp_rw [chartChristoffel_euclideanMetric]
    simp [partialDeriv]
  ext v
  have hv : v = vec4 (I := 𝓡 4) (v 0) (v 1) (v 2) (v 3) := by
    ext i
    fin_cases i <;> rfl
  rw [hv]
  change metricRm04StandardAt (euclideanMetric (E := E4)) x (v 0) (v 1) (v 2) (v 3) = 0
  rw [metricRm04StandardAt_eq_chartRiemannCLM, chartRiemannCLM_apply]
  simp only [hR, Pi.zero_apply, mul_zero, zero_smul, Finset.sum_const_zero, map_zero]

/-- The actual Euclidean Levi–Civita curvature contributes no angular term. -/
theorem volumeCurvatureTensor_euclidean (o : ManifoldOrientation (𝓡 4) E4 4) (x : E4) :
    volumeCurvatureTensor (euclideanMetric (E := E4)) o x = 0 := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hb (i j : Fin 4) : (euclideanMetric (E := E4)).inner x (b i) (b j) =
      if i = j then 1 else 0 := by
    change inner ℝ (b i) (b j) = _
    exact (EuclideanSpace.basisFun (Fin 4) ℝ).inner_eq_ite i j
  ext v
  rw [volumeCurvatureTensor_apply_orthonormal _ _ x b hb, metricRm04At_euclidean]
  simp

/-- Along the actual radial unit section, the Euclidean covariant differential
is exactly the differential of the sphere inclusion. -/
theorem tautologicalCovariantDerivative_euclideanRadial (x : S3)
    (X : TangentSpace (𝓡 3) x) :
    tautologicalCovariantDerivative (euclideanMetric (E := E4)) (euclideanRadialUnitSection x)
      (mfderiv (𝓡 3) SU4 euclideanRadialUnitSection x X) =
      mfderiv (𝓡 3) (𝓡 4) (Subtype.val : S3 → E4) x X := by
  let e := trivializationAt E4 (TangentSpace (𝓡 4)) (x : E4)
  rw [tautologicalCovariantDerivative_coord _ e (mem_baseSet_trivializationAt _ _ (x : E4))]
  dsimp only [e, base_euclideanRadialUnitSection]
  erw [connectionForm_euclidean, add_zero, TangentBundle.symmL_model_space]
  simp only [TangentBundle.continuousLinearMapAt_model_space]
  have hvec : ContMDiff SU4 (𝓡 4) ∞
      (fun q : MetricUnitTangent (euclideanMetric (E := E4)) => (vec q : E4)) :=
    (contMDiff_snd_tangentBundle_modelSpace E4 (𝓡 4)).comp (MetricUnitTangent.inclusion _).contMDiff
  have h := mvfderiv_comp_apply x (hvec.mdifferentiable (by simp) _)
    (euclideanRadialUnitSection.contMDiff.mdifferentiable (by simp) x) X
  exact h.symm

/-- The actual Euclidean radial angular pullback is the normalized radial form. -/
theorem four_euclideanRadialUnitSection :
    let o := ManifoldOrientation.modelSpace
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp)
    DifferentialForm.pullback euclideanRadialUnitSection euclideanRadialUnitSection.contMDiff
      (four (euclideanMetric (E := E4)) o) =
      (1 / (2 * Real.pi ^ 2)) • DifferentialForm.pullback (Subtype.val : S3 → E4)
        contMDiff_coe_sphere
        (DifferentialForm.radial (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.continuousDet) := by
  dsimp only
  let o := ManifoldOrientation.modelSpace
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp)
  apply ContMDiffSection.ext
  intro x
  apply ContinuousAlternatingMap.ext
  intro X
  change four (euclideanMetric (E := E4)) o (euclideanRadialUnitSection x)
    (fun i => mfderiv (𝓡 3) SU4 euclideanRadialUnitSection x (X i)) = _
  rw [four_apply_boundaryExpression]
  simp only [base_euclideanRadialUnitSection, vec_euclideanRadialUnitSection,
    tautologicalCovariantDerivative_euclideanRadial, volumeCurvatureTensor_euclidean]
  have hvol : metricVolumeFormAt (euclideanMetric (E := E4)) o (x : E4) =
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.continuousDet :=
    (metricVolumeForm_apply _ _ _).symm.trans
      (congrArg (fun α => α (x : E4)) (metricVolumeForm_euclidean (EuclideanSpace.basisFun (Fin 4) ℝ)))
  rw [hvol]
  unfold boundaryExpression
  let d := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.continuousDet
    (Matrix.vecCons (x : E4) (fun i => mfderiv (𝓡 3) (𝓡 4) (Subtype.val : S3 → E4) x (X i)))
  change (1 / (12 * Real.pi ^ 2)) * (6 * d) +
    (1 / (8 * Real.pi ^ 2)) * (0 + 0 + 0) = (1 / (2 * Real.pi ^ 2)) * d
  ring

/-- The Euclidean outward radial section has angular integral +1 on the unit sphere. -/
theorem integral_four_euclideanRadialUnitSection
    (q : SmoothRiemannianMetric (𝓡 3) S3) :
    let o := ManifoldOrientation.modelSpace
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation (by simp)
    integralTopForm q (sphereOrientation 3 (by decide))
      (DifferentialForm.pullback euclideanRadialUnitSection euclideanRadialUnitSection.contMDiff
        (four (euclideanMetric (E := E4)) o)) = 1 := by
  dsimp only
  rw [four_euclideanRadialUnitSection, integralTopForm_smul, integralTopForm_radial_unitSphere_four]
  field_simp

end IndexTheory.AngularForm
