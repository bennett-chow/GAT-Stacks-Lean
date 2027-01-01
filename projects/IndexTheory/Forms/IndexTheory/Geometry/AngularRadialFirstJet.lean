import IndexTheory.Geometry.AngularEuclideanConnection
import IndexTheory.Geometry.MetricChartCoefficients

/-! # The actual normalized radial field uses only the metric first jet -/
set_option autoImplicit false
noncomputable section
open Bundle Manifold Module
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Geodesic

namespace IndexTheory.AngularForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {F G P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace P] [ChartedSpace G P]

private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := ℝ)

private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := ℝ)

private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] ℝ)

private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] ℝ)

private local instance : NormedAddCommGroup (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E)

private local instance : NormedSpace ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E)

private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)

private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E →L[ℝ] ℝ)

omit [FiniteDimensional ℝ E] in
/-- The radial tangent field along any smooth map into a Euclidean open set is
smooth in the actual tangent bundle. -/
theorem contMDiff_radialFieldAlong_onOpen
    (U : TopologicalSpace.Opens E) (q : C^∞⟮J,P;𝓘(ℝ,E),U⟯) :
    ContMDiff J 𝓘(ℝ,E).tangent ∞
      (fun p => (⟨q p,(q p : E)⟩ : TangentBundle 𝓘(ℝ,E) U)) := by
  intro p
  rw [contMDiffAt_totalSpace]
  refine ⟨q.contMDiff p,?_⟩
  have hq : ContMDiffAt J 𝓘(ℝ,E) ∞ (fun y => (q y : E)) p :=
    (contMDiff_subtype_val.comp q.contMDiff) p
  apply hq.congr_of_eventuallyEq
  filter_upwards [] with y
  have hy : q y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ,E)) (q p)).baseSet := by
    rw [TangentBundle.trivializationAt_baseSet,TopologicalSpace.Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_source,chartAt_self_eq]
    trivial
  erw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hy,
    continuousLinearMapAt_opens_model]
  rfl

/-- The ordinary derivative of the actual normalized radial field is obtained
from the actual metric coefficient first jet, with no derivative premise. -/
theorem hasFDerivAt_normalizedRadialField_onOpen
    (U : TopologicalSpace.Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    (x : U) (hne : (x : E) ≠ 0) :
    HasFDerivAt (fun y => (Real.sqrt (metricCoefficientsOnOpen U g y y y))⁻¹ • y)
      (metricNormalizeFirstDerivative (metricCoefficientsOnOpen U g x)
        (fderiv ℝ (metricCoefficientsOnOpen U g) x) (x : E) (ContinuousLinearMap.id ℝ E))
      (x : E) := by
  apply hasFDerivAt_metricNormalize
    ((contDiffAt_metricCoefficientsOnOpen U g x).differentiableAt (by simp)).hasFDerivAt
    (hasFDerivAt_id (x : E))
  rw [metricCoefficientsOnOpen_apply]
  exact g.pos x (x : E) hne

local notation "SModel" => 𝓘(ℝ, Fin (finrank ℝ (E × E) - finrank ℝ ℝ) → ℝ)

/-- The actual angular covariant differential of the normalized radial field
has a finite first-jet expression in the same metric and the same base map. -/
theorem tautologicalCovariantDerivative_radial_onOpen_firstJet
    (U : TopologicalSpace.Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ,E) U)
    (q : C^∞⟮J,P;𝓘(ℝ,E),U⟯) (hne : ∀ p, (q p : E) ≠ 0)
    (α : U) (p : P) (X : TangentSpace J p) :
    let u := normalizeAlong g q (fun y => (q y : E))
      (contMDiff_radialFieldAlong_onOpen U q) hne
    let B := metricCoefficientsOnOpen U g
    let z := (q p : E)
    let v := mfderiv J 𝓘(ℝ,E) q p X
    tautologicalCovariantDerivative g (u p) (mfderiv J SModel u p X) =
      metricNormalizeFirstDerivative (B z) (fderiv ℝ B z) z (ContinuousLinearMap.id ℝ E) v +
        chartChristoffelContraction g α v ((Real.sqrt (B z z z))⁻¹ • z) z := by
  dsimp only
  erw [tautologicalCovariantDerivative_normalizeAlong_onOpen U g q
    (fun y => (q y : E)) (contMDiff_radialFieldAlong_onOpen U q) hne α p X]
  let f : E → E := fun y => (Real.sqrt (metricCoefficientsOnOpen U g y y y))⁻¹ • y
  have hf := hasFDerivAt_normalizedRadialField_onOpen U g (q p) (hne p)
  have hq : MDifferentiableAt J 𝓘(ℝ,E) (fun y => (q y : E)) p :=
    (MDifferentiableAt.subtypeVal_comp_iff q p).mpr
      (q.contMDiff.mdifferentiable (by simp) p)
  have hc := mvfderiv_comp_apply p
    (mdifferentiableAt_iff_differentiableAt.mpr hf.differentiableAt) hq X
  rw [mvfderiv_eq_fderiv,hf.fderiv,mfderiv_subtypeVal_comp] at hc
  have heq : f ∘ (fun y => (q y : E)) =
      fun y => (Real.sqrt (g.inner (q y) (q y : E) (q y : E)))⁻¹ • (q y : E) := by
    funext y
    simp only [Function.comp_apply,f,metricCoefficientsOnOpen_apply]
    rfl
  change mvfderiv J (f ∘ (fun y => (q y : E))) p X = _ at hc
  rw [heq] at hc
  erw [hc]
  rw [metricCoefficientsOnOpen_apply]
  rfl

end IndexTheory.AngularForm
