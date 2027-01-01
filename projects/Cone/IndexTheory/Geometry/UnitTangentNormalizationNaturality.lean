import IndexTheory.Geometry.UnitSphereLocalIsometry
import IndexTheory.Geometry.UnitTangentNormalization

/-! # Naturality for actual normalized fields -/
noncomputable section
open Bundle Manifold Module DifferentialGeometry DifferentialGeometry.MetricUnitTangent
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.MetricUnitTangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {A B P : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [TopologicalSpace B] {K : ModelWithCorners ℝ A B}
  [TopologicalSpace P] [ChartedSpace B P]

omit [FiniteDimensional ℝ E] [I.Boundaryless]
  [FiniteDimensional ℝ F] [J.Boundaryless] in
private theorem mappedField_contMDiff {f : M → N} (hf : IsLocalDiffeomorph I J ∞ f)
    (q : C^∞⟮K, P; I, M⟯) (V : (x : P) → TangentSpace I (q x))
    (hV : ContMDiff K I.tangent ∞ (fun x => (⟨q x,V x⟩ : TangentBundle I M))) :
    ContMDiff K J.tangent ∞
      (fun x => (⟨f (q x),mfderiv I J f (q x) (V x)⟩ : TangentBundle J N)) :=
  (hf.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp hV

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [FiniteDimensional ℝ F] [J.Boundaryless] [IsManifold J ∞ N] in
private theorem mappedField_ne {f : M → N} (hf : IsLocalDiffeomorph I J ∞ f)
    (q : C^∞⟮K, P; I, M⟯) (V : (x : P) → TangentSpace I (q x))
    (hne : ∀ x, V x ≠ 0) (x : P) : mfderiv I J f (q x) (V x) ≠ 0 := by
  intro h
  apply hne x
  apply (hf.mfderivToContinuousLinearEquiv (by simp) (q x)).injective
  exact h.trans (map_zero _).symm

/-- A local isometry takes the actual normalized field to the normalization
of its actual differential image. Smoothness and nonvanishing of that image
are derived from the given map and field. -/
theorem mapLocalIsometry_normalizeAlong
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {f : M → N} (hf : IsLocalDiffeomorph I J ∞ f)
    (hmetric : ∀ x (v w : TangentSpace I x),
      g.inner x v w = h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w))
    (q : C^∞⟮K, P; I, M⟯) (V : (x : P) → TangentSpace I (q x))
    (hV : ContMDiff K I.tangent ∞ (fun x => (⟨q x,V x⟩ : TangentBundle I M)))
    (hne : ∀ x, V x ≠ 0) :
    (mapLocalIsometry g h hf hmetric).comp (normalizeAlong g q V hV hne) =
      normalizeAlong h
        (⟨f ∘ q,hf.contMDiff.comp q.contMDiff⟩ : C^∞⟮K, P; J, N⟯)
        (fun x => mfderiv I J f (q x) (V x))
        (mappedField_contMDiff hf q V hV) (mappedField_ne hf q V hne) := by
  apply ContMDiffMap.ext
  intro x
  apply Subtype.ext
  refine TotalSpace.ext (by rfl) ?_
  apply heq_of_eq
  change mfderiv I J f (q x) ((Real.sqrt (g.inner (q x) (V x) (V x)))⁻¹ • V x) =
    (Real.sqrt (h.inner (f (q x)) (mfderiv I J f (q x) (V x))
      (mfderiv I J f (q x) (V x))))⁻¹ • mfderiv I J f (q x) (V x)
  rw [map_smul, hmetric]

end DifferentialGeometry.MetricUnitTangent
