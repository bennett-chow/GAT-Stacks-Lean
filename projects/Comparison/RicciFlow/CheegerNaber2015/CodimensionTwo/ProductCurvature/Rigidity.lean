import RicciFlow.CheegerNaber2015.CodimensionTwo.ProductCurvature.Differential
import RicciFlow.CheegerNaber2015.CodimensionTwo.ProductCurvature.Frame

/-! The metric splitting in (5.7) forces smooth Ricci-flat limit curvature to vanish. -/
noncomputable section
open Bundle Manifold Metric WithLp
open scoped Manifold ContDiff InnerProductSpace
namespace DifferentialGeometry
open Geometry.Connection Geometry.Curvature Geometry.Riemannian

private theorem orthonormalBasis_extending_factor
    {k : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (T : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] V) (hd : Module.finrank ℝ V = k + 2) :
    ∃ B : OrthonormalBasis (Fin k ⊕ Fin 2) ℝ V, ∀ i : Fin k,
      B (.inl i) = T (EuclideanSpace.basisFun (Fin k) ℝ i) := by
  classical
  let b := EuclideanSpace.basisFun (Fin k) ℝ
  let f : Fin k ⊕ Fin 2 → V := Sum.elim (T ∘ b) (fun _ => 0)
  let s : Set (Fin k ⊕ Fin 2) := Set.range Sum.inl
  have horth : Orthonormal ℝ (s.domRestrict f) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_, ⟨i, rfl⟩⟩ ⟨_, ⟨j, rfl⟩⟩
    change ⟪T (b i), T (b j)⟫_ℝ = _
    rw [T.inner_map_map, orthonormal_iff_ite.mp b.orthonormal]
    have hh : (⟨Sum.inl i, ⟨i, rfl⟩⟩ : s) = ⟨Sum.inl j, ⟨j, rfl⟩⟩ ↔ i = j :=
      ⟨fun h => Sum.inl.inj (congrArg Subtype.val h), fun h => Subtype.ext (congrArg Sum.inl h)⟩
    by_cases hij : i = j
    · rw [ite_eq_left hij, ite_eq_left (hh.mpr hij)]
    · rw [ite_eq_right hij, ite_eq_right (fun h => hij (hh.mp h))]
  obtain ⟨B, hB⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simpa using hd : Module.finrank ℝ V = Fintype.card (Fin k ⊕ Fin 2)) horth
  exact ⟨B, fun i => hB (.inl i) ⟨i, rfl⟩⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [PreconnectedSpace M] [CompleteSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  {Y : Type*} [MetricSpace Y]

/-- A complete smooth Ricci-flat manifold of dimension k+2, given only a metric
isometry to ℝᵏ × Y, has zero full Riemann curvature. The transverse metric space
need not carry a pre-existing smooth structure, a volume, or a Ricci tensor. -/
theorem riemannOp_eq_zero_of_ricciFlat_metric_euclidean_product
    {k : ℕ} (hd : Module.finrank ℝ E = k + 2) (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) (hRic : ∀ x (v : TangentSpace I x), ricciTensor g x v v = 0)
    (e : M ≃ᵢ WithLp 2 (EuclideanSpace ℝ (Fin k) × Y)) (x : M) :
    riemannOp (LeviCivita g) x = 0 := by
  obtain ⟨T, _, hT⟩ := exists_isometric_euclideanFactor_gradients_in_curvature_nullity
    g hEnorm (fun z w => (hRic z w).ge) e (e x).snd x
  obtain ⟨B, hB⟩ := orthonormalBasis_extending_factor T hd
  apply riemannOp_eq_zero_of_orthonormal_codimension_two_nullity g x B.toBasis _ _ (hRic x)
  · intro i j
    rw [← hEnorm.inner_eq]
    exact orthonormal_iff_ite.mp B.orthonormal i j
  · intro a b i
    change riemannOp (LeviCivita g) x a b (B (.inl i)) = 0
    rw [hB]
    exact hT _ ((EuclideanSpace.basisFun (Fin k) ℝ).orthonormal.1 i) a b

end DifferentialGeometry
