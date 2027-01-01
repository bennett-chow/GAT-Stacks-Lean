import IndexTheory.Geometry.CodifferentialHodgeStar
import IndexTheory.Geometry.MetricHodgeStarPairing
import IndexTheory.Hodge.SmoothHodgeTheorem
import IndexTheory.Tensor.TopFormClosed

/-! # Harmonic Hodge-star duality in arbitrary finite dimension and degree -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- Coclosedness is exactly closedness of the actual complementary Hodge star. -/
theorem metricCodifferential_eq_zero_iff_closed_hodgeStar
    {n k l : ℕ} (hkl : (k+1)+l=n) (hlk : (l+1)+k=n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (α : DifferentialForm I M (k+1)) :
    metricCodifferential g k α = 0 ↔
      DifferentialForm.exteriorDerivative (metricHodgeStar hkl g o α) = 0 := by
  rw [metricCodifferential_eq_hodgeStar_exteriorDerivative_hodgeStar hkl hlk]
  have hs : (-1:ℝ)^(n*(k+2)+1) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [smul_eq_zero, or_iff_right hs]
  exact (metricHodgeStarEquiv hlk (by omega) g o).map_eq_zero_iff

/-- The endpoint-safe harmonic criterion uses closedness of a form and of its
complementary star. In degree zero, the latter is the actual top-form identity. -/
theorem metricHodgeLaplacian_eq_zero_iff_closed_and_closed_star
    {n k l : ℕ} (hkl : k+l=n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (α : DifferentialForm I M k) :
    metricHodgeLaplacian g k α = 0 ↔
      And (DifferentialForm.exteriorDerivative α = 0)
        (DifferentialForm.exteriorDerivative (metricHodgeStar hkl g o α) = 0) := by
  cases k with
  | zero =>
    rw [metricHodgeLaplacian_zero_eq_zero_iff]
    have ht : DifferentialForm.exteriorDerivative (metricHodgeStar hkl g o α) = 0 :=
      DifferentialForm.exteriorDerivative_eq_zero_of_finrank _ (by have := o.dimension_eq; omega)
    exact ⟨fun h => ⟨h, ht⟩, And.left⟩
  | succ k =>
    rw [metricHodgeLaplacian_succ_eq_zero_iff,
      metricCodifferential_eq_zero_iff_closed_hodgeStar hkl (by omega)]

/-- The actual smooth star carries harmonic forms to harmonic forms in every
complementary degree, including zero-dimensional and non-middle-degree cases. -/
theorem metricHodgeLaplacian_hodgeStar_eq_zero
    {n k l : ℕ} (hkl : k+l=n) (hlk : l+k=n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (α : DifferentialForm I M k) (hα : metricHodgeLaplacian g k α = 0) :
    metricHodgeLaplacian g l (metricHodgeStar hkl g o α) = 0 := by
  have hc := (metricHodgeLaplacian_eq_zero_iff_closed_and_closed_star hkl g o α).mp hα
  apply (metricHodgeLaplacian_eq_zero_iff_closed_and_closed_star hlk g o _).mpr
  refine ⟨hc.2, ?_⟩
  rw [metricHodgeStar_sq hkl hlk, DifferentialForm.exteriorDerivative_smul,
    hc.1, smul_zero]

/-- Harmonicity is preserved and reflected by the actual Hodge star. -/
theorem metricHodgeLaplacian_hodgeStar_eq_zero_iff
    {n k l : ℕ} (hkl : k+l=n) (hlk : l+k=n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (α : DifferentialForm I M k) :
    metricHodgeLaplacian g l (metricHodgeStar hkl g o α) = 0 ↔
      metricHodgeLaplacian g k α = 0 := by
  constructor
  · intro h
    have hs := metricHodgeLaplacian_hodgeStar_eq_zero hlk hkl g o _ h
    rw [metricHodgeStar_sq hkl hlk, map_smul] at hs
    exact (smul_eq_zero.mp hs).resolve_left (pow_ne_zero _ (by norm_num))
  · exact metricHodgeLaplacian_hodgeStar_eq_zero hkl hlk g o α

/-- Hodge star restricts to the actual smooth harmonic spaces, giving their
canonical complementary-degree linear equivalence for the chosen geometry. -/
def harmonicFormHodgeStarEquiv {n k l : ℕ} (hkl : k+l=n) (hlk : l+k=n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) :
    (metricHodgeLaplacian g k).ker ≃ₗ[ℝ] (metricHodgeLaplacian g l).ker :=
  (metricHodgeStarEquiv hkl hlk g o).ofSubmodules _ _ (by
    ext α
    constructor
    · rintro ⟨β, hβ, rfl⟩
      exact metricHodgeLaplacian_hodgeStar_eq_zero hkl hlk g o β hβ
    · intro hα
      obtain ⟨β, rfl⟩ := (metricHodgeStarEquiv hkl hlk g o).surjective α
      exact ⟨β, (metricHodgeLaplacian_hodgeStar_eq_zero_iff hkl hlk g o β).mp hα, rfl⟩)

/-- The harmonic-space equivalence is literally the actual smooth Hodge star. -/
theorem harmonicFormHodgeStarEquiv_apply {n k l : ℕ} (hkl : k+l=n) (hlk : l+k=n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (α : (metricHodgeLaplacian g k).ker) :
    (harmonicFormHodgeStarEquiv hkl hlk g o α : DifferentialForm I M l) =
      metricHodgeStar hkl g o (α : DifferentialForm I M k) := rfl

/-- The inverse harmonic equivalence is the signed actual complementary star. -/
theorem harmonicFormHodgeStarEquiv_symm_apply {n k l : ℕ}
    (hkl : k+l=n) (hlk : l+k=n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (α : (metricHodgeLaplacian g l).ker) :
    ((harmonicFormHodgeStarEquiv hkl hlk g o).symm α : DifferentialForm I M k) =
      (-1:ℝ)^(k*l) • metricHodgeStar hlk g o (α : DifferentialForm I M l) := rfl

/-- Complementary de Rham degrees are identified through their genuine unique
harmonic representatives and the actual metric Hodge star. -/
def deRhamHodgeStarEquiv {n k l : ℕ} (hkl : k+l=n) (hlk : l+k=n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) :
    DifferentialForm.deRhamCohomology (IM:=I) (M:=M) k ≃ₗ[ℝ]
      DifferentialForm.deRhamCohomology (IM:=I) (M:=M) l :=
  (harmonicFormDeRhamEquiv g k).symm.trans
    ((harmonicFormHodgeStarEquiv hkl hlk g o).trans (harmonicFormDeRhamEquiv g l))

/-- On a harmonic representative, the de Rham star map is its actual star class. -/
theorem deRhamHodgeStarEquiv_harmonicFormToDeRham
    {n k l : ℕ} (hkl : k+l=n) (hlk : l+k=n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (α : (metricHodgeLaplacian g k).ker) :
    deRhamHodgeStarEquiv hkl hlk g o (harmonicFormToDeRham g k α) =
      harmonicFormToDeRham g l (harmonicFormHodgeStarEquiv hkl hlk g o α) := by
  change harmonicFormDeRhamEquiv g l
    (harmonicFormHodgeStarEquiv hkl hlk g o
      ((harmonicFormDeRhamEquiv g k).symm (harmonicFormToDeRham g k α))) = _
  rw [← harmonicFormDeRhamEquiv_apply g k α, LinearEquiv.symm_apply_apply]
  rfl

/-- A closed representative is first projected to its unique harmonic form;
only then is star applied, so no assertion that star preserves all closed forms
is built into the de Rham map. -/
theorem deRhamHodgeStarEquiv_closedFormToDeRham
    {n k l : ℕ} (hkl : k+l=n) (hlk : l+k=n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (α : (DifferentialForm.exteriorDerivativeLinearMap (IM:=I) (M:=M) k).ker) :
    deRhamHodgeStarEquiv hkl hlk g o (DifferentialForm.closedFormToDeRham k α) =
      harmonicFormToDeRham g l
        ⟨metricHodgeStar hkl g o (smoothHodgeProjection g k α),
          metricHodgeLaplacian_hodgeStar_eq_zero hkl hlk g o _
            (metricHodgeLaplacian_projection g k α)⟩ := by
  change harmonicFormDeRhamEquiv g l
    (harmonicFormHodgeStarEquiv hkl hlk g o
      ((harmonicFormDeRhamEquiv g k).symm (DifferentialForm.closedFormToDeRham k α))) = _
  rw [harmonicFormDeRhamEquiv_symm_closedFormToDeRham]
  rfl

/-- The inverse de Rham duality map is the complementary map multiplied by
the same degree sign as the actual Hodge-star inverse. -/
theorem deRhamHodgeStarEquiv_symm_apply {n k l : ℕ}
    (hkl : k+l=n) (hlk : l+k=n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (c : DifferentialForm.deRhamCohomology (IM:=I) (M:=M) l) :
    (deRhamHodgeStarEquiv hkl hlk g o).symm c =
      (-1:ℝ)^(k*l) • deRhamHodgeStarEquiv hlk hkl g o c := by
  change harmonicFormDeRhamEquiv g k
    ((harmonicFormHodgeStarEquiv hkl hlk g o).symm
      ((harmonicFormDeRhamEquiv g l).symm c)) =
    (-1:ℝ)^(k*l) • harmonicFormDeRhamEquiv g k
      (harmonicFormHodgeStarEquiv hlk hkl g o ((harmonicFormDeRhamEquiv g l).symm c))
  rw [← map_smul]
  congr 1

end IndexTheory
