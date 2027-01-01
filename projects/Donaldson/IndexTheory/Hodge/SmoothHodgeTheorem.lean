import IndexTheory.Hodge.SmoothHodgeGreen
import IndexTheory.Hodge.HodgeDecompositionFromGreen

/-! # The compact smooth Hodge–de Rham theorem in every dimension and degree

All public conclusions use the actual smooth differential forms, the actual
geometric Hodge Laplacian, and the existing de Rham cohomology. Compactness and
the metric supply the Green operator and harmonic projection internally.
The Riemannian-density formulation does not require an orientation or connectedness.
-/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- Every positive-degree smooth form has its canonical harmonic, exact and
coexact decomposition, with both potentials produced by the same Green form. -/
theorem smooth_hodge_decomposition (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α : DifferentialForm I M (k + 1)) :
    α = smoothHodgeProjection g (k + 1) α +
      exteriorDerivative (metricCodifferential g k (smoothHodgeGreen g (k + 1) α)) +
      metricCodifferential g (k + 1) (exteriorDerivative (smoothHodgeGreen g (k + 1) α)) :=
  smoothForm_hodge_decomposition_of_green g k _ _
    (metricHodgeLaplacian_green g (k + 1)) α

/-- At degree zero the exact component is absent; no negative degree is encoded
by natural-number subtraction. -/
theorem smooth_zeroForm_hodge_decomposition (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M 0) :
    α = smoothHodgeProjection g 0 α +
      metricCodifferential g 0 (exteriorDerivative (smoothHodgeGreen g 0 α)) :=
  smoothZeroForm_hodge_decomposition_of_green g _ _
    (metricHodgeLaplacian_green g 0) α

/-- The three actual smooth Hodge components are pairwise orthogonal for the
geometric exterior L² pairing. -/
theorem smooth_hodge_decomposition_orthogonal (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α : DifferentialForm I M (k + 1)) :
    And (metricFormL2Inner g (smoothHodgeProjection g (k + 1) α)
      (exteriorDerivative (metricCodifferential g k (smoothHodgeGreen g (k + 1) α))) = 0)
      (And (metricFormL2Inner g (smoothHodgeProjection g (k + 1) α)
        (metricCodifferential g (k + 1)
          (exteriorDerivative (smoothHodgeGreen g (k + 1) α))) = 0)
        (metricFormL2Inner g
          (exteriorDerivative (metricCodifferential g k (smoothHodgeGreen g (k + 1) α)))
          (metricCodifferential g (k + 1)
            (exteriorDerivative (smoothHodgeGreen g (k + 1) α))) = 0)) := by
  have hh := (metricHodgeLaplacian_succ_eq_zero_iff g k _).mp
    (metricHodgeLaplacian_projection g (k + 1) α)
  refine ⟨?_, ?_, ?_⟩
  · rw [metricFormL2Inner_symm, metricFormL2Inner_exteriorDerivative,
      hh.2, metricFormL2Inner_zero_right]
  · rw [← metricFormL2Inner_exteriorDerivative, hh.1, metricFormL2Inner_zero_left]
  · exact metricFormL2Inner_exteriorDerivative_metricCodifferential_eq_zero g k _ _

/-- The harmonic and coexact degree-zero components are orthogonal. -/
theorem smooth_zeroForm_hodge_decomposition_orthogonal
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 0) :
    metricFormL2Inner g (smoothHodgeProjection g 0 α)
      (metricCodifferential g 0 (exteriorDerivative (smoothHodgeGreen g 0 α))) = 0 := by
  have hh := (metricHodgeLaplacian_zero_eq_zero_iff g _).mp
    (metricHodgeLaplacian_projection g 0 α)
  rw [← metricFormL2Inner_exteriorDerivative, hh, metricFormL2Inner_zero_left]

/-- The range of the actual harmonic projection is precisely the space of
actual smooth harmonic forms. -/
theorem smoothHodgeProjection_range (g : SmoothRiemannianMetric I M) (k : ℕ) :
    (smoothHodgeProjection g k).range = (metricHodgeLaplacian g k).ker := by
  apply le_antisymm
  · rintro β ⟨α, rfl⟩
    exact metricHodgeLaplacian_projection g k α
  · intro α hα
    exact ⟨α, (smoothHodgeProjection_eq_self_iff g k α).mpr hα⟩

/-- Any smooth harmonic/exact/coexact decomposition has the canonical three
components. This does not claim uniqueness of arbitrary potentials. -/
theorem smooth_hodge_decomposition_unique (g : SmoothRiemannianMetric I M) (k : ℕ)
    (σ h : DifferentialForm I M (k + 1))
    (hh : metricHodgeLaplacian g (k + 1) h = 0)
    (α : DifferentialForm I M k) (β : DifferentialForm I M (k + 1 + 1))
    (hs : σ = h + exteriorDerivative α + metricCodifferential g (k + 1) β) :
    And (h = smoothHodgeProjection g (k + 1) σ)
      (And (exteriorDerivative α =
        exteriorDerivative (metricCodifferential g k (smoothHodgeGreen g (k + 1) σ)))
        (metricCodifferential g (k + 1) β = metricCodifferential g (k + 1)
          (exteriorDerivative (smoothHodgeGreen g (k + 1) σ)))) :=
  harmonic_exact_coexact_form_unique g k h _ hh
    (metricHodgeLaplacian_projection g (k + 1) σ) α _ β _
    (hs.symm.trans (smooth_hodge_decomposition g k σ))

/-- The harmonic and coexact components of a degree-zero decomposition are
unique, including on disconnected or zero-dimensional manifolds. -/
theorem smooth_zeroForm_hodge_decomposition_unique (g : SmoothRiemannianMetric I M)
    (σ h : DifferentialForm I M 0) (hh : metricHodgeLaplacian g 0 h = 0)
    (β : DifferentialForm I M 1) (hs : σ = h + metricCodifferential g 0 β) :
    And (h = smoothHodgeProjection g 0 σ)
      (metricCodifferential g 0 β =
        metricCodifferential g 0 (exteriorDerivative (smoothHodgeGreen g 0 σ))) :=
  harmonic_coexact_zeroForm_unique g h _ hh
    (metricHodgeLaplacian_projection g 0 σ) β _
    (hs.symm.trans (smooth_zeroForm_hodge_decomposition g σ))

/-- The exact correction from a closed positive-degree form to its harmonic
representative is the codifferential of its actual Green form. -/
theorem closedForm_sub_smoothHodgeProjection_eq_exteriorDerivative
    (g : SmoothRiemannianMetric I M) (k : ℕ) (α : DifferentialForm I M (k + 1))
    (hα : exteriorDerivative α = 0) :
    α - smoothHodgeProjection g (k + 1) α =
      exteriorDerivative (metricCodifferential g k (smoothHodgeGreen g (k + 1) α)) :=
  closedForm_sub_projection_eq_exteriorDerivative_of_green g k _ _
    (metricHodgeLaplacian_projection g (k + 1))
    (metricHodgeLaplacian_green g (k + 1)) α hα

/-- Every class in the existing de Rham cohomology has an actual harmonic
representative, for arbitrary finite dimension and every form degree. -/
theorem harmonicFormToDeRham_surjective (g : SmoothRiemannianMetric I M) (k : ℕ) :
    Function.Surjective (harmonicFormToDeRham g k) := by
  cases k with
  | zero => exact harmonicFormToDeRham_zero_surjective g
  | succ k =>
    exact harmonicFormToDeRham_surjective_of_green g k _ _
      (metricHodgeLaplacian_projection g (k + 1))
      (metricHodgeLaplacian_green g (k + 1))

/-- The geometric Hodge–de Rham equivalence uses the canonical class map in the
forward direction, in every degree and without connectedness. -/
def harmonicFormDeRhamEquiv (g : SmoothRiemannianMetric I M) (k : ℕ) :
    (metricHodgeLaplacian g k).ker ≃ₗ[ℝ] deRhamCohomology (IM := I) (M := M) k :=
  LinearEquiv.ofBijective (harmonicFormToDeRham g k)
    ⟨harmonicFormToDeRham_injective g k, harmonicFormToDeRham_surjective g k⟩

/-- The forward Hodge equivalence is exactly the existing canonical class map. -/
@[simp] theorem harmonicFormDeRhamEquiv_apply (g : SmoothRiemannianMetric I M) (k : ℕ)
    (h : (metricHodgeLaplacian g k).ker) :
    harmonicFormDeRhamEquiv g k h = harmonicFormToDeRham g k h := rfl

/-- The inverse Hodge equivalence takes any closed representative to its actual
harmonic projection, with no choice of representative in the conclusion. -/
@[simp] theorem harmonicFormDeRhamEquiv_symm_closedFormToDeRham
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (α : (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker) :
    (harmonicFormDeRhamEquiv g k).symm (closedFormToDeRham k α) =
      ⟨smoothHodgeProjection g k α, metricHodgeLaplacian_projection g k α⟩ := by
  apply (harmonicFormDeRhamEquiv g k).injective
  rw [LinearEquiv.apply_symm_apply, harmonicFormDeRhamEquiv_apply, harmonicFormToDeRham_apply]
  cases k with
  | zero =>
    apply congrArg (closedFormToDeRham (I := I) (M := M) 0)
    apply Subtype.ext
    exact ((smoothHodgeProjection_eq_self_iff g 0 α).mpr
      ((metricHodgeLaplacian_zero_eq_zero_iff g α).mpr α.property)).symm
  | succ k =>
    apply (closedFormToDeRham_eq_iff k _ _).mpr
    exact ⟨metricCodifferential g k (smoothHodgeGreen g (k + 1) α),
      (closedForm_sub_smoothHodgeProjection_eq_exteriorDerivative g k α α.property).symm⟩

/-- Every existing de Rham class has exactly one actual smooth harmonic
representative. The harmonic space is the kernel of the actual Laplacian. -/
theorem existsUnique_harmonicForm_representative (g : SmoothRiemannianMetric I M) (k : ℕ)
    (c : deRhamCohomology (IM := I) (M := M) k) :
    ∃! h : (metricHodgeLaplacian g k).ker, harmonicFormToDeRham g k h = c := by
  refine ⟨(harmonicFormDeRhamEquiv g k).symm c, ?_, ?_⟩
  · exact (harmonicFormDeRhamEquiv g k).apply_symm_apply c
  · intro h hh
    apply (harmonicFormDeRhamEquiv g k).injective
    exact hh.trans ((harmonicFormDeRhamEquiv g k).apply_symm_apply c).symm

/-- Existing de Rham cohomology is finite dimensional, derived from geometric
harmonic finite dimensionality through the canonical Hodge equivalence. -/
theorem finiteDimensional_deRhamCohomology (g : SmoothRiemannianMetric I M) (k : ℕ) :
    FiniteDimensional ℝ (deRhamCohomology (IM := I) (M := M) k) := by
  let := finiteDimensional_harmonicForms g k
  exact LinearEquiv.finiteDimensional (harmonicFormDeRhamEquiv g k)

end IndexTheory
