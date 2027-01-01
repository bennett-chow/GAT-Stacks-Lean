import IndexTheory.Index.SpinCGroup4
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Data.List.Induction

/-!
# Pointwise lifting of positive orthogonal transformations

Cartan–Dieudonné reflections are realized by actual unit Clifford products in
the pinned spin group. These statements are algebraic existence results; they
do not construct a smooth covering map or local smooth lifts of frame fields.
-/

namespace IndexTheory.Index.Spin4
noncomputable section
open scoped Matrix

/-- A unit tangent vector is an actual unit of the negative Clifford algebra. -/
def unitClifford (v : EuclideanSpace ℝ (Fin 4)) (hv : ‖v‖ = 1) : RealClifford4ˣ where
  val := cliffordSymbol v
  inv := -cliffordSymbol v
  val_inv := by rw [mul_neg, cliffordSymbol_sq]; simp [hv]
  inv_val := by rw [neg_mul, cliffordSymbol_sq]; simp [hv]

private theorem unitClifford_mem_lipschitz (v : EuclideanSpace ℝ (Fin 4))
    (hv : ‖v‖ = 1) : unitClifford v hv ∈
      lipschitzGroup (negativeMetricQuadraticForm (EuclideanSpace ℝ (Fin 4))) :=
  Subgroup.subset_closure ⟨v, rfl⟩

private theorem unitClifford_mem_pin (v : EuclideanSpace ℝ (Fin 4))
    (hv : ‖v‖ = 1) : (unitClifford v hv : RealClifford4) ∈
      pinGroup (negativeMetricQuadraticForm (EuclideanSpace ℝ (Fin 4))) := by
  refine ⟨⟨unitClifford v hv, unitClifford_mem_lipschitz v hv, rfl⟩, ?_⟩
  change star (cliffordSymbol v) * cliffordSymbol v = 1 ∧
    cliffordSymbol v * star (cliffordSymbol v) = 1
  simp only [cliffordSymbol, CliffordAlgebra.star_ι]
  change -cliffordSymbol v * cliffordSymbol v = 1 ∧
    cliffordSymbol v * -cliffordSymbol v = 1
  rw [neg_mul, mul_neg, cliffordSymbol_sq]
  simp [hv]

/-- The product of two actual unit Clifford vectors lies in the actual spin group. -/
def spinReflectionPair (v w : EuclideanSpace ℝ (Fin 4))
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) : CliffordSpin4 :=
  ⟨cliffordSymbol v * cliffordSymbol w,
    ⟨mul_mem (unitClifford_mem_pin v hv) (unitClifford_mem_pin w hw),
      CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero _ v w⟩⟩

/-- Ordinary Clifford conjugation by a unit vector is minus hyperplane reflection. -/
theorem unitClifford_conjugate (v x : EuclideanSpace ℝ (Fin 4)) (hv : ‖v‖ = 1) :
    cliffordSymbol v * cliffordSymbol x * -cliffordSymbol v =
      -cliffordSymbol ((Submodule.reflection (ℝ ∙ v)ᗮ) x) := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [hv, RCLike.ofReal_one, one_pow, div_one]
  change cliffordSymbol v * cliffordSymbol x * -cliffordSymbol v =
    -CliffordAlgebra.ι _ (-(2 • (inner ℝ v x) • v - x))
  rw [map_neg, neg_neg, map_sub, map_nsmul, map_smul]
  change cliffordSymbol v * cliffordSymbol x * -cliffordSymbol v =
    2 • (inner ℝ v x) • cliffordSymbol v - cliffordSymbol x
  have ha := cliffordSymbol_anticomm v x
  have hs : cliffordSymbol v * cliffordSymbol v = (-1 : RealClifford4) := by
    simpa [hv] using cliffordSymbol_sq v
  calc
    _ = -(cliffordSymbol v * cliffordSymbol x + cliffordSymbol x * cliffordSymbol v) *
        cliffordSymbol v + cliffordSymbol x * (cliffordSymbol v * cliffordSymbol v) := by
      noncomm_ring
    _ = _ := by
      rw [ha, hs, ← neg_smul, smul_mul_assoc, one_mul, mul_neg, mul_one]
      simp only [neg_mul, neg_neg, two_smul, two_mul, add_smul, sub_eq_add_neg]

/-- The canonical spin action of a unit-vector pair is the product of the two
hyperplane reflections, with the same order. -/
theorem spinReflectionPair_tangent (v w : EuclideanSpace ℝ (Fin 4))
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    spinTangentIsometry (spinReflectionPair v w hv hw) =
      Submodule.reflection (ℝ ∙ v)ᗮ * Submodule.reflection (ℝ ∙ w)ᗮ := by
  apply LinearIsometryEquiv.ext
  intro x
  apply cliffordVector_injective
  change cliffordSymbol (spinTangentAction (spinReflectionPair v w hv hw) x) = _
  rw [spinTangentAction_clifford]
  have hinv : (((spinReflectionPair v w hv hw)⁻¹ : CliffordSpin4) : RealClifford4) =
      cliffordSymbol w * cliffordSymbol v := by
    change star (cliffordSymbol v * cliffordSymbol w) = _
    simp only [star_mul, cliffordSymbol, CliffordAlgebra.star_ι, neg_mul_neg]
  rw [hinv]
  change (cliffordSymbol v * cliffordSymbol w) * cliffordSymbol x *
      (cliffordSymbol w * cliffordSymbol v) =
    cliffordSymbol ((Submodule.reflection (ℝ ∙ v)ᗮ)
      ((Submodule.reflection (ℝ ∙ w)ᗮ) x))
  calc
    _ = cliffordSymbol v *
      (cliffordSymbol w * cliffordSymbol x * -cliffordSymbol w) * -cliffordSymbol v := by
        noncomm_ring
    _ = -(cliffordSymbol v *
      cliffordSymbol ((Submodule.reflection (ℝ ∙ w)ᗮ) x) * -cliffordSymbol v) := by
        rw [unitClifford_conjugate w x hw]
        noncomm_ring
    _ = _ := by rw [unitClifford_conjugate v _ hv, neg_neg]

private theorem normalized_reflection (v : EuclideanSpace ℝ (Fin 4)) (hv : v ≠ 0) :
    Submodule.reflection (ℝ ∙ NormedSpace.normalize v)ᗮ =
      Submodule.reflection (ℝ ∙ v)ᗮ := by
  congr 2
  exact Submodule.span_singleton_smul_eq
    (isUnit_iff_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hv))) v

private theorem nonzero_reflection_det (v : EuclideanSpace ℝ (Fin 4)) (hv : v ≠ 0) :
    LinearMap.det (Submodule.reflection (ℝ ∙ v)ᗮ).toLinearMap = -1 := by
  rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal]
  simp [finrank_span_singleton hv]

private theorem isometry_det_mul
    (R S : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)) :
    LinearMap.det (R * S).toLinearMap =
      LinearMap.det R.toLinearMap * LinearMap.det S.toLinearMap :=
  LinearMap.det_comp R.toLinearMap S.toLinearMap

private theorem reflectionList_lift (l : List (EuclideanSpace ℝ (Fin 4)))
    (hl : ∀ v ∈ l, v ≠ 0)
    (hdet : LinearMap.det ((l.map fun v => Submodule.reflection (ℝ ∙ v)ᗮ).prod).toLinearMap = 1) :
    ∃ s : CliffordSpin4,
      spinTangentIsometry s = (l.map fun v => Submodule.reflection (ℝ ∙ v)ᗮ).prod := by
  induction l using List.twoStepInduction with
  | nil => exact ⟨1, by simp⟩
  | singleton v =>
    have hv := hl v (by simp)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      nonzero_reflection_det v hv] at hdet
    norm_num at hdet
  | cons_cons v w l ih _ =>
    have hv := hl v (by simp)
    have hw := hl w (by simp)
    have hl' : ∀ u ∈ l, u ≠ 0 := fun u hu => hl u (by simp [hu])
    simp only [List.map_cons, List.prod_cons, isometry_det_mul,
      nonzero_reflection_det v hv, nonzero_reflection_det w hw, neg_mul, one_mul,
      neg_neg] at hdet
    obtain ⟨s, hs⟩ := ih hl' hdet
    refine ⟨spinReflectionPair (NormedSpace.normalize v) (NormedSpace.normalize w)
      (NormedSpace.norm_normalize hv) (NormedSpace.norm_normalize hw) * s, ?_⟩
    rw [map_mul, spinReflectionPair_tangent, normalized_reflection v hv,
      normalized_reflection w hw, hs]
    simp only [List.map_cons, List.prod_cons, mul_assoc]

private theorem reflectionList_filter_zero (l : List (EuclideanSpace ℝ (Fin 4))) :
    ((l.filter fun v => v ≠ 0).map fun v => Submodule.reflection (ℝ ∙ v)ᗮ).prod =
      (l.map fun v => Submodule.reflection (ℝ ∙ v)ᗮ).prod := by
  classical
  induction l with
  | nil => rfl
  | cons v l ih =>
    by_cases hv : v = 0
    · subst v
      have hz : Submodule.reflection (ℝ ∙ (0 : EuclideanSpace ℝ (Fin 4)))ᗮ = 1 := by
        apply LinearIsometryEquiv.ext
        intro x
        rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
        simp
      simpa only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.map_cons, List.prod_cons,
        hz, one_mul] using ih
    · simp only [List.filter_cons, hv, ne_eq, not_false_eq_true, decide_true,
        ↓reduceIte, List.map_cons, List.prod_cons, ih]

/-- Every positive orthogonal map of the actual Euclidean tangent model has
an actual spin lift. This is pointwise surjectivity, without a smooth lift claim. -/
theorem spinTangentIsometry_surjective_positive
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hdet : LinearMap.det R.toLinearMap = 1) :
    ∃ s : CliffordSpin4, spinTangentIsometry s = R := by
  classical
  obtain ⟨l, _, hR⟩ := R.reflections_generate_dim
  have heq : ((l.filter fun v => v ≠ 0).map
      fun v => Submodule.reflection (ℝ ∙ v)ᗮ).prod = R := by
    rw [reflectionList_filter_zero, ← hR]
  have hn : ∀ v ∈ l.filter (fun v => v ≠ 0), v ≠ 0 := by
    intro v hv
    exact of_decide_eq_true (List.mem_filter.mp hv).2
  obtain ⟨s, hs⟩ := reflectionList_lift (l.filter fun v => v ≠ 0) hn (by rwa [heq])
  exact ⟨s, hs.trans heq⟩

/-- The canonical spin-c tangent map has positive determinant, stated invariantly
on the actual linear map rather than only its coordinate matrix. -/
theorem spinCTangentIsometry_linearDet (g : CliffordSpinC4) :
    LinearMap.det (spinCTangentIsometry g).toLinearMap = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  have hm : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (spinCTangentIsometry g).toLinearMap =
      fun i j : Fin 4 => spinCTangentIsometry g (EuclideanSpace.single j 1) i := by
    ext i j
    simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
  rw [hm]
  exact spinCTangentIsometry_det g

/-- The actual spin tangent representation lands in the positive orthogonal group. -/
theorem spinTangentIsometry_linearDet (s : CliffordSpin4) :
    LinearMap.det (spinTangentIsometry s).toLinearMap = 1 := by
  simpa only [spinCTangentIsometry_mk] using
    spinCTangentIsometry_linearDet (QuotientGroup.mk (s, (1 : Circle)))

/-- Every positive orthogonal map has a genuine spin-c lift with trivial
canonical determinant character. No smooth dependence on the map is asserted. -/
theorem spinCTangentIsometry_surjective_positive
    (R : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (hdet : LinearMap.det R.toLinearMap = 1) :
    ∃ g : CliffordSpinC4, spinCTangentIsometry g = R ∧ spinCDeterminant g = 1 := by
  obtain ⟨s, hs⟩ := spinTangentIsometry_surjective_positive R hdet
  exact ⟨QuotientGroup.mk (s, (1 : Circle)), by simpa using hs, by simp⟩

/-- Exact pointwise range of the genuine spin tangent representation. -/
theorem spinTangentIsometry_range :
    Set.range spinTangentIsometry =
      {R | LinearMap.det R.toLinearMap = 1} := by
  ext R
  constructor
  · rintro ⟨s, rfl⟩
    exact spinTangentIsometry_linearDet s
  · exact spinTangentIsometry_surjective_positive R

/-- Exact pointwise range of the genuine spin-c tangent representation. -/
theorem spinCTangentIsometry_range :
    Set.range spinCTangentIsometry =
      {R | LinearMap.det R.toLinearMap = 1} := by
  ext R
  constructor
  · rintro ⟨g, rfl⟩
    exact spinCTangentIsometry_linearDet g
  · intro hR
    obtain ⟨g, hg, _⟩ := spinCTangentIsometry_surjective_positive R hR
    exact ⟨g, hg⟩

end
end IndexTheory.Index.Spin4
