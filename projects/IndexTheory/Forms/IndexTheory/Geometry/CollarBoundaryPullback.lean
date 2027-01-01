import IndexTheory.Geometry.CollarPullDirac

/-!
# Green boundary forms in an isometric product neck

Slice pullback is the actual pullback along the parametrized boundary. Naturality of the
Hodge star identifies the ambient Green boundary form with its product-collar expression.
-/
noncomputable section
open Set Bundle Manifold DifferentialGeometry TopologicalSpace
open scoped Manifold ContDiff Topology

namespace IndexTheory.Collar
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (c : PartialDiffeomorph (ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) (Y × ℝ) M ∞)
  (t : ℝ) (hsource : ∀ y, (y, t) ∈ c.source)

include hsource

omit [IsManifold (𝓡 3) ∞ Y] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A whole slice in a partial diffeomorphism's source gives a smooth parametrized slice. -/
theorem contMDiff_collarSlice :
    ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ (fun y => c (y, t)) :=
  c.contMDiffOn.comp_contMDiff (contMDiff_slice t) hsource

/-- If the cutoff is one on the slice, its cut-off pullback is the actual boundary pullback. -/
theorem slice_collarPull_eq_pullback
    (χ : C^∞⟮ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯)
    (hχ : tsupport χ ⊆ c.source) (hχ1 : ∀ y, χ (y, t) = 1)
    {k : ℕ} (α : DifferentialForm 𝓘(ℝ, E) M k) :
    slice t (collarPull c χ hχ α) =
      DifferentialForm.pullback (fun y => c (y, t)) (contMDiff_collarSlice c t hsource) α := by
  apply ContMDiffSection.ext
  intro y
  rw [slice, DifferentialForm.pullback_apply, collarPull_apply_of_mem c χ hχ α (hsource y),
    hχ1 y, one_smul, DifferentialForm.pullback_apply]
  have hd := mfderiv_comp (g := c) (f := fun y : Y => (y, t)) (x := y)
    (hg := c.mdifferentiableAt (by simp) (hsource y))
    (hf := (contMDiff_slice t).mdifferentiableAt (by simp))
  erw [hd]
  ext v
  rfl

variable [T2Space Y] [FiniteDimensional ℝ E]
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (o : ManifoldOrientation 𝓘(ℝ, E) M 4)

local notation "FormsM" => DifferentialForm 𝓘(ℝ, E) M 0 × DifferentialForm 𝓘(ℝ, E) M 1 ×
  DifferentialForm 𝓘(ℝ, E) M 2 × DifferentialForm 𝓘(ℝ, E) M 3 × DifferentialForm 𝓘(ℝ, E) M 4

/-- The actual Green boundary form pulls back to its product expression on an isometric neck. -/
theorem pullback_diracBoundaryForm_eq_slice
    (χ : C^∞⟮ModelWithCorners.prod (𝓡 3) 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯)
    (hχ : tsupport χ ⊆ c.source) (hχ1 : ∀ y, χ (y, t) = 1)
    {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
    (α β : FormsM) :
    DifferentialForm.pullback (fun y => c (y, t)) (contMDiff_collarSlice c t hsource)
      (diracBoundaryForm g o α β) =
    slice t (diracBoundaryForm (productMetric h) (timeFirstOrientation h oY)
      (collarPullT c χ hχ α) (collarPullT c χ hχ β)) := by
  have hn {k : ℕ} (η : DifferentialForm 𝓘(ℝ, E) M k) :
      DifferentialForm.pullback (fun y => c (y, t)) (contMDiff_collarSlice c t hsource) (-η) =
        -DifferentialForm.pullback (fun y => c (y, t)) (contMDiff_collarSlice c t hsource) η :=
    (DifferentialForm.pullbackLinearMap (fun y => c (y, t))
      (contMDiff_collarSlice c t hsource) k).map_neg η
  simp only [diracBoundaryForm, sub_eq_add_neg, diracBoundaryHalf,
    DifferentialForm.pullback_add, hn, DifferentialForm.pullback_wedge]
  simp only [← slice_collarPull_eq_pullback c t hsource χ hχ hχ1,
    collarPull_hodgeStarOneForm hc hχV, collarPull_hodgeStarTwoForm hc hχV,
    collarPull_hodgeStarThreeForm hc hχV, collarPull_hodgeStarFourForm hc hχV,
    collarPullT, slice_add, slice_neg, slice_wedge]

end IndexTheory.Collar
