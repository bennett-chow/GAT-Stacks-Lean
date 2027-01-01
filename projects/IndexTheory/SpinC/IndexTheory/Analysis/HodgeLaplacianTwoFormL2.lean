import IndexTheory.Analysis.InverseResolventSelfAdjoint
import IndexTheory.Analysis.HodgeSobolevEnergy

/-! # The self-adjoint L² realization of the two-form Hodge Laplacian

Its domain is the range of the actual shifted curvature resolvent. The partial
linear operator is its inverse minus the canonical shift. The smooth-core law
and completed energy identity identify the differential action and positivity.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff RealInnerProductSpace

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

/-- The actual two-form Hodge operator on its resolvent domain in alternating L². -/
def hodgeLaplacianTwoFormL2 (g : SmoothRiemannianMetric I M) :
    (tensorL2AlternatingProjection g 2).range →ₗ.[ℝ]
      (tensorL2AlternatingProjection g 2).range :=
  (-(‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
    (LinearMap.id : (tensorL2AlternatingProjection g 2).range →ₗ[ℝ]
      (tensorL2AlternatingProjection g 2).range)) +ᵥ
    ((twoFormCurvatureShiftedResolvent g).toLinearMap.toPMap ⊤).inverse

/-- The operator domain is exactly the actual resolvent range. -/
@[simp] theorem hodgeLaplacianTwoFormL2_domain (g : SmoothRiemannianMetric I M) :
    (hodgeLaplacianTwoFormL2 g).domain = (twoFormCurvatureShiftedResolvent g).range := by
  rw [hodgeLaplacianTwoFormL2, LinearPMap.vadd_domain, LinearPMap.inverse_domain]
  ext y
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨x, Submodule.mem_top⟩, hx⟩

/-- Inverting the actual shifted resolvent gives the unshifted operator action. -/
theorem hodgeLaplacianTwoFormL2_apply_resolvent (g : SmoothRiemannianMetric I M)
    (f : (tensorL2AlternatingProjection g 2).range) :
    hodgeLaplacianTwoFormL2 g
        ⟨twoFormCurvatureShiftedResolvent g f,
          by rw [hodgeLaplacianTwoFormL2_domain]; exact ⟨f, rfl⟩⟩ =
      f - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
        twoFormCurvatureShiftedResolvent g f := by
  let R := twoFormCurvatureShiftedResolvent g
  have hker : (R.toLinearMap.toPMap ⊤).ker = ⊥ := by
    rw [LinearMap.toPMap_ker,
      LinearMap.ker_eq_bot.mpr (twoFormCurvatureShiftedResolvent_injective g), inf_bot_eq]
  have hInv (hx : R f ∈ (R.toLinearMap.toPMap ⊤).inverse.domain) :
      (R.toLinearMap.toPMap ⊤).inverse ⟨R f, hx⟩ = f :=
    LinearPMap.inverse_apply_eq hker (x := ⟨f, Submodule.mem_top⟩) rfl
  have hx : R f ∈ (R.toLinearMap.toPMap ⊤).inverse.domain := by
    rw [LinearPMap.inverse_domain]
    exact ⟨⟨f, Submodule.mem_top⟩, rfl⟩
  change -(‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • R f +
    (R.toLinearMap.toPMap ⊤).inverse ⟨R f, hx⟩ =
      f - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • R f
  calc
    _ = -(‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • R f + f :=
      congrArg (fun v => -(‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • R f + v)
        (hInv hx)
    _ = _ := by rw [neg_smul, sub_eq_add_neg, add_comm]

/-- The shifted operator has the actual resolvent as a left inverse on its domain. -/
theorem twoFormCurvatureShiftedResolvent_hodgeLaplacianTwoFormL2
    (g : SmoothRiemannianMetric I M) (u : (hodgeLaplacianTwoFormL2 g).domain) :
    twoFormCurvatureShiftedResolvent g
        (hodgeLaplacianTwoFormL2 g u +
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
            (u : (tensorL2AlternatingProjection g 2).range)) = u := by
  obtain ⟨f, hf⟩ := (show (u : (tensorL2AlternatingProjection g 2).range) ∈
      (twoFormCurvatureShiftedResolvent g).range by
    rw [← hodgeLaplacianTwoFormL2_domain]; exact u.property)
  have hu : u = ⟨twoFormCurvatureShiftedResolvent g f,
      by rw [hodgeLaplacianTwoFormL2_domain]; exact ⟨f, rfl⟩⟩ := Subtype.ext hf.symm
  rw [hu, hodgeLaplacianTwoFormL2_apply_resolvent]
  change twoFormCurvatureShiftedResolvent g
    (f - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
      twoFormCurvatureShiftedResolvent g f +
      (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
        twoFormCurvatureShiftedResolvent g f) = twoFormCurvatureShiftedResolvent g f
  rw [sub_add_cancel]

/-- The actual L² Hodge realization equals its densely defined adjoint. -/
theorem hodgeLaplacianTwoFormL2_isSelfAdjoint (g : SmoothRiemannianMetric I M) :
    IsSelfAdjoint (hodgeLaplacianTwoFormL2 g) :=
  isSelfAdjoint_vadd_inverse (twoFormCurvatureShiftedResolvent g)
    (twoFormCurvatureShiftedResolvent_isSelfAdjoint g)
    (twoFormCurvatureShiftedResolvent_injective g)
    (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)

/-- The resolvent domain is dense in the actual alternating L² space. -/
theorem hodgeLaplacianTwoFormL2_dense_domain (g : SmoothRiemannianMetric I M) :
    Dense ((hodgeLaplacianTwoFormL2 g).domain :
      Set (tensorL2AlternatingProjection g 2).range) :=
  (hodgeLaplacianTwoFormL2_isSelfAdjoint g).dense_domain

/-- The graph of the actual Hodge realization is closed. -/
theorem hodgeLaplacianTwoFormL2_isClosed (g : SmoothRiemannianMetric I M) :
    (hodgeLaplacianTwoFormL2 g).IsClosed :=
  (hodgeLaplacianTwoFormL2_isSelfAdjoint g).isClosed

/-- Every actual smooth two-form belongs to the operator domain. -/
theorem smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    smoothFormToAlternatingL2 g 2 α ∈ (hodgeLaplacianTwoFormL2 g).domain := by
  rw [hodgeLaplacianTwoFormL2_domain]
  exact ⟨smoothFormToAlternatingL2 g 2 (metricHodgeLaplacianTwoForm g o α +
    (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • α),
    twoFormCurvatureShiftedResolvent_smoothForm g o α⟩

/-- On actual smooth forms the realization is the differential Hodge Laplacian. -/
theorem hodgeLaplacianTwoFormL2_smoothFormToAlternatingL2
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    hodgeLaplacianTwoFormL2 g
        ⟨smoothFormToAlternatingL2 g 2 α,
          smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain g o α⟩ =
      smoothFormToAlternatingL2 g 2 (metricHodgeLaplacianTwoForm g o α) := by
  let f := smoothFormToAlternatingL2 g 2 (metricHodgeLaplacianTwoForm g o α +
    (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • α)
  have hcore : twoFormCurvatureShiftedResolvent g f = smoothFormToAlternatingL2 g 2 α :=
    twoFormCurvatureShiftedResolvent_smoothForm g o α
  have h := hodgeLaplacianTwoFormL2_apply_resolvent g f
  have harg :
      (⟨twoFormCurvatureShiftedResolvent g f,
        by rw [hodgeLaplacianTwoFormL2_domain]; exact ⟨f, rfl⟩⟩ :
          (hodgeLaplacianTwoFormL2 g).domain) =
      ⟨smoothFormToAlternatingL2 g 2 α,
        smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain g o α⟩ :=
    Subtype.ext hcore
  rw [harg, hcore] at h
  rw [h]
  simp only [f, map_add, map_smul, add_sub_cancel_right]

/-- The actual completed Hodge energy is nonnegative on the full operator domain. -/
theorem hodgeLaplacianTwoFormL2_inner_nonneg
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (u : (hodgeLaplacianTwoFormL2 g).domain) :
    0 ≤ ⟪hodgeLaplacianTwoFormL2 g u, (u : (tensorL2AlternatingProjection g 2).range)⟫ := by
  obtain ⟨f, hf⟩ := (show (u : (tensorL2AlternatingProjection g 2).range) ∈
      (twoFormCurvatureShiftedResolvent g).range by
    rw [← hodgeLaplacianTwoFormL2_domain]; exact u.property)
  have hu : u = ⟨twoFormCurvatureShiftedResolvent g f,
      by rw [hodgeLaplacianTwoFormL2_domain]; exact ⟨f, rfl⟩⟩ := Subtype.ext hf.symm
  rw [hu, hodgeLaplacianTwoFormL2_apply_resolvent]
  change 0 ≤ ⟪(f : TensorL2 0 2 g) -
    (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
      (twoFormCurvatureShiftedResolvent g f : TensorL2 0 2 g),
    (twoFormCurvatureShiftedResolvent g f : TensorL2 0 2 g)⟫
  rw [inner_sub_left, real_inner_smul_left]
  exact sub_nonneg.mpr (twoFormCurvatureShiftedResolvent_hodge_bound g o f)

end IndexTheory.Analysis
