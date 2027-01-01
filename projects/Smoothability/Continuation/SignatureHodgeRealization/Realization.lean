import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Continuation.SignatureHodgeCore.SmoothHodge

/-! The original self-adjoint Hodge Laplacian on the actual shifted resolvent range. -/
noncomputable section
open scoped RealInnerProductSpace

namespace IndexTheory.Analysis
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
private theorem inverse_domain (R : V →L[ℝ] V) :
    (R.toLinearMap.toPMap ⊤).inverse.domain = R.range := by
  rw [LinearPMap.inverse_domain]
  ext y
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨x, Submodule.mem_top⟩, hx⟩

omit [CompleteSpace V] in
private theorem inverse_apply (R : V →L[ℝ] V) (hi : Function.Injective R)
    (x : V) (hx : R x ∈ (R.toLinearMap.toPMap ⊤).inverse.domain) :
    (R.toLinearMap.toPMap ⊤).inverse ⟨R x, hx⟩ = x := by
  have hker : (R.toLinearMap.toPMap ⊤).ker = ⊥ := by
    rw [LinearMap.toPMap_ker, LinearMap.ker_eq_bot.mpr hi, inf_bot_eq]
  exact LinearPMap.inverse_apply_eq hker (x := ⟨x, Submodule.mem_top⟩) rfl

/-- Subtracting a real scalar from the inverse of a bounded injective
self-adjoint operator gives a self-adjoint partial linear operator. -/
theorem isSelfAdjoint_vadd_inverse (R : V →L[ℝ] V)
    (hs : IsSelfAdjoint R) (hi : Function.Injective R) (c : ℝ) :
    IsSelfAdjoint (((-c) • (LinearMap.id : V →ₗ[ℝ] V)) +ᵥ
      (R.toLinearMap.toPMap ⊤).inverse) := by
  let A := ((-c) • (LinearMap.id : V →ₗ[ℝ] V)) +ᵥ
    (R.toLinearMap.toPMap ⊤).inverse
  have hsym (u v : V) : ⟪R u, v⟫ = ⟪u, R v⟫ := hs.isSymmetric u v
  have hdom : A.domain = R.range := inverse_domain R
  have hdense : Dense (A.domain : Set V) := by
    rw [hdom, Submodule.dense_iff_topologicalClosure_eq_top,
      Submodule.topologicalClosure_eq_top_iff, hs.isSymmetric.orthogonal_range]
    exact LinearMap.ker_eq_bot.mpr hi
  have happly (x : V) (hx : R x ∈ A.domain) :
      A ⟨R x, hx⟩ = (-c) • R x + x := by
    change (-c) • R x + (R.toLinearMap.toPMap ⊤).inverse ⟨R x, hx⟩ = _
    rw [inverse_apply R hi]
  have hformal : A.IsFormalAdjoint A := by
    intro x y
    obtain ⟨u, hu⟩ := (show (x : V) ∈ R.range by rw [← hdom]; exact x.property)
    obtain ⟨v, hv⟩ := (show (y : V) ∈ R.range by rw [← hdom]; exact y.property)
    have hx : x = ⟨R u, hu ▸ x.property⟩ := Subtype.ext hu.symm
    have hy : y = ⟨R v, hv ▸ y.property⟩ := Subtype.ext hv.symm
    rw [hx, hy, happly, happly]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right]
    rw [hsym u v]
  have hle : A ≤ A.adjoint := hformal.le_adjoint hdense
  have hreverse : A.adjoint.domain ≤ A.domain := by
    intro y hy
    let z := A.adjoint ⟨y, hy⟩
    have heq : R (z + c • y) = y := by
      apply ext_inner_right ℝ
      intro x
      have hx : R x ∈ A.domain := by rw [hdom]; exact ⟨x, rfl⟩
      have htest := (LinearPMap.adjoint_isFormalAdjoint hdense) ⟨y, hy⟩ ⟨R x, hx⟩
      rw [happly] at htest
      change ⟪z, R x⟫ = _ at htest
      rw [hsym (z + c • y) x]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right] at htest ⊢
      linarith
    rw [hdom]
    exact ⟨z + c • y, heq⟩
  change A.adjoint = A
  exact (LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 hreverse)).symm

end IndexTheory.Analysis

open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Integral.L2
open scoped Manifold ContDiff RealInnerProductSpace

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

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

/-- An L² pair lies in the Hodge graph exactly when the original shifted resolvent
sends its shifted second entry back to the first. -/
theorem mem_hodgeLaplacianTwoFormL2_graph_iff (g : SmoothRiemannianMetric I M)
    (u w : (tensorL2AlternatingProjection g 2).range) :
    (u, w) ∈ (hodgeLaplacianTwoFormL2 g).graph ↔
      twoFormCurvatureShiftedResolvent g
        (w + (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • u) = u := by
  constructor
  · intro h
    obtain ⟨v, hv, hw⟩ := (hodgeLaplacianTwoFormL2 g).mem_graph_iff.mp h
    change (v : (tensorL2AlternatingProjection g 2).range) = u at hv
    change hodgeLaplacianTwoFormL2 g v = w at hw
    rw [← hv, ← hw]
    exact twoFormCurvatureShiftedResolvent_hodgeLaplacianTwoFormL2 g v
  · intro h
    let c := ‖alternatingL2TwoFormCurvaturePotential g‖ + 1
    let f := w + c • u
    have hdom : twoFormCurvatureShiftedResolvent g f ∈ (hodgeLaplacianTwoFormL2 g).domain := by
      rw [hodgeLaplacianTwoFormL2_domain]
      exact ⟨f, rfl⟩
    apply (hodgeLaplacianTwoFormL2 g).mem_graph_iff.mpr
    refine ⟨⟨twoFormCurvatureShiftedResolvent g f, hdom⟩, h, ?_⟩
    change hodgeLaplacianTwoFormL2 g ⟨twoFormCurvatureShiftedResolvent g f, hdom⟩ = w
    rw [hodgeLaplacianTwoFormL2_apply_resolvent]
    change f - c • twoFormCurvatureShiftedResolvent g f = w
    change twoFormCurvatureShiftedResolvent g f = u at h
    rw [h]
    exact add_sub_cancel_right w (c • u)

variable [BoundarylessManifold I M]

/-- Every actual smooth two-form belongs to the operator domain. -/
theorem smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) :
    smoothFormToAlternatingL2 g 2 α ∈ (hodgeLaplacianTwoFormL2 g).domain := by
  rw [hodgeLaplacianTwoFormL2_domain]
  exact ⟨smoothFormToAlternatingL2 g 2 (metricHodgeLaplacianTwoForm g o α +
    (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • α),
    twoFormCurvatureShiftedResolvent_metricHodgeLaplacian g o α⟩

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
    twoFormCurvatureShiftedResolvent_metricHodgeLaplacian g o α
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

end IndexTheory.Analysis
