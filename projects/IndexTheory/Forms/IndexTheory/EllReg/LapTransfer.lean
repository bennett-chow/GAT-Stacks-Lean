import IndexTheory.EllReg.WeylLocal
import IndexTheory.Analysis.InteriorParametrixStar

/-!
# Hodge Laplacians in every degree: supports and the model transfer

The Hodge Laplacians `Δ₀, …, Δ₄` on an oriented Riemannian four-manifold do not enlarge closed
supports, and `pullForm` (pull-back from the closed isometric model) commutes with `Δ₀` and `Δ₁`
on forms supported where the cutoff is one (`Δ₂` is `pullForm_hodgeLaplacianTwoForm`).
-/

noncomputable section

open Set Filter Topology Bundle Manifold MeasureTheory DifferentialGeometry TopologicalSpace
open scoped Manifold ContDiff

namespace IndexTheory

namespace EllReg

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "𝓘₄" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))

section Support

variable {X : Type} [TopologicalSpace X] [ChartedSpace E4 X] [IsManifold 𝓘₄ ∞ X]

theorem closure_support_star0_subset (g : SmoothRiemannianMetric 𝓘₄ X)
    (o : ManifoldOrientation 𝓘₄ X 4) (α : DifferentialForm 𝓘₄ X 0) :
    closure {x | metricHodgeStarZeroForm4 g o α x ≠ 0} ⊆ closure {x | α x ≠ 0} :=
  closure_mono fun x hx h0 => hx (by
    rw [← metricExteriorInnerAt_self_eq_zero g x, metricExteriorInnerAt_hodgeStarZeroForm4, h0,
      metricExteriorInnerAt_zero_left])

theorem closure_support_star1_subset (g : SmoothRiemannianMetric 𝓘₄ X)
    (o : ManifoldOrientation 𝓘₄ X 4) (α : DifferentialForm 𝓘₄ X 1) :
    closure {x | metricHodgeStarOneForm g o α x ≠ 0} ⊆ closure {x | α x ≠ 0} :=
  closure_mono fun x hx h0 => hx (by
    rw [← metricExteriorInnerAt_self_eq_zero g x, metricExteriorInnerAt_hodgeStarOneForm, h0,
      metricExteriorInnerAt_zero_left])

theorem closure_support_star4_subset (g : SmoothRiemannianMetric 𝓘₄ X)
    (o : ManifoldOrientation 𝓘₄ X 4) (α : DifferentialForm 𝓘₄ X 4) :
    closure {x | metricHodgeStarFourForm g o α x ≠ 0} ⊆ closure {x | α x ≠ 0} :=
  closure_mono fun x hx h0 => hx (by
    rw [← metricExteriorInnerAt_self_eq_zero g x, metricExteriorInnerAt_hodgeStarFourForm, h0,
      metricExteriorInnerAt_zero_left])

private theorem hodgeLap0_eq (g : SmoothRiemannianMetric 𝓘₄ X) (o : ManifoldOrientation 𝓘₄ X 4)
    (α : DifferentialForm 𝓘₄ X 0) :
    metricHodgeLaplacianZeroForm g o α = -metricHodgeStarFourForm g o
      (DifferentialForm.exteriorDerivative
        (metricHodgeStarOneForm g o (DifferentialForm.exteriorDerivative α))) := rfl

private theorem hodgeLap1_eq (g : SmoothRiemannianMetric 𝓘₄ X) (o : ManifoldOrientation 𝓘₄ X 4)
    (α : DifferentialForm 𝓘₄ X 1) :
    metricHodgeLaplacianOneForm g o α =
      DifferentialForm.exteriorDerivative (-metricHodgeStarFourForm g o
        (DifferentialForm.exteriorDerivative (metricHodgeStarOneForm g o α))) +
      -metricHodgeStarThreeForm g o (DifferentialForm.exteriorDerivative
        (metricHodgeStarTwoForm g o (DifferentialForm.exteriorDerivative α))) := rfl

private theorem hodgeLap3_eq (g : SmoothRiemannianMetric 𝓘₄ X) (o : ManifoldOrientation 𝓘₄ X 4)
    (α : DifferentialForm 𝓘₄ X 3) :
    metricHodgeLaplacianThreeForm g o α =
      DifferentialForm.exteriorDerivative (-metricHodgeStarTwoForm g o
        (DifferentialForm.exteriorDerivative (metricHodgeStarThreeForm g o α))) +
      -metricHodgeStarOneForm g o (DifferentialForm.exteriorDerivative
        (metricHodgeStarFourForm g o (DifferentialForm.exteriorDerivative α))) := rfl

private theorem hodgeLap4_eq (g : SmoothRiemannianMetric 𝓘₄ X) (o : ManifoldOrientation 𝓘₄ X 4)
    (α : DifferentialForm 𝓘₄ X 4) :
    metricHodgeLaplacianFourForm g o α =
      DifferentialForm.exteriorDerivative (-metricHodgeStarOneForm g o
        (DifferentialForm.exteriorDerivative (metricHodgeStarFourForm g o α))) := rfl

/-- `Δ₀` does not enlarge supports. -/
theorem closure_support_hodgeLap0_subset (g : SmoothRiemannianMetric 𝓘₄ X)
    (o : ManifoldOrientation 𝓘₄ X 4) (α : DifferentialForm 𝓘₄ X 0) :
    closure {x | metricHodgeLaplacianZeroForm g o α x ≠ 0} ⊆ closure {x | α x ≠ 0} := by
  rw [hodgeLap0_eq]
  refine (closure_support_neg_subset _).trans ((closure_support_star4_subset g o _).trans ?_)
  refine (Weyl.closure_support_exteriorDerivative_subset _).trans
    ((closure_support_star1_subset g o _).trans ?_)
  exact Weyl.closure_support_exteriorDerivative_subset α

/-- `Δ₁` does not enlarge supports. -/
theorem closure_support_hodgeLap1_subset (g : SmoothRiemannianMetric 𝓘₄ X)
    (o : ManifoldOrientation 𝓘₄ X 4) (α : DifferentialForm 𝓘₄ X 1) :
    closure {x | metricHodgeLaplacianOneForm g o α x ≠ 0} ⊆ closure {x | α x ≠ 0} := by
  rw [hodgeLap1_eq]
  refine (closure_support_add_subset _ _).trans (union_subset ?_ ?_)
  · refine (Weyl.closure_support_exteriorDerivative_subset _).trans
      ((closure_support_neg_subset _).trans ((closure_support_star4_subset g o _).trans ?_))
    exact (Weyl.closure_support_exteriorDerivative_subset _).trans
      (closure_support_star1_subset g o α)
  · refine (closure_support_neg_subset _).trans ((closure_support_star3_subset g o _).trans ?_)
    refine (Weyl.closure_support_exteriorDerivative_subset _).trans
      ((closure_support_star2_subset g o _).trans ?_)
    exact Weyl.closure_support_exteriorDerivative_subset α

/-- `Δ₃` does not enlarge supports. -/
theorem closure_support_hodgeLap3_subset (g : SmoothRiemannianMetric 𝓘₄ X)
    (o : ManifoldOrientation 𝓘₄ X 4) (α : DifferentialForm 𝓘₄ X 3) :
    closure {x | metricHodgeLaplacianThreeForm g o α x ≠ 0} ⊆ closure {x | α x ≠ 0} := by
  rw [hodgeLap3_eq]
  refine (closure_support_add_subset _ _).trans (union_subset ?_ ?_)
  · refine (Weyl.closure_support_exteriorDerivative_subset _).trans
      ((closure_support_neg_subset _).trans ((closure_support_star2_subset g o _).trans ?_))
    exact (Weyl.closure_support_exteriorDerivative_subset _).trans
      (closure_support_star3_subset g o α)
  · refine (closure_support_neg_subset _).trans ((closure_support_star1_subset g o _).trans ?_)
    refine (Weyl.closure_support_exteriorDerivative_subset _).trans
      ((closure_support_star4_subset g o _).trans ?_)
    exact Weyl.closure_support_exteriorDerivative_subset α

/-- `Δ₄` does not enlarge supports. -/
theorem closure_support_hodgeLap4_subset (g : SmoothRiemannianMetric 𝓘₄ X)
    (o : ManifoldOrientation 𝓘₄ X 4) (α : DifferentialForm 𝓘₄ X 4) :
    closure {x | metricHodgeLaplacianFourForm g o α x ≠ 0} ⊆ closure {x | α x ≠ 0} := by
  rw [hodgeLap4_eq]
  refine (Weyl.closure_support_exteriorDerivative_subset _).trans
    ((closure_support_neg_subset _).trans ((closure_support_star1_subset g o _).trans ?_))
  exact (Weyl.closure_support_exteriorDerivative_subset _).trans
    (closure_support_star4_subset g o α)

end Support

section Transfer

variable {U : Type} [TopologicalSpace U] [ChartedSpace E4 U] [IsManifold 𝓘₄ ∞ U] [T2Space U]
  {g : SmoothRiemannianMetric 𝓘₄ U} {o : ManifoldOrientation 𝓘₄ U 4} {p : U}
  (M : IsoModel g o p) (cU : C^∞⟮𝓘₄, U; 𝓘(ℝ), ℝ⟯) (hcU : tsupport cU ⊆ M.W)

theorem SupportedIn.star1 {C₀ : Set U} {φ : DifferentialForm 𝓘₄ S4 1}
    (hφ : SupportedIn M C₀ φ) : SupportedIn M C₀ (metricHodgeStarOneForm M.gN M.oN φ) :=
  hφ.of_pointwise M fun _ h => metricHodgeStarOneForm_apply_eq_zero M.gN M.oN h

theorem SupportedIn.star4 {C₀ : Set U} {φ : DifferentialForm 𝓘₄ S4 4}
    (hφ : SupportedIn M C₀ φ) : SupportedIn M C₀ (metricHodgeStarFourForm M.gN M.oN φ) :=
  hφ.of_pointwise M fun _ h => metricHodgeStarFourForm_apply_eq_zero M.gN M.oN h

/-- **The pullback commutes with `Δ₀`** on functions supported in `Ψ(C₀)`. -/
theorem pullForm_hodgeLaplacianZeroForm {C₀ : Set U} (hC₀ : IsCompact C₀) {O : Opens U}
    (hC₀O : C₀ ⊆ O) (hOV : O ≤ M.V) (hO1 : ∀ x ∈ O, cU x = 1)
    {φ : DifferentialForm 𝓘₄ S4 0} (hφ : SupportedIn M C₀ φ) :
    pullForm M cU hcU (metricHodgeLaplacianZeroForm M.gN M.oN φ) =
      metricHodgeLaplacianZeroForm g o (pullForm M cU hcU φ) := by
  have hC₀V : C₀ ⊆ M.V := hC₀O.trans hOV
  have hd := fun {k : ℕ} {ψ : DifferentialForm 𝓘₄ S4 k} (hψ : SupportedIn M C₀ ψ) =>
    pullForm_exteriorDerivative M cU hcU hC₀ hC₀O hOV hO1 hψ
  have t1 := hφ.exteriorDerivative M hC₀ hC₀V
  have t2 := t1.star1 M
  rw [hodgeLap0_eq, hodgeLap0_eq, pullForm_neg, pullForm_hodgeStarFourForm, hd t2,
    pullForm_hodgeStarOneForm, hd hφ]

/-- **The pullback commutes with `Δ₁`** on one-forms supported in `Ψ(C₀)`. -/
theorem pullForm_hodgeLaplacianOneForm {C₀ : Set U} (hC₀ : IsCompact C₀) {O : Opens U}
    (hC₀O : C₀ ⊆ O) (hOV : O ≤ M.V) (hO1 : ∀ x ∈ O, cU x = 1)
    {φ : DifferentialForm 𝓘₄ S4 1} (hφ : SupportedIn M C₀ φ) :
    pullForm M cU hcU (metricHodgeLaplacianOneForm M.gN M.oN φ) =
      metricHodgeLaplacianOneForm g o (pullForm M cU hcU φ) := by
  have hC₀V : C₀ ⊆ M.V := hC₀O.trans hOV
  have hd := fun {k : ℕ} {ψ : DifferentialForm 𝓘₄ S4 k} (hψ : SupportedIn M C₀ ψ) =>
    pullForm_exteriorDerivative M cU hcU hC₀ hC₀O hOV hO1 hψ
  have s1 := hφ.star1 M
  have s2 := s1.exteriorDerivative M hC₀ hC₀V
  have s3 := s2.star4 M
  have s4 := s3.neg M
  have t1 := hφ.exteriorDerivative M hC₀ hC₀V
  have t2 := t1.star2 M
  rw [hodgeLap1_eq, hodgeLap1_eq, pullForm_add, hd s4, pullForm_neg, pullForm_hodgeStarFourForm,
    hd s1, pullForm_hodgeStarOneForm, pullForm_neg, pullForm_hodgeStarThreeForm, hd t2,
    pullForm_hodgeStarTwoForm, hd hφ]

end Transfer

end EllReg

end IndexTheory
