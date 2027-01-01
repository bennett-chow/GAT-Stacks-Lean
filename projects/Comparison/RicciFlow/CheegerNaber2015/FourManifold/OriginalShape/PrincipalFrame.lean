/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.OriginalShape.Slice
import RicciFlow.CheegerNaber2015.FourManifold.Boundary.ChernDensity

/-! Principal directions of the original second fundamental form on the quotient slice. -/
noncomputable section
open Manifold Set
open scoped Manifold ContDiff InnerProductSpace
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Connection Geometry.Operator
  Tensor0SBundle Metric.SplitCone

local notation "V₄" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {Q : RoundSphereQuotient V₄ 3}

/-- Raise a covector index using the actual induced metric at the angular point. -/
def angularShapeOperator (h : SmoothRiemannianMetric (𝓡 3) Q.Q) (z : Q.Q)
    (B : LinearMap.BilinForm ℝ (TangentSpace (𝓡 3) z)) :
    Module.End ℝ (TangentSpace (𝓡 3) z) :=
  (tangentFlatEquiv h z).symm.toLinearMap.comp B

theorem inner_angularShapeOperator (h : SmoothRiemannianMetric (𝓡 3) Q.Q) (z : Q.Q)
    (B : LinearMap.BilinForm ℝ (TangentSpace (𝓡 3) z)) (v w : TangentSpace (𝓡 3) z) :
    h.inner z (angularShapeOperator h z B v) w = B v w := by
  change (tangentFlatEquiv h z ((tangentFlatEquiv h z).symm (B v))) w = _
  rw [LinearEquiv.apply_symm_apply]

/-- A symmetric angular bilinear form has a true orthonormal basis of principal directions
for its induced metric. This construction works at repeated eigenvalues as well. -/
theorem exists_principal_angular_basis (h : SmoothRiemannianMetric (𝓡 3) Q.Q) (z : Q.Q)
    (B : LinearMap.BilinForm ℝ (TangentSpace (𝓡 3) z)) (hB : ∀ v w, B v w = B w v) :
    ∃ (b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) z)) (κ : Fin 3 → ℝ),
      (∀ i j, h.inner z (b i) (b j) = if i = j then 1 else 0) ∧
      ∀ i, angularShapeOperator h z B (b i) = κ i • b i := by
  classical
  let D := (tangentMetricData h z).metric
  let : InnerProductSpace.Core ℝ (TangentSpace (𝓡 3) z) := D.toCore
  let : NormedAddCommGroup (TangentSpace (𝓡 3) z) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ _ _ _ _ D.toCore
  let : InnerProductSpace ℝ (TangentSpace (𝓡 3) z) :=
    @InnerProductSpace.ofCore ℝ _ _ _ _ D.toCore.toCore
  let S := angularShapeOperator h z B
  have hS : S.IsSymmetric := by
    intro v w
    rw [MetricFiberData.toCore_inner D,MetricFiberData.toCore_inner D]
    change h.inner z (S v) w = h.inner z v (S w)
    rw [h.symm z v (S w)]
    exact (inner_angularShapeOperator ..).trans 
      ((hB v w).trans (inner_angularShapeOperator ..).symm)
  have hn : Module.finrank ℝ (TangentSpace (𝓡 3) z) = 3 := finrank_euclideanSpace_fin
  let b := hS.eigenvectorBasis hn
  refine ⟨b.toBasis,hS.eigenvalues hn,?_,fun i => hS.apply_eigenvectorBasis hn i⟩
  intro i j
  exact (MetricFiberData.toCore_inner D (b i) (b j)).symm.trans (b.inner_eq_ite i j)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold (𝓡 4) ∞ M]
  {g : SmoothRiemannianMetric (𝓡 4) M} {p : M}
  {e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞} {u : M → ℝ}

/-- Restrict the normalized ambient Hessian to the tangent bundle of the quotient slice. -/
def sliceSecondForm (g : SmoothRiemannianMetric (𝓡 4) M) (u : M → ℝ)
    (j : Q.Q → M) (z : Q.Q) : LinearMap.BilinForm ℝ (TangentSpace (𝓡 3) z) :=
  (Real.sqrt (normGradSqFun g u (j z)))⁻¹ •
    (hessFun g u (j z)).compl₁₂ (mfderiv (𝓡 3) (𝓡 4) j z).toLinearMap
      (mfderiv (𝓡 3) (𝓡 4) j z).toLinearMap

theorem sliceSecondForm_symm (g : SmoothRiemannianMetric (𝓡 4) M) {u : M → ℝ}
    (hu : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ u) (j : Q.Q → M) (z : Q.Q) (v w : TangentSpace (𝓡 3) z) :
    sliceSecondForm g u j z v w = sliceSecondForm g u j z w v := by
  change _ * hessFun g u (j z) _ _ = _ * hessFun g u (j z) _ _
  rw [hessFun_symm_of_boundaryless g hu (j z)]

/-- The derivative of the original angular parametrization is tangent to the sublevel. -/
theorem IsBoundaryRadius.angular_derivative (H : IsBoundaryRadius Q g p e u)
    (he : roundShell Q (1 / 2) 2 ⊆ e.source) {r : positiveRadius}
    (hr : r.val ∈ Ioo (11 / 8 : ℝ) (13 / 8)) (z : Q.Q) :
    let j (q : Q.Q) := e (r,q)
    u (j z) = r.val ∧ 0 < normGradSqFun g u (j z) ∧
      ∀ w, mfderiv (𝓡 4) 𝓘(ℝ) u (j z) (mfderiv (𝓡 3) (𝓡 4) j z w) = 0 := by
  let j (q : Q.Q) := e (r,q)
  have hs (q : Q.Q) : (r,q) ∈ roundShell Q (1/2) 2 := ⟨by linarith [hr.1],by linarith [hr.2]⟩
  have hc (q : Q.Q) : u (j q) = r.val :=
    (H.model _ (hs q)).trans (collarRadiusProfile_middle ⟨hr.1.le,hr.2.le⟩)
  refine ⟨hc z,?_,?_⟩
  · apply lt_of_le_of_ne (normGradSqFun_nonneg ..)
    intro h
    obtain ⟨a,ha⟩ := H.exists_unit_derivative he (j z) (hc z ▸ hr)
    rw [normGradSqFun_eq_zero_iff.mp h.symm] at ha
    exact zero_ne_one (show (0:ℝ) = 1 from ha)
  · have hj := (angular_slice_immersion r (fun q => he (hs q))).1
    have hd := mfderiv_comp z (H.smooth.mdifferentiableAt (by simp))
      (hj.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
    change mfderiv (𝓡 3) 𝓘(ℝ) (u ∘ j) z = _ at hd
    have hconst : u ∘ j = fun _ => r.val := funext hc
    rw [hconst,mfderiv_const] at hd
    intro w
    exact congrArg (fun A : TangentSpace (𝓡 3) z →L[ℝ] ℝ => A w) hd.symm

end DifferentialGeometry.FourManifold
