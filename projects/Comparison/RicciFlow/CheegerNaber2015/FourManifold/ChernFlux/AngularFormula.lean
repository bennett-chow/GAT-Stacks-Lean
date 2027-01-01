/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ChernFlux.ChangeOfFrame

/-! An expression for the Chern form in the distinguished section, its first
covariant derivative, and the curvature endomorphism. It removes any dependence
on derivatives of the three tangential frame fields. -/
noncomputable section
open Bundle ContinuousAlternatingMap
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.FourManifold.Chern.OrthonormalFourFrame
open DifferentialGeometry.DifferentialForm Geometry.Curvature Geometry.Connection
  Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M}
local infixl:70 " ⋏ " => DifferentialForm.wedge

omit [I.Boundaryless] in
theorem curvature_on_pair (F : OrthonormalFourFrame g) (x : M) (i j : Fin 4)
    (u v : TangentSpace I x) :
    F.Ω i j x ![u,v] =
      g.inner x (F.field i x) (riemannOp (LeviCivita g) x u v (F.field j x)) := by
  obtain ⟨X,hX⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x u
  obtain ⟨Y,hY⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x v
  simpa only [hX,hY] using F.curvature_apply i j X Y x

/-- Invariant three-form formula for the angular flux. Its determinant and
axial contractions transform together under every change of orthonormal frame. -/
theorem boundaryForm_eq_trace (F : OrthonormalFourFrame g) (x : M)
    (v : Fin 3 → TangentSpace I x) :
    let N := F.field 0
    let P := fun i => (LeviCivita g) N x (v i)
    let R := fun i j => riemannOp (LeviCivita g) x (v i) (v j)
    F.boundaryForm x v =
      ((∑ k : Fin 3, angularCurvatureTrace (F.basis x) (N x) (P k) (R (k+1) (k+2))) +
        2 * (F.basis x).det ![N x,P 0,P 1,P 2]) / (4*Real.pi^2) := by
  let b := F.basis x
  let P (i : Fin 3) := (LeviCivita g) (F.field 0) x (v i)
  let R (i j : Fin 3) := riemannOp (LeviCivita g) x (v i) (v j)
  change _ = ((∑ k : Fin 3, angularCurvatureTrace b (F.field 0 x) (P k) (R (k+1) (k+2))) +
    2*b.det ![F.field 0 x,P 0,P 1,P 2]) / _
  have hθ (a : Fin 4) (i : Fin 3) :
      F.ω a 0 x (fun _ => v i) = b.repr (P i) a := (F.repr_eq_inner ..).symm
  have hΩ (a c : Fin 4) (i j : Fin 3) :
      F.Ω a c x ![v i,v j] = b.repr (R i j (b c)) a := by
    rw [F.curvature_on_pair,F.repr_eq_inner,F.basis_apply]
  have hs (i j : Fin 3) (a c : Fin 4) : b.repr (R i j (b a)) c = -b.repr (R i j (b c)) a := by
    simp only [b,F.repr_eq_inner,F.basis_apply,R,← rm04_eq_inner_riem]
    exact (mem_algebraicCurvatureTensorSubmodule_iff_symmetries.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)).2.1 ..
  have hN : F.field 0 x = b 0 := (F.basis_apply ..).symm
  rw [hN, Fin.sum_univ_three]
  simp only [angularCurvatureTrace_normal b _ _ (hs _ _),det_normal_triple]
  rw [F.boundaryForm_curvature,comm21 (F.ω 1 0 ⋏ F.ω 2 0) (F.ω 3 0)]
  let W (a : DifferentialForm I M 1) (c : DifferentialForm I M 2) :=
    wedgeProduct (a x) (c x) (ContinuousLinearMap.mul ℝ ℝ) v
  change _ * (W _ _ + W _ _ + W _ _ + W _ _ + W _ _) = _
  simp only [W,wedge_one_two,hθ,hΩ]
  have H (i j : Fin 3) : (F.ω 1 0 ⋏ F.ω 2 0) x ![v i,v j] =
      b.repr (P i) 1 * b.repr (P j) 2 - b.repr (P j) 1 * b.repr (P i) 2 := by
    change wedgeProduct (F.ω 1 0 x) (F.ω 2 0 x) _ _ = _
    rw [wedge_one_one,hθ,hθ,hθ,hθ]
  simp only [H]
  change _ = ((_ + _ + _) + 2 * _) / (4*Real.pi^2)
  norm_num only [Fin.reduceAdd,Fin.isValue]
  ring

end DifferentialGeometry.FourManifold.Chern.OrthonormalFourFrame
