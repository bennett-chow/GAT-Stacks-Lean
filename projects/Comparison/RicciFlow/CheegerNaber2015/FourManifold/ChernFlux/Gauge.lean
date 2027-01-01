/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ChernFlux.AngularFormula
import RicciFlow.CheegerNaber2015.FourManifold.ChernFlux.Vector

/-! Independence of the actual Chern flux vector under all orthonormal changes
of the adapted frame, including orientation-reversing changes. -/
noncomputable section
open Bundle ContinuousAlternatingMap
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.FourManifold.Chern.OrthonormalFourFrame
open DifferentialGeometry.DifferentialForm Geometry.Connection Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M}

/-- Change of a top determinant to any other basis. -/
theorem det_change {T : Type*} [AddCommGroup T] [Module ℝ T]
    (a b : Module.Basis (Fin 4) ℝ T) (v : Fin 4 → T) :
    a.det v = a.det b * b.det v := DFunLike.congr_fun (a.det.eq_smul_basis_det b) v

/-- Changing the three tangential frame vectors multiplies the angular form by
the relative orientation determinant. The first vector and its covariant
derivative need agree only at the evaluation point. -/
theorem boundaryForm_change_frame (F G : OrthonormalFourFrame g) (hdim : Module.finrank ℝ E = 4)
    (x : M) (hN : F.field 0 x = G.field 0 x)
    (hP : (LeviCivita g) (F.field 0) x = (LeviCivita g) (G.field 0) x)
    (v : Fin 3 → TangentSpace I x) :
    F.boundaryForm x v = (F.basis x).det (G.basis x) * G.boundaryForm x v := by
  rw [F.boundaryForm_eq_trace,G.boundaryForm_eq_trace]
  dsimp only
  simp_rw [hN,hP,angularCurvatureTrace_change_frame F G hdim]
  rw [det_change (F.basis x) (G.basis x) ![_,_,_,_], ← Finset.mul_sum]
  ring

/-- Metric volume separates vectors after contraction into its first slot. -/
theorem eq_of_det_cons {T : Type*} [AddCommGroup T] [Module ℝ T]
    (b : Module.Basis (Fin 4) ℝ T) (u w : T)
    (h : ∀ v : Fin 3 → T, b.det (Fin.cons u v) = b.det (Fin.cons w v)) : u = w := by
  apply b.repr.injective
  ext i
  have he := h (i.removeNth b)
  change b.det (Matrix.vecCons u (i.removeNth b)) = b.det (Matrix.vecCons w (i.removeNth b)) at he
  have hsign := congrArg (fun r : ℝ => (-1 : ℤ)^i.val • r) he
  change (-1 : ℤ)^i.val • b.det (Matrix.vecCons u (i.removeNth b)) =
    (-1 : ℤ)^i.val • b.det (Matrix.vecCons w (i.removeNth b)) at hsign
  rwa [← b.det.map_insertNth,← b.det.map_insertNth,Fin.insertNth_removeNth,Fin.insertNth_removeNth,
    basis_det_update,basis_det_update] at hsign

/-- The smooth Chern vector is intrinsic on the overlap of any two frame
descriptions with the same first vector and first covariant jet. -/
theorem angularFlux_change_frame (F G : OrthonormalFourFrame g) (hdim : Module.finrank ℝ E = 4)
    (x : M) (hN : F.field 0 x = G.field 0 x)
    (hP : (LeviCivita g) (F.field 0) x = (LeviCivita g) (G.field 0) x) :
    F.fluxOfForm F.boundaryForm x = G.fluxOfForm G.boundaryForm x := by
  have hv (A : OrthonormalFourFrame g) (v : Fin 3 → TangentSpace I x) :
      (A.basis x).det (Fin.cons (A.fluxOfForm A.boundaryForm x) v) = A.boundaryForm x v := by
    rw [← A.volumeForm_apply]
    exact congrArg (fun α : DifferentialForm I M 3 => α x v) (A.insertion_fluxOfForm _)
  apply eq_of_det_cons (F.basis x)
  intro v
  rw [hv,F.boundaryForm_change_frame G hdim x hN hP,← hv,
    det_change (F.basis x) (G.basis x) (Fin.cons (G.fluxOfForm G.boundaryForm x) v)]

end DifferentialGeometry.FourManifold.Chern.OrthonormalFourFrame
