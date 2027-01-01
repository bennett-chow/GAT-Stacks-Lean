/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ChernFlux.VolumeForm
import RicciFlow.Geometry.Hodge.Insertion
import DifferentialGeometry.Geometry.Connection.DivergenceCovariantTrace

/-! The exterior derivative of oriented metric flux is intrinsic divergence times
the metric volume. The normalization is the one in the sharp sublevel divergence theorem. -/
noncomputable section
open Bundle ContinuousAlternatingMap
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.FourManifold.Chern.OrthonormalFourFrame
open DifferentialGeometry.DifferentialForm Geometry.Curvature Geometry.Connection
  Geometry.Riemannian Geometry.Operator Integral.DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M}
local notation "Sec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
local notation "d" => DifferentialForm.exteriorDerivative

/-- The Stokes integrand of a Riemannian flux vector equals its divergence,
including the value on an arbitrary tuple in the tangent space. -/
theorem exteriorDerivative_flux (F : OrthonormalFourFrame g) (Y : Sec) (x : M)
    (v : Fin 4 → TangentSpace I x) :
    d (insertion Y F.volumeForm) x v = divergenceG g Y x * (F.basis x).det v := by
  let b := F.basis x
  let D := LeviCivita g
  have hp (i : Fin 4) (w : TangentSpace I x) :
      (-1 : ℤ)^i.val • F.volumeForm x (Matrix.vecCons w (i.removeNth b)) = b.repr w i := by
    rw [F.volumeForm_apply]
    change (-1 : ℤ)^i.val • b.det (Matrix.vecCons w (i.removeNth b)) = _
    rw [← b.det.map_insertNth, Fin.insertNth_removeNth, basis_det_update]
  have hD (X : TangentSpace I x) :
      D.alternating 3 (insertion Y F.volumeForm) x X = (F.volumeForm x).curryLeft (D Y x X) := by
    rw [alternating_insertion]
    change ((LeviCivita g).alternating 4 F.volumeForm x X).curryLeft (Y x) + _ = _
    rw [F.volumeForm_parallel]
    ext a
    simp
  have hB : d (insertion Y F.volumeForm) x b = divergenceG g Y x := by
    rw [exteriorDerivative_eq_uncurryFin_leviCivita g,uncurryFin_apply]
    change (∑ i : Fin 4, (-1 : ℤ)^i.val •
      D.alternating 3 (insertion Y F.volumeForm) x (b i) (i.removeNth b)) = _
    simp only [hD,ContinuousAlternatingMap.curryLeft_apply_apply,hp]
    rw [divergence_g_eq_leviCivita_divergence_of_isInteriorPoint g Y
      (by simp [I.interior_eq_univ])]
    change _ = LinearMap.trace ℝ (TangentSpace I x) (D Y x).toLinearMap
    simp only [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, Matrix.diag,
      LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe]
  have he := (d (insertion Y F.volumeForm) x).toAlternatingMap.eq_smul_basis_det b
  exact (DFunLike.congr_fun he v).trans (by
    change d (insertion Y F.volumeForm) x b * b.det v = _
    rw [hB])

/-- Any smooth flux vector whose contraction with the metric volume equals Chern's
angular three-form has divergence minus the intrinsic Euler curvature density. -/
theorem divergence_of_angular_flux [I.Boundaryless] (F : OrthonormalFourFrame g)
    (hdim : Module.finrank ℝ E = 4) (Y : Sec) (hY : insertion Y F.volumeForm = F.boundaryForm)
    (x : M) : divergenceG g Y x = -eulerCurvatureDensity g x := by
  have he := F.exteriorDerivative_flux Y x (F.basis x)
  rw [hY,F.exteriorDerivative_boundaryForm hdim,Module.Basis.det_self,mul_one,mul_one] at he
  exact he.symm

end DifferentialGeometry.FourManifold.Chern.OrthonormalFourFrame
