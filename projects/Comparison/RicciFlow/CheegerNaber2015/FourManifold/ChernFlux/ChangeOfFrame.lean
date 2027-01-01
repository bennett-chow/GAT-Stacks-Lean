/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ChernFlux.AngularContraction

/-! The axial contraction of the Riemann tensor changes only by the relative
orientation determinant of two orthonormal frames. -/
noncomputable section
open Bundle ContinuousAlternatingMap
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.FourManifold.Chern
open DifferentialGeometry.DifferentialForm Geometry.Curvature Geometry.Connection
  Geometry.Riemannian Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M}

/-- The trace of any bilinear form in an orthonormal frame agrees with
the trace in an arbitrary orthonormal tangent basis at the same point. -/
theorem metric_trace_to_basis (F : OrthonormalFourFrame g) (hdim : Module.finrank ℝ E = 4)
    (x : M) (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    ∑ i, B (F.basis x i) (F.basis x i) = ∑ i, B (b i) (b i) := by
  let e := finCongr hdim
  have ho (i j) :
      g.inner x (F.basis x (e i)) (F.basis x (e j)) = if i = j then 1 else 0 := by
    simp only [F.basis_apply,F.orthonormal,e.injective.eq_iff]
  rw [← e.sum_comp (fun i => B (F.basis x i) (F.basis x i)),
      ← e.sum_comp (fun i => B (b i) (b i))]
  exact (orthonormal_basis_bilin_trace g x B _ ho).trans
    (orthonormal_basis_bilin_trace g x B (fun i => b (e i))
      (fun i j => by simp only [hb,e.injective.eq_iff])).symm

private def axialBilinear {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (vol : T [⋀^Fin 4]→L[ℝ] ℝ) (N u : T) (R : T →L[ℝ] T) : T →L[ℝ] T →L[ℝ] ℝ :=
  let K := ((vol.curryLeft N).curryLeft u).toContinuousMultilinearMap.curryLeft
  let B := (continuousMultilinearCurryFin1 ℝ T ℝ).toContinuousLinearEquiv
    |>.toContinuousLinearMap.comp K
  ((ContinuousLinearMap.compL ℝ T T ℝ).flip R).comp B

private theorem axialBilinear_apply {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (vol : T [⋀^Fin 4]→L[ℝ] ℝ) (N u : T) (R : T →L[ℝ] T) (a b : T) :
    axialBilinear vol N u R a b = vol ![N,u,a,R b] := by
  change vol (Fin.cons N (Fin.cons u (Fin.cons a (fun _ : Fin 1 => R b)))) = _
  congr 1; funext i; fin_cases i <;> rfl

/-- Under any change of orthonormal tangent basis the axial contraction
transforms by the relative orientation determinant. -/
theorem angularCurvatureTrace_to_basis (F : OrthonormalFourFrame g) (hdim : Module.finrank ℝ E = 4)
    (x : M) (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (N u : TangentSpace I x)
    (R : TangentSpace I x →L[ℝ] TangentSpace I x) :
    angularCurvatureTrace (F.basis x) N u R =
      (F.basis x).det b * angularCurvatureTrace b N u R := by
  have h := metric_trace_to_basis F hdim x b hb (axialBilinear (F.volumeForm x) N u R)
  simp only [axialBilinear_apply, F.volumeForm_apply] at h
  unfold angularCurvatureTrace
  rw [h,(F.basis x).det.eq_smul_basis_det b]
  simp only [AlternatingMap.smul_apply,smul_eq_mul,Module.Basis.det_self,mul_one,
    ← Finset.mul_sum]
  ring

theorem angularCurvatureTrace_change_frame (F G : OrthonormalFourFrame g)
    (hdim : Module.finrank ℝ E = 4) (x : M) (N u : TangentSpace I x)
    (R : TangentSpace I x →L[ℝ] TangentSpace I x) :
    angularCurvatureTrace (F.basis x) N u R =
      (F.basis x).det (G.basis x) * angularCurvatureTrace (G.basis x) N u R :=
  angularCurvatureTrace_to_basis F hdim x _ (fun i j => by
    simp only [G.basis_apply,G.orthonormal]) N u R

end DifferentialGeometry.FourManifold.Chern
