/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ChernFlux.Gauge
import DifferentialGeometry.Geometry.Connection.ChartFrame.OrthonormalBasis

/-! A pointwise characterization of the Chern vector by the metric, a unit
field, its covariant derivative and the curvature. All tangent bases are allowed
in the characterization, so no choice or orientation occurs in its statement. -/
noncomputable section
open Bundle ContinuousAlternatingMap
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.FourManifold.Chern
open DifferentialGeometry.DifferentialForm Geometry.Connection Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M}
local notation "Sec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯

/-- Determinantal expression of Chern's normalized angular form in an arbitrary
orthonormal tangent basis. -/
def angularValue {T : Type*} [AddCommGroup T] [Module ℝ T] (b : Module.Basis (Fin 4) ℝ T)
    (N : T) (P : T → T) (R : T → T → T → T) (v : Fin 3 → T) : ℝ :=
  ((∑ k : Fin 3, angularCurvatureTrace b N (P (v k)) (R (v (k+1)) (v (k+2)))) +
    2*b.det ![N,P (v 0),P (v 1),P (v 2)]) / (4*Real.pi^2)

/-- The contraction of the vector against oriented metric volume equals the
angular form for every pointwise orthonormal basis. -/
def IsAngularVectorAt (g : SmoothRiemannianMetric I M) (N : Sec) (x : M)
    (z : TangentSpace I x) : Prop :=
  ∀ b : Module.Basis (Fin 4) ℝ (TangentSpace I x),
    (∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) →
      ∀ v : Fin 3 → TangentSpace I x, b.det (Fin.cons z v) =
        angularValue b (N x) ((LeviCivita g) N x)
          (fun a c w => riemannOp (LeviCivita g) x a c w) v

theorem IsAngularVectorAt.unique {N : Sec} (hdim : Module.finrank ℝ E = 4)
    {x : M} {z w : TangentSpace I x} (hz : IsAngularVectorAt g N x z)
    (hw : IsAngularVectorAt g N x w) : z = w := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let b := (smoothOrthoFrameBasis g x).reindex (finCongr hdim)
  have ho (i j : Fin 4) : g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    simp only [b,Module.Basis.reindex_apply,smoothOrthoFrameBasis_apply,
      smoothOrthoFrame_orthonormal_at_center,Equiv.apply_eq_iff_eq]
  exact OrthonormalFourFrame.eq_of_det_cons b z w fun v => (hz b ho v).trans (hw b ho v).symm

/-- The smooth vector furnished by any adapted local frame satisfies the
pointwise characterization in all orthonormal bases, with either orientation. -/
theorem OrthonormalFourFrame.isAngularVectorAt [I.Boundaryless]
    (F : OrthonormalFourFrame g) (hdim : Module.finrank ℝ E = 4)
    (x : M) : IsAngularVectorAt g (F.field 0) x (F.fluxOfForm F.boundaryForm x) := by
  intro b hb v
  have hv := congrArg (fun α : DifferentialForm I M 3 => α x v)
    (F.insertion_fluxOfForm F.boundaryForm)
  change F.volumeForm x (Fin.cons (F.fluxOfForm F.boundaryForm x) v) = F.boundaryForm x v at hv
  rw [F.volumeForm_apply,F.boundaryForm_eq_trace] at hv
  dsimp only at hv
  rw [OrthonormalFourFrame.det_change (F.basis x) b (Fin.cons _ _)] at hv
  simp_rw [angularCurvatureTrace_to_basis F hdim x b hb] at hv
  rw [OrthonormalFourFrame.det_change (F.basis x) b ![_,_,_,_], ← Finset.mul_sum] at hv
  apply mul_left_cancel₀ ((F.basis x).isUnit_det b).ne_zero
  rw [hv,angularValue]
  ring

end DifferentialGeometry.FourManifold.Chern
