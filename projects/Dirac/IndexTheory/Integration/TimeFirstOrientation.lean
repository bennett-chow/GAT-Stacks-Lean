import IndexTheory.Integration.ProductVolume4
import IndexTheory.Integration.MetricVolumeBasisOrientation
import Mathlib.LinearAlgebra.Basis.Prod

/-! # The time-first orientation depends only on the spatial orientation -/

noncomputable section
open Manifold Module DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private def timeBasis (b : Basis (Fin 3) ℝ E3) : Basis (Fin 4) ℝ (E3 × ℝ) :=
  (((Basis.singleton (Fin 1) ℝ).prod b).reindex finSumFinEquiv).map
    (LinearEquiv.prodComm ℝ ℝ E3)

private theorem timeBasis_apply (b : Basis (Fin 3) ℝ E3) :
    ⇑(timeBasis b) = Fin.cons (α := fun _ => E3 × ℝ) (0,1) (fun i => (b i,0)) := by
  let a : Basis (Fin 1) ℝ ℝ := Basis.singleton (Fin 1) ℝ
  let c : Basis (Fin 4) ℝ (ℝ × E3) := (a.prod b).reindex finSumFinEquiv
  have hc0 : c 0 = (1,0) := by
    change ((a.prod b).reindex finSumFinEquiv) (Fin.castAdd 3 (0 : Fin 1)) = _
    rw [Basis.reindex_apply,finSumFinEquiv_symm_apply_castAdd,Basis.prod_apply]
    simp [a]
  have hcs (j : Fin 3) : c j.succ = (0,b j) := by
    rw [show j.succ = Fin.natAdd 1 j by ext; simp [Nat.add_comm]]
    change ((a.prod b).reindex finSumFinEquiv) (Fin.natAdd 1 j) = _
    rw [Basis.reindex_apply,finSumFinEquiv_symm_apply_natAdd,Basis.prod_apply]
    rfl
  funext i
  change (LinearEquiv.prodComm ℝ ℝ E3) (c i) = _
  cases i using Fin.cases with
  | zero => rw [hc0]; rfl
  | succ j => rw [hcs]; rfl

private theorem timeBasis_orientation
    {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 3) M) (o : ManifoldOrientation (𝓡 3) M 3)
    (x : M) (t : ℝ) (b : Basis (Fin 3) ℝ E3) (hb : b.orientation = o.orientation x) :
    (timeBasis b).orientation = (timeFirstOrientation g o).orientation (x,t) := by
  unfold timeFirstOrientation
  apply ((timeFirstForm (metricVolumeForm g o)).basis_orientation_eq_iff _ _ (x,t) _).mpr
  erw [timeBasis_apply,timeFirstForm_apply_time_cons,metricVolumeForm_apply]
  exact (metricVolumeFormAt_apply_basis_pos_iff g o x b).mpr hb

/-- Equal spatial orientations give equal time-first tangent orientations,
independently of the two metrics, points, manifolds and time coordinates. -/
theorem timeFirstOrientation_orientation_eq_of_eq
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
    [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 3) M) (q : SmoothRiemannianMetric (𝓡 3) N)
    (o : ManifoldOrientation (𝓡 3) M 3) (u : ManifoldOrientation (𝓡 3) N 3)
    (x : M) (y : N) (t s : ℝ) (h : o.orientation x = u.orientation y) :
    (timeFirstOrientation g o).orientation (x,t) =
      (timeFirstOrientation q u).orientation (y,s) := by
  obtain ⟨b,_,hb⟩ := exists_pos_metricOrthonormalBasis g o x (by decide)
  exact (timeBasis_orientation g o x t b hb).symm.trans
    (timeBasis_orientation q u y s b (hb.trans h))

/-- Changing the auxiliary metric leaves the canonical time-first orientation unchanged. -/
theorem timeFirstOrientation_changeMetric
    {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
    (g q : SmoothRiemannianMetric (𝓡 3) M) (o : ManifoldOrientation (𝓡 3) M 3) :
    timeFirstOrientation g o = timeFirstOrientation q o := by
  apply ManifoldOrientation.ext
  rintro ⟨x,t⟩
  exact timeFirstOrientation_orientation_eq_of_eq g q o o x x t t rfl

end IndexTheory
