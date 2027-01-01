/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Inputs
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.RicciLimit.Geodesic

/-! Properness and minimizing geodesics of the concrete CJN limit presentation. -/

noncomputable section
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff
universe u

namespace CheegerJiangNaber

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2
  PointedRiemannianManifold.t2TangentBundle

variable {n : ℕ} {v : ℝ} {X : Type u} [MetricSpace X] [CompleteSpace X] {p : X}

/-- Properness is derived from the smooth presentation and completeness of the
target; it is not an additional geometric conclusion assumed in the input. -/
theorem IsNoncollapsedRicciLimit.properSpace (h : IsNoncollapsedRicciLimit n v p)
    (hn : 0 < n) : ProperSpace X := by
  obtain ⟨P⟩ := h
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by simpa using hn.ne'⟩
  let : ∀ i, ConnectedSpace (P.manifolds i).M := fun i => (P.normalized i).1
  exact properSpace_of_complete_riemannian_pointed_limit
    (fun i => (P.manifolds i).M) (fun i => (P.manifolds i).metric)
    (fun i => (P.normalized i).2.1) (fun i => (P.manifolds i).basepoint) p P.convergence

/-- Constant-speed minimizing segments exist between all points of the limit.
The imported theorem uses completeness, not a two-sided Ricci bound. -/
theorem IsNoncollapsedRicciLimit.exists_geodesic (h : IsNoncollapsedRicciLimit n v p)
    (hn : 0 < n) (a b : X) :
    ∃ γ : Path a b, ∀ s t, dist (γ s) (γ t) = dist s t * dist a b := by
  obtain ⟨P⟩ := h
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by simpa using hn.ne'⟩
  let : ∀ i, ConnectedSpace (P.manifolds i).M := fun i => (P.normalized i).1
  exact exists_geodesic_of_complete_riemannian_pointed_limit
    (fun i => (P.manifolds i).M) (fun i => (P.manifolds i).metric)
    (fun i => (P.normalized i).2.1) (fun i => (P.manifolds i).basepoint) p P.convergence a b

end CheegerJiangNaber
