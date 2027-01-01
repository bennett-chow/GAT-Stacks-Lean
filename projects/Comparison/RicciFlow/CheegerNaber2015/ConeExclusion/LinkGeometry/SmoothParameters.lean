/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.VertexPotentials
import RicciFlow.CheegerNaber2015.ConeExclusion.ModelAnnulus

/-! The joint slice parameters in (5.14) are smooth on the regular metric cone. -/
noncomputable section
open Metric Manifold Set Filter WithLp
open scoped ContDiff Manifold Topology
namespace Metric.SplitCone
open DifferentialGeometry
variable {k n : ℕ} {Z : Type*} [MetricSpace Z]
local notation "Axes" => EuclideanSpace ℝ (Fin k)

/-- Every point of the horizontal axis serves as a vertex for the exact quadratic cone law. -/
def coneDilationsAtAxis (v : Axes) : ConeDilations (toLp 2 (v, EuclideanCone.vertex (Y := Z))) :=
  let e := IsometryEquiv.withLpProdCongr 2 (IsometryEquiv.addRight (-v))
    (IsometryEquiv.refl (EuclideanCone Z))
  coneDilations.pullback e _ (by
    apply WithLp.ofLp_injective
    exact Prod.ext (add_neg_cancel v) rfl)

/-- The squared distance to an axial basis point recovers the corresponding horizontal
coordinate by polarization. -/
theorem axialCoordinate_eq_dist_difference (x : SplitCone k Z) (i : Fin k) :
    x.fst i = (dist x vertex ^ 2 + 1 -
      dist x (toLp 2 (EuclideanSpace.basisFun (Fin k) ℝ i, EuclideanCone.vertex)) ^ 2) / 2 := by
  rw [dist_vertex_sq, prod_dist_sq_eq_of_L2]
  simp only [toLp_fst, toLp_snd, EuclideanCone.dist_vertex_right, dist_eq_norm,
    norm_sub_sq_real, EuclideanSpace.inner_basisFun_real,
    (EuclideanSpace.basisFun (Fin k) ℝ).norm_eq_one i]
  ring

/-- In every smooth distance chart the actual map to horizontal coordinates and total
squared vertex distance is smooth, including when the origin is far outside the chart. -/
theorem contDiffAt_levelParameters {p : SplitCone k Z} (C : RiemannianModelChart n p) :
    ContDiffAt ℝ ∞ (levelParameters ∘ C.chart.symm) (C.chart p) := by
  have h₀ := C.contDiffAt_sq_dist_coneVertex (coneDilations (k := k) (Z := Z))
  apply ContDiffAt.prodMk _ h₀
  apply (contDiffAt_piLp 2).2
  intro i
  let v := EuclideanSpace.basisFun (Fin k) ℝ i
  have hv := C.contDiffAt_sq_dist_coneVertex (coneDilationsAtAxis (Z := Z) v)
  apply (((h₀.add (contDiffAt_const (c := (1 : ℝ)))).sub hv).div_const 2).congr_of_eventuallyEq
  filter_upwards with y using axialCoordinate_eq_dist_difference (C.chart.symm y) i

end Metric.SplitCone
