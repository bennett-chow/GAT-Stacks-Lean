/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.EuclideanCone.Equator
import RicciFlow.Geometry.Metric.EuclideanCone.Product
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Qualitative cone splitting for a second cone tip outside the Euclidean axis.
The line, remaining link, metric isometry and original vertex are explicit. -/

noncomputable section

open WithLp

namespace Metric.ConeDilations

variable {A Y : Type*} [MetricSpace A] [MetricSpace Y]

private theorem dist_sq_coords (u : WithLp 2 (A × Y)) (a : A) (y : Y) :
    dist u (toLp 2 (a, y)) ^ 2 = dist u.fst a ^ 2 + dist u.snd y ^ 2 :=
  prod_dist_sq_eq_of_L2 _ _

/-- A dilation about a point in an L²-product preserves the slice through that point
with first coordinate fixed. This follows from the squared-distance law tested at
two points with the same second coordinate. -/
theorem dilate_slice_fst {a : A} {q : Y} (Q : ConeDilations (toLp 2 (a, q)))
    {c : ℝ} (hc : 0 < c) (x : Y) : (Q.dilate c hc (toLp 2 (a, x))).fst = a := by
  let u := Q.dilate c hc (toLp 2 (a, x))
  have h₀ := Q.dist_sq c hc (toLp 2 (a, x)) (toLp 2 (a, q))
  have h₁ := Q.dist_sq c hc (toLp 2 (a, x)) (toLp 2 (u.fst, q))
  rw [← (show u = Q.dilate c hc (toLp 2 (a, x)) from rfl)] at h₀ h₁
  simp only [dist_sq_coords, toLp_fst, toLp_snd, dist_self, zero_pow (by decide : 2 ≠ 0),
    zero_add, add_zero] at h₀ h₁
  rw [dist_comm a u.fst] at h₁
  exact dist_eq_zero.mp (by nlinarith [sq_nonneg (dist u.fst a)] : dist u.fst a = 0)

/-- The induced radial family on the transverse factor of the product. -/
def restrictSnd {a : A} {q : Y} (Q : ConeDilations (toLp 2 (a, q))) : ConeDilations q where
  dilate c hc x := (Q.dilate c hc (toLp 2 (a, x))).snd
  dist_sq c hc x y := by
    have h := Q.dist_sq c hc (toLp 2 (a, x)) (toLp 2 (a, y))
    simpa only [dist_sq_coords, dilate_slice_fst Q hc, toLp_fst, toLp_snd, dist_self,
      zero_pow (by decide : 2 ≠ 0), zero_add] using h

end Metric.ConeDilations

namespace Metric.SplitCone

variable {k : ℕ} {Z W : Type*} [MetricSpace Z] [MetricSpace W]

local notation "Axes" n => EuclideanSpace ℝ (Fin n)

private def appendLine (k : ℕ) : WithLp 2 ((Axes k) × ℝ) ≃ₗᵢ[ℝ] Axes (k + 1) :=
  (((EuclideanSpace.basisFun (Fin k) ℝ).prod
    (OrthonormalBasis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv).repr

/-- The radial distance law at an off-axis point splits an extra Euclidean factor. -/
def splitOfDilations (x : SplitCone k Z) (hx : EuclideanCone.vertex ≠ x.snd)
    (P : ConeDilations x) : SplitCone (k + 1) (EuclideanCone.equator x.snd) ≃ᵢ SplitCone k Z := by
  let L := EuclideanCone.lineConeIsometry P.restrictSnd hx
  exact ((IsometryEquiv.withLpProdCongr 2 (appendLine k).symm.toIsometryEquiv
    (IsometryEquiv.refl _)).trans (IsometryEquiv.withLpProdAssoc 2 _ _ _)).trans
      (IsometryEquiv.withLpProdCongr 2 (IsometryEquiv.refl _) L)

theorem splitOfDilations_vertex (x : SplitCone k Z) (hx : EuclideanCone.vertex ≠ x.snd)
    (P : ConeDilations x) : splitOfDilations x hx P vertex = vertex := by
  change toLp 2 (((appendLine k).symm 0).fst, EuclideanCone.lineConeIsometry P.restrictSnd hx
    (toLp 2 (((appendLine k).symm 0).snd, EuclideanCone.vertex))) = _
  rw [map_zero]
  exact congrArg (fun y => toLp 2 ((0 : Axes k), y))
    (EuclideanCone.lineConeIsometry_origin P.restrictSnd hx)

/-- A second global cone description based off the distinguished k-axis forces one
more Euclidean factor. The remaining factor is the cone on the metric equator of the
original link, with its subspace metric. -/
def splitAtSecondTip (x : SplitCone k Z) (hx : EuclideanCone.vertex ≠ x.snd)
    (e : SplitCone k Z ≃ᵢ EuclideanCone W) (he : e x = EuclideanCone.vertex) :
    SplitCone (k + 1) (EuclideanCone.equator x.snd) ≃ᵢ SplitCone k Z :=
  splitOfDilations x hx (EuclideanCone.coneDilations.pullback e x he)

theorem splitAtSecondTip_vertex (x : SplitCone k Z) (hx : EuclideanCone.vertex ≠ x.snd)
    (e : SplitCone k Z ≃ᵢ EuclideanCone W) (he : e x = EuclideanCone.vertex) :
    splitAtSecondTip x hx e he vertex = vertex :=
  splitOfDilations_vertex x hx _


end Metric.SplitCone
