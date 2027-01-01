/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.Symmetry
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Topology.MetricSpace.RadialGeodesic

/-! Closedness in Definition 7.2 on proper spaces with minimizing metric segments. -/

noncomputable section

open Set GromovHausdorff
open scoped NNReal

namespace Metric

variable {X Y : Type*} [MetricSpace X] [ProperSpace X] [MetricSpace Y] [ProperSpace Y]

private def compactBall (x : X) (r : ℝ≥0) : TopologicalSpace.NonemptyCompacts X :=
  ⟨⟨closedBall x r, isCompact_closedBall x r⟩, ⟨x, mem_closedBall_self r.property⟩⟩

omit [ProperSpace X] in
/-- Moving the center of a fixed-radius closed ball by d changes its ambient Hausdorff
distance by at most d. Metric segments allow points on the outer boundary to be trimmed. -/
theorem hausdorffDist_closedBall_le_dist
    (hseg : ∀ a b : X, ∃ γ : Path a b, ∀ s t, dist (γ s) (γ t) = dist s t * dist a b)
    (p q : X) (r : ℝ≥0) :
    hausdorffDist (closedBall p r) (closedBall q r) ≤ dist p q := by
  have transfer (a b x : X) (hx : x ∈ closedBall a r) :
      ∃ z ∈ closedBall b r, dist x z ≤ dist a b := by
    obtain ⟨γ, hγ⟩ := hseg b x
    obtain ⟨z, hz, hzx⟩ := exists_radial_point_of_geodesic b x γ hγ r r.property
    refine ⟨z, hz.le.trans (min_le_left _ _), ?_⟩
    rw [dist_comm, hzx]
    exact max_le (by linarith [dist_triangle x a b, mem_closedBall.mp hx]) dist_nonneg
  apply hausdorffDist_le_of_mem_dist dist_nonneg (transfer p q)
  intro x hx
  simpa only [dist_comm q p, dist_comm x] using transfer q p x hx

/-- The unpointed GH distance from a fixed compact model ball is one-Lipschitz in the
source center. -/
theorem lipschitzWith_ghDistClosedBalls_center
    (hseg : ∀ a b : X, ∃ γ : Path a b, ∀ s t, dist (γ s) (γ t) = dist s t * dist a b)
    (y : Y) (r : ℝ≥0) : LipschitzWith 1 (fun x : X => ghDistClosedBalls x y r) := by
  apply LipschitzWith.mk_one
  intro a b
  change dist (dist (compactBall a r).toGHSpace (compactBall y r).toGHSpace)
    (dist (compactBall b r).toGHSpace (compactBall y r).toGHSpace) ≤ dist a b
  calc
    _ ≤ dist (compactBall a r).toGHSpace (compactBall b r).toGHSpace :=
      dist_dist_dist_le_left _ _ _
    _ ≤ dist (compactBall a r) (compactBall b r) := ghDist_le_nonemptyCompacts_dist _ _
    _ ≤ dist a b := hausdorffDist_closedBall_le_dist hseg a b r

theorem isOpen_setOf_isQuantitativelySymmetric
    (hseg : ∀ a b : X, ∃ γ : Path a b, ∀ s t, dist (γ s) (γ t) = dist s t * dist a b)
    (k : ℕ) (ε : ℝ) (r : ℝ≥0) : IsOpen {x : X | IsQuantitativelySymmetric k ε r x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨Z, mZ, cZ, hz⟩ := hx
  have ho := isOpen_lt (lipschitzWith_ghDistClosedBalls_center hseg
    (SplitCone.vertex : SplitCone k Z) r).continuous (continuous_const (y := ε * (r : ℝ)))
  exact Filter.mem_of_superset (ho.mem_nhds hz) (fun z h => ⟨Z, mZ, cZ, h⟩)

/-- The quantitative stratum is closed. In particular this applies to intrinsic distances
of complete connected Riemannian manifolds by Hopf–Rinow. -/
theorem isClosed_quantitativeStratum
    (hseg : ∀ a b : X, ∃ γ : Path a b, ∀ s t, dist (γ s) (γ t) = dist s t * dist a b)
    (k : ℕ) (ε : ℝ) (r : ℝ≥0) : IsClosed (quantitativeStratum k ε r X) := by
  have he : quantitativeStratum k ε r X =
      ⋂ s ∈ Icc r 1, {x : X | IsQuantitativelySymmetric (k + 1) ε s x}ᶜ := by
    ext x
    simp [quantitativeStratum]
  rw [he]
  apply isClosed_biInter
  exact fun s _ => (isOpen_setOf_isQuantitativelySymmetric hseg _ ε s).isClosed_compl

end Metric
