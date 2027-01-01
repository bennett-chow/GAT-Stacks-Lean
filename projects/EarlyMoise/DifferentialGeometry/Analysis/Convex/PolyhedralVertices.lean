import DifferentialGeometry.Analysis.Convex.Polyhedral
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Set.Finite.Powerset

open Set Filter Topology

namespace DifferentialGeometry.IsConvexPolyhedron

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

private theorem eq_of_active_constraints {A : Set (E →ᴬ[ℝ] ℝ)} (hA : A.Finite) {x y : E}
    (hx : x ∈ ({z | ∀ a ∈ A, a z ≤ 0} : Set E).extremePoints ℝ)
    (hy : ∀ a ∈ A, a y ≤ 0) (hactive : ∀ a ∈ A, a x = 0 → a y = 0) : y = x := by
  have hevent : ∀ᶠ t : ℝ in 𝓝 1, ∀ a ∈ A, a (AffineMap.lineMap y x t) ≤ 0 := by
    apply hA.eventually_all.mpr
    intro a ha
    have happ (t : ℝ) : a (AffineMap.lineMap y x t) = AffineMap.lineMap (a y) (a x) t :=
      a.toAffineMap.apply_lineMap y x t
    by_cases hax : a x = 0
    · exact Eventually.of_forall fun t => by
        rw [happ, hax, hactive a ha hax]
        simp only [AffineMap.lineMap_same_apply, le_refl]
    · have haxlt : a x < 0 := (hx.1 a ha).lt_of_ne hax
      have hc : ContinuousAt (AffineMap.lineMap (a y) (a x) : ℝ → ℝ) 1 :=
        AffineMap.lineMap_continuous.continuousAt
      have hlt : ∀ᶠ t : ℝ in 𝓝 1, AffineMap.lineMap (a y) (a x) t < 0 :=
        hc.eventually (Iio_mem_nhds (by simpa only [AffineMap.lineMap_apply_one] using haxlt))
      exact hlt.mono fun t ht => by
        rw [happ]
        exact ht.le
  have hwithin : ∀ᶠ t : ℝ in 𝓝[>] 1, ∀ a ∈ A, a (AffineMap.lineMap y x t) ≤ 0 :=
    hevent.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, ht1⟩ := (hwithin.and self_mem_nhdsWithin).exists
  have ht0 : 0 < t := lt_trans zero_lt_one ht1
  have hseg : x ∈ openSegment ℝ y (AffineMap.lineMap y x t) := by
    simpa only [AffineMap.lineMap_lineMap_right, inv_mul_cancel₀ ht0.ne',
      AffineMap.lineMap_apply_one] using
      lineMap_mem_openSegment ℝ y (AffineMap.lineMap y x t)
        ⟨inv_pos.mpr ht0, inv_lt_one_of_one_lt₀ ht1⟩
  exact hx.2 hy ht hseg

theorem finite_extremePoints {s : Set E} (hs : IsConvexPolyhedron s) :
    (s.extremePoints ℝ).Finite := by
  obtain ⟨A, hA, rfl⟩ := hs
  apply Set.Finite.of_injOn
    (f := fun x : E => {a ∈ A | a x = 0}) (t := 𝒫 A) ?_ ?_ hA.powerset
  · intro x _
    exact sep_subset _ _
  · intro x hx y hy hxy
    change {a ∈ A | a x = 0} = {a ∈ A | a y = 0} at hxy
    apply (eq_of_active_constraints hA hx hy.1 ?_).symm
    intro a ha hax
    have hmem : a ∈ {a ∈ A | a x = 0} := ⟨ha, hax⟩
    rw [hxy] at hmem
    exact hmem.2

theorem convexHull_extremePoints [T2Space E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] {s : Set E} (hs : IsConvexPolyhedron s) (hc : IsCompact s) :
    convexHull ℝ (s.extremePoints ℝ) = s := by
  have h := closure_convexHull_extremePoints hc hs.convex
  rwa [(hs.finite_extremePoints.isClosed_convexHull ℝ).closure_eq] at h

end DifferentialGeometry.IsConvexPolyhedron

namespace DifferentialGeometry.IsConvexPolyhedron

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem convexHull_extremePoints_of_isBounded {s : Set E} (hs : IsConvexPolyhedron s)
    (hb : Bornology.IsBounded s) : convexHull ℝ (s.extremePoints ℝ) = s :=
  hs.convexHull_extremePoints (Metric.isCompact_of_isClosed_isBounded hs.isClosed hb)

end DifferentialGeometry.IsConvexPolyhedron
