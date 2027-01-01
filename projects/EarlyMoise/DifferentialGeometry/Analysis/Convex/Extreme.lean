import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Set.Finite.Powerset

open Set

variable {R E : Type*} [Semiring R] [LinearOrder R] [AddCommMonoid E] [Module R E]
  {s t : Set E}

theorem IsExtreme.convexHull_inter (h : IsExtreme R (convexHull R s) t)
    (ht : Convex R t) : convexHull R (s ∩ t) = t := by
  apply Subset.antisymm (convexHull_min inter_subset_right ht)
  have haux : convexHull R s ⊆
      {x | x ∈ convexHull R s ∧ (x ∈ t → x ∈ convexHull R (s ∩ t))} := by
    apply convexHull_min
    · intro x hx
      exact ⟨subset_convexHull R s hx, fun hxt => subset_convexHull R (s ∩ t) ⟨hx, hxt⟩⟩
    · intro x hx y hy a b ha hb hab
      refine ⟨convex_convexHull R s hx.1 hy.1 ha hb hab, ?_⟩
      intro hz
      by_cases ha0 : a = 0
      · have hb1 : b = 1 := by simpa [ha0] using hab
        simpa [ha0, hb1] using hy.2 (by simpa [ha0, hb1] using hz)
      by_cases hb0 : b = 0
      · have ha1 : a = 1 := by simpa [hb0] using hab
        simpa [hb0, ha1] using hx.2 (by simpa [hb0, ha1] using hz)
      have hseg : a • x + b • y ∈ openSegment R x y :=
        ⟨a, b, lt_of_le_of_ne ha (Ne.symm ha0), lt_of_le_of_ne hb (Ne.symm hb0), hab, rfl⟩
      exact convex_convexHull R (s ∩ t)
        (hx.2 (h.left_mem_of_mem_openSegment hx.1 hy.1 hz hseg))
        (hy.2 (h.right_mem_of_mem_openSegment hx.1 hy.1 hz hseg)) ha hb hab
  intro x hx
  exact (haux (h.subset hx)).2 hx

theorem Set.Finite.finite_convex_isExtreme (hs : s.Finite) :
    {t : Set E | Convex R t ∧ IsExtreme R (convexHull R s) t}.Finite := by
  apply Set.Finite.of_injOn (f := fun t : Set E => s ∩ t) (t := 𝒫 s)
  · intro t ht
    exact inter_subset_left
  · intro t ht u hu heq
    rw [← ht.2.convexHull_inter ht.1, ← hu.2.convexHull_inter hu.1]
    exact congrArg (convexHull R) heq
  · exact hs.powerset
