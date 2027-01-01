import Continuation.SignatureSmoothContractible.StarConvex
import Continuation.SignatureDeRhamZero.Contraction
import Continuation.SignatureSmoothCupComparison.CupDescent

/-! Positive smooth singular cocycles on a contractible open set are coboundaries. -/
noncomputable section
open Manifold DifferentialGeometry Set TopologicalSpace
open scoped Manifold ContDiff
namespace IndexTheory.DeRham
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private theorem sum_neg_one_pow_fin (n : ℕ) :
    ∑ i : Fin n, (-1 : ℝ) ^ (i : ℕ) = if Even n then 0 else 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : ℝ) ^ i) n, neg_one_geom_sum]
variable {F : ℝ × M → M} {c : M}

/-- On a smoothly contractible manifold every smooth singular cocycle of positive degree is a
coboundary. -/
theorem exists_smoothCoboundary_eq_of_contraction (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F)
    (h0 : ∀ x, F (0, x) = c)
    (h1 : ∀ x, F (1, x) = x) (m : ℕ) (α : SmoothCochain I M (m + 1))
    (hα : smoothCoboundary (m + 1) α = 0) :
    ∃ γ : SmoothCochain I M m, smoothCoboundary m γ = α := by
  set a := α (SmoothSimplex.const c (m + 1)) with ha
  have hform := smoothCoboundary_prismOperator_add hF m α
  rw [hα, map_zero, add_zero, homCochainPullback_slice_of_eq_id hF h1,
    homCochainPullback_slice_of_eq_const hF h0] at hform
  have hc := congrFun hα (SmoothSimplex.const c (m + 2))
  rw [smoothCoboundary_apply, Pi.zero_apply] at hc
  simp only [SmoothSimplex.const_face] at hc
  rw [← ha, ← Finset.sum_mul, sum_neg_one_pow_fin] at hc
  have hconst : smoothCoboundary m (fun _ : SmoothSimplex I M m => a) = fun _ => a := by
    funext σ
    rw [smoothCoboundary_apply, ← Finset.sum_mul, sum_neg_one_pow_fin]
    rcases Nat.even_or_odd m with hm | hm
    · have e2 : Even (m + 2) := by
        obtain ⟨r, hr⟩ := hm
        exact ⟨r + 1, by omega⟩
      have e3 : ¬ Even (m + 1 + 2) := by
        rintro ⟨s, hs⟩
        obtain ⟨r, hr⟩ := hm
        omega
      rw [ite_eq_right e3, one_mul] at hc
      rw [ite_eq_left e2, hc, zero_mul]
    · have e2 : ¬ Even (m + 2) := by
        rintro ⟨s, hs⟩
        obtain ⟨r, hr⟩ := hm
        omega
      rw [ite_eq_right e2, one_mul]
  refine ⟨prismOperator hF m α + fun _ => a, ?_⟩
  rw [map_add, hform, hconst, sub_add_cancel]
/-- On a smoothly contractible manifold the smooth singular cohomology vanishes in positive
degrees. -/
theorem subsingleton_smoothSingularCohomology_of_contraction (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ F)
    (h0 : ∀ x, F (0, x) = c)
    (h1 : ∀ x, F (1, x) = x) (m : ℕ) :
    Subsingleton (smoothSingularCohomology I M (m + 1)) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨α, rfl⟩ := smoothCocycleClass_surjective (m + 1) x
  obtain ⟨β, rfl⟩ := smoothCocycleClass_surjective (m + 1) y
  refine (smoothCocycleClass_eq_iff m α β).2
    (exists_smoothCoboundary_eq_of_contraction hF h0 h1 m _ ?_)
  have hα : smoothCoboundary (m + 1) (α : SmoothCochain I M (m + 1)) = 0 := α.property
  have hβ : smoothCoboundary (m + 1) (β : SmoothCochain I M (m + 1)) = 0 := β.property
  rw [map_sub, hα, hβ, sub_zero]

end IndexTheory.DeRham
