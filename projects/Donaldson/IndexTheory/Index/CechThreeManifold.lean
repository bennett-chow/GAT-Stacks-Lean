import IndexTheory.Index.CechThreeCoboundary
import IndexTheory.Index.ChartConvexCover
import IndexTheory.Index.DonaldsonCohomologyVanishing
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Linter

/-!
# S00a, G4 for closed simply connected smooth 4-manifolds

* `contractibleSpace_of_convex_extChartAt`: a nonempty subset of a chart source with convex image
  in the extended chart is contractible;
* `cech_three_coboundary_of_manifold`: on a closed simply connected smooth 4-manifold, for an open
  cover whose nonempty intersections of at most three members have convex chart images, every
  integral Čech 3-cocycle is a coboundary on the nonempty quadruple intersections
  (`H³(M; ℤ) = 0` is `IndexTheory.Index.integralH3_subsingleton`);
* `cech_three_coboundary_of_chartConvex`: the same for covers with the chart-convexity property of
  `ChartConvexCover.exists_chartConvexCover` (all nonempty finite intersections);
* `exists_chartConvexCover_cech_three_coboundary`: every open cover of such a manifold has a finite
  open refinement on which every integral Čech 3-cocycle is a coboundary.
-/

noncomputable section

open Set DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff

namespace IndexTheory.Index.CechSingular

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A subset of the source of an extended chart is homeomorphic to its image. -/
def extChartAtHomeomorph {a : M} {S : Set M} (hS : S ⊆ (extChartAt I a).source) :
    S ≃ₜ (extChartAt I a '' S) where
  toFun x := ⟨extChartAt I a x, mem_image_of_mem _ x.2⟩
  invFun y := ⟨(extChartAt I a).symm y, by
    obtain ⟨_, ⟨x, hx, rfl⟩⟩ := y
    rw [(extChartAt I a).left_inv (hS hx)]
    exact hx⟩
  left_inv x := Subtype.ext ((extChartAt I a).left_inv (hS x.2))
  right_inv := by
    rintro ⟨_, x, hx, rfl⟩
    exact Subtype.ext (by simp only [(extChartAt I a).left_inv (hS hx)])
  continuous_toFun := ((continuousOn_extChartAt a).mono hS).domRestrict.subtype_mk _
  continuous_invFun := by
    refine (((continuousOn_extChartAt_symm a).mono ?_).domRestrict).subtype_mk _
    rintro _ ⟨x, hx, rfl⟩
    exact (extChartAt I a).map_source (hS hx)

/-- A nonempty subset of a chart source with convex image in the extended chart is
contractible. -/
theorem contractibleSpace_of_convex_extChartAt {a : M} {S : Set M}
    (hS : S ⊆ (extChartAt I a).source) (hconv : Convex ℝ (extChartAt I a '' S))
    (hne : S.Nonempty) : ContractibleSpace S := by
  have := hconv.contractibleSpace (hne.image _)
  exact (extChartAtHomeomorph hS).contractibleSpace

end Chart

/-- **G4 on a closed simply connected smooth 4-manifold.** For an open cover whose nonempty
intersections of at most three members lie in a chart source with convex chart image, every
integral Čech 3-cocycle is a coboundary on the nonempty quadruple intersections. -/
theorem cech_three_coboundary_of_manifold {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace Model4 M] [IsManifold 𝓘(ℝ, Model4) ∞ M]
    [SimplyConnectedSpace M] {ι : Type*} (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i)
    (hconv : ∀ p (σ : Fin (p + 1) → ι), p ≤ 2 → (cov U σ).Nonempty →
      ∃ a : M, cov U σ ⊆ (chartAt Model4 a).source ∧
        Convex ℝ (extChartAt 𝓘(ℝ, Model4) a '' cov U σ))
    (n : (Fin 4 → ι) → ℤ)
    (hn : ∀ τ : Fin 5 → ι, (cov U τ).Nonempty →
      ∑ j : Fin 5, (-1 : ℤ) ^ (j : ℕ) * n (τ ∘ j.succAbove) = 0) :
    ∃ m : (Fin 3 → ι) → ℤ, ∀ σ : Fin 4 → ι, (cov U σ).Nonempty →
      n σ = ∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) * m (σ ∘ j.succAbove) := by
  refine cech_three_coboundary U hU hcover integralH3_subsingleton (fun p σ hp hne => ?_) n hn
  obtain ⟨a, hsub, hc⟩ := hconv p σ hp hne
  rw [← extChartAt_source 𝓘(ℝ, Model4)] at hsub
  exact contractibleSpace_of_convex_extChartAt hsub hc hne

/-- The intersection indexed by a tuple is the intersection over its finite set of values. -/
theorem cov_eq_biInter {X : Type*} {ι : Type*} [DecidableEq ι] (U : ι → Set X) {n : ℕ}
    (σ : Fin n → ι) : cov U σ = ⋂ i ∈ Finset.univ.image σ, U i := by
  ext x
  simp only [cov, mem_ofPred_eq, mem_iInter, Finset.mem_image, Finset.mem_univ, true_and,
    forall_exists_index, forall_apply_eq_imp_iff]

/-- **G4 for chart-convex covers** (the property produced by
`ChartConvexCover.exists_chartConvexCover`). -/
theorem cech_three_coboundary_of_chartConvex {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace Model4 M] [IsManifold 𝓘(ℝ, Model4) ∞ M]
    [SimplyConnectedSpace M] {ι : Type*} (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i)
    (hconv : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
      ∃ a : M, (⋂ i ∈ s, U i) ⊆ (chartAt Model4 a).source ∧
        Convex ℝ (extChartAt 𝓘(ℝ, Model4) a '' ⋂ i ∈ s, U i))
    (n : (Fin 4 → ι) → ℤ)
    (hn : ∀ τ : Fin 5 → ι, (cov U τ).Nonempty →
      ∑ j : Fin 5, (-1 : ℤ) ^ (j : ℕ) * n (τ ∘ j.succAbove) = 0) :
    ∃ m : (Fin 3 → ι) → ℤ, ∀ σ : Fin 4 → ι, (cov U σ).Nonempty →
      n σ = ∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) * m (σ ∘ j.succAbove) := by
  classical
  refine cech_three_coboundary_of_manifold U hU hcover (fun p σ _ hne => ?_) n hn
  rw [cov_eq_biInter] at hne ⊢
  exact hconv _ ⟨σ 0, Finset.mem_image_of_mem σ (Finset.mem_univ 0)⟩ hne

/-- **G4, packaged.** Every open cover of a closed simply connected smooth 4-manifold has a finite
open refinement on which every integral Čech 3-cocycle is a coboundary on the nonempty quadruple
intersections. -/
theorem exists_chartConvexCover_cech_three_coboundary {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace Model4 M] [IsManifold 𝓘(ℝ, Model4) ∞ M]
    [SimplyConnectedSpace M] {κ : Type*} (W : κ → Set M) (hWo : ∀ k, IsOpen (W k))
    (hW : ⋃ k, W k = univ) :
    ∃ (ι : Type) (_ : Fintype ι) (U : ι → Set M),
      (∀ i, IsOpen (U i)) ∧ (⋃ i, U i = univ) ∧ (∀ i, ∃ k, U i ⊆ W k) ∧
      ∀ n : (Fin 4 → ι) → ℤ, (∀ τ : Fin 5 → ι, (cov U τ).Nonempty →
          ∑ j : Fin 5, (-1 : ℤ) ^ (j : ℕ) * n (τ ∘ j.succAbove) = 0) →
        ∃ m : (Fin 3 → ι) → ℤ, ∀ σ : Fin 4 → ι, (cov U σ).Nonempty →
          n σ = ∑ j : Fin 4, (-1 : ℤ) ^ (j : ℕ) * m (σ ∘ j.succAbove) := by
  have : IsManifold 𝓘(ℝ, Model4) 2 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨ι, hι, U, hUo, hUc, hUW, hconv⟩ :=
    ChartConvexCover.exists_chartConvexCover (I := 𝓘(ℝ, Model4)) W hWo hW
  refine ⟨ι, hι, U, hUo, hUc, hUW, fun n hn => ?_⟩
  have hcover : ∀ x, ∃ i, x ∈ U i := fun x => mem_iUnion.1 (hUc ▸ mem_univ x)
  exact cech_three_coboundary_of_chartConvex U hUo hcover hconv n hn

end IndexTheory.Index.CechSingular

#lint- only unusedArguments simpNF checkType synTaut
