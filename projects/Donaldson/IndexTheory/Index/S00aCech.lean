import IndexTheory.Index.CechSingularDouble
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Tactic.Linter

/-!
# S00a, Čech side: tuple intersections and integral `H³` vanishing

* `cov U σ` (G4's `CechSingular.cov`) is the intersection of the members `U (σ k)` of a family
  indexed by a tuple `σ`.
* `CechH3Vanishing M`: on every open cover of `M` whose nonempty intersections of at most three
  members are contractible, every integral ordered Čech 3-cocycle is a coboundary, on the
  nonempty intersections. This is the hypothesis of the S00a reduction; it is discharged from
  singular `H³(M; ℤ) = 0` by the Čech–singular comparison G4
  (`S00aFromCech.cechH3Vanishing_of_simplyConnected`).
* `contractibleSpace_of_convex_chart`: a nonempty set lying in one chart source with convex chart
  image is contractible.
* `exists_two_mul_coboundary`: the integral step of S00a. If an integral ordered Čech 2-cochain
  `E` has even coboundary on the nonempty quadruple intersections, then `δE = 2 δm` there for an
  integral 2-cochain `m`. (`δE / 2` is an integral 3-cocycle; `CechH3Vanishing` makes it `δm`.)

Sign convention (as in `CechSmoothCoboundary`): `(δE) i j k l = E j k l - E i k l + E i j l - E i j k`.
-/

noncomputable section

namespace IndexTheory.Index.S00aCech

open Set
open IndexTheory.Index.CechSingular (cov)

/-- **Integral Čech `H³` vanishing.** On every open cover whose nonempty intersections of at most
three members are contractible, every integral ordered Čech 3-cocycle (on nonempty quintuple
intersections) is a coboundary on the nonempty quadruple intersections. -/
def CechH3Vanishing (M : Type*) [TopologicalSpace M] : Prop :=
  ∀ {ι : Type} (U : ι → Set M), (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
    (∀ p (σ : Fin (p+1) → ι), p ≤ 2 → (cov U σ).Nonempty → ContractibleSpace ↥(cov U σ)) →
    ∀ n : (Fin 4 → ι) → ℤ,
      (∀ τ : Fin 5 → ι, (cov U τ).Nonempty →
        ∑ j : Fin 5, (-1:ℤ)^(j:ℕ) * n (τ ∘ j.succAbove) = 0) →
      ∃ m : (Fin 3 → ι) → ℤ, ∀ σ : Fin 4 → ι, (cov U σ).Nonempty →
        n σ = ∑ j : Fin 4, (-1:ℤ)^(j:ℕ) * m (σ ∘ j.succAbove)

section Cov

variable {M ι : Type*} (U : ι → Set M)

theorem mem_cov {n : ℕ} (σ : Fin n → ι) (x : M) : x ∈ cov U σ ↔ ∀ k, x ∈ U (σ k) :=
  Iff.rfl

/-- Faces of a tuple have larger intersections. -/
theorem cov_subset_comp {n k : ℕ} (σ : Fin n → ι) (f : Fin k → Fin n) :
    cov U σ ⊆ cov U (σ ∘ f) :=
  fun _ hx a => hx (f a)

/-- The tuple intersection as a finite intersection over the image of the tuple. -/
theorem cov_eq_biInter [DecidableEq ι] {n : ℕ} (σ : Fin n → ι) :
    cov U σ = ⋂ i ∈ Finset.univ.image σ, U i := by
  ext x
  simp only [mem_cov, mem_iInter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro h i ⟨k, rfl⟩
    exact h k
  · intro h k
    exact h (σ k) ⟨k, rfl⟩

theorem mem_cov_three {i j k : ι} {x : M} :
    x ∈ cov U ![i, j, k] ↔ x ∈ U i ∩ U j ∩ U k := by
  simp only [mem_cov, Fin.forall_fin_succ, mem_inter_iff]
  simp [and_assoc]

theorem mem_cov_four {i j k l : ι} {x : M} :
    x ∈ cov U ![i, j, k, l] ↔ x ∈ U i ∩ U j ∩ U k ∩ U l := by
  simp only [mem_cov, Fin.forall_fin_succ, mem_inter_iff]
  simp [and_assoc]

end Cov

section Contractible

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- A nonempty set in one chart source whose chart image is convex is contractible. -/
theorem contractibleSpace_of_convex_chart (a : M) {S : Set M}
    (hS : S ⊆ (chartAt E a).source)
    (hconv : Convex ℝ (extChartAt (modelWithCornersSelf ℝ E) a '' S)) (hne : S.Nonempty) :
    ContractibleSpace S := by
  have himg : extChartAt (modelWithCornersSelf ℝ E) a '' S = chartAt E a '' S := by
    rw [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp]
  rw [himg] at hconv
  have : ContractibleSpace (chartAt E a '' S) := hconv.contractibleSpace (hne.image _)
  exact ((chartAt E a).homeomorphOfImageSubsetSource hS rfl).contractibleSpace

end Contractible

section Integral

variable {ι : Type}

/-- The faces of a quadruple, in the Čech sign convention. -/
theorem sum_faces_four (m : (Fin 3 → ι) → ℤ) (i j k l : ι) :
    ∑ a : Fin 4, (-1:ℤ)^(a:ℕ) * m (![i, j, k, l] ∘ a.succAbove) =
      m ![j, k, l] - m ![i, k, l] + m ![i, j, l] - m ![i, j, k] := by
  simp only [Fin.sum_univ_four]
  have h0 : (![i, j, k, l] ∘ Fin.succAbove 0 : Fin 3 → ι) = ![j, k, l] := by
    funext x; fin_cases x <;> rfl
  have h1 : (![i, j, k, l] ∘ Fin.succAbove 1 : Fin 3 → ι) = ![i, k, l] := by
    funext x; fin_cases x <;> rfl
  have h2 : (![i, j, k, l] ∘ Fin.succAbove 2 : Fin 3 → ι) = ![i, j, l] := by
    funext x; fin_cases x <;> rfl
  have h3 : (![i, j, k, l] ∘ Fin.succAbove 3 : Fin 3 → ι) = ![i, j, k] := by
    funext x; fin_cases x <;> rfl
  rw [h0, h1, h2, h3]
  norm_num
  ring

/-- The Čech coboundary of a triple-indexed cochain, evaluated on a quadruple tuple. -/
def coboundaryTwo (E : ι → ι → ι → ℤ) (σ : Fin 4 → ι) : ℤ :=
  E (σ 1) (σ 2) (σ 3) - E (σ 0) (σ 2) (σ 3) + E (σ 0) (σ 1) (σ 3) - E (σ 0) (σ 1) (σ 2)

/-- `δ ∘ δ = 0` from degree two to degree four. -/
theorem sum_faces_coboundaryTwo (E : ι → ι → ι → ℤ) (τ : Fin 5 → ι) :
    ∑ a : Fin 5, (-1:ℤ)^(a:ℕ) * coboundaryTwo E (τ ∘ a.succAbove) = 0 := by
  simp only [coboundaryTwo, Fin.sum_univ_five, Function.comp_apply]
  simp (config := {decide := true}) only [Fin.succAbove]
  norm_num
  ring

/-- **The integral step of S00a.** If `δE` is even on the nonempty quadruple intersections, then
`δE = 2 δm` there for an integral cochain `m`, given integral Čech `H³` vanishing for the cover. -/
theorem exists_two_mul_coboundary {M : Type*} [TopologicalSpace M] (hcech : CechH3Vanishing M)
    (U : ι → Set M) (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (hcontr : ∀ p (σ : Fin (p+1) → ι), p ≤ 2 → (cov U σ).Nonempty →
      ContractibleSpace ↥(cov U σ))
    (E : ι → ι → ι → ℤ)
    (heven : ∀ i j k l, (U i ∩ U j ∩ U k ∩ U l).Nonempty →
      2 ∣ E j k l - E i k l + E i j l - E i j k) :
    ∃ m : ι → ι → ι → ℤ, ∀ i j k l, (U i ∩ U j ∩ U k ∩ U l).Nonempty →
      E j k l - E i k l + E i j l - E i j k =
        2 * (m j k l - m i k l + m i j l - m i j k) := by
  have heven' : ∀ σ : Fin 4 → ι, (cov U σ).Nonempty → 2 ∣ coboundaryTwo E σ := by
    rintro σ ⟨x, hx⟩
    exact heven _ _ _ _ ⟨x, ⟨⟨⟨hx 0, hx 1⟩, hx 2⟩, hx 3⟩⟩
  let n : (Fin 4 → ι) → ℤ := fun σ => coboundaryTwo E σ / 2
  have hn : ∀ σ : Fin 4 → ι, (cov U σ).Nonempty → 2 * n σ = coboundaryTwo E σ :=
    fun σ hσ => Int.mul_ediv_cancel' (heven' σ hσ)
  have hcoc : ∀ τ : Fin 5 → ι, (cov U τ).Nonempty →
      ∑ j : Fin 5, (-1:ℤ)^(j:ℕ) * n (τ ∘ j.succAbove) = 0 := by
    intro τ hτ
    have h2 : 2 * ∑ j : Fin 5, (-1:ℤ)^(j:ℕ) * n (τ ∘ j.succAbove) = 0 := by
      rw [Finset.mul_sum]
      have hterm : ∀ j : Fin 5, 2 * ((-1:ℤ)^(j:ℕ) * n (τ ∘ j.succAbove)) =
          (-1:ℤ)^(j:ℕ) * coboundaryTwo E (τ ∘ j.succAbove) := by
        intro j
        rw [← hn _ (hτ.mono (cov_subset_comp U τ _))]
        ring
      rw [Finset.sum_congr rfl (fun j _ => hterm j)]
      exact sum_faces_coboundaryTwo E τ
    omega
  obtain ⟨m, hm⟩ := hcech U hU hcover hcontr n hcoc
  refine ⟨fun i j k => m ![i, j, k], fun i j k l hne => ?_⟩
  obtain ⟨x, hx⟩ := hne
  have hσ : (cov U ![i, j, k, l]).Nonempty := ⟨x, (mem_cov_four U).2 hx⟩
  have h1 := hm _ hσ
  rw [sum_faces_four] at h1
  have h2 := hn _ hσ
  simp only [coboundaryTwo] at h2
  change 2 * n ![i, j, k, l] = E j k l - E i k l + E i j l - E i j k at h2
  rw [← h2, h1]

end Integral

end IndexTheory.Index.S00aCech

#lint- only unusedArguments simpNF checkType synTaut
