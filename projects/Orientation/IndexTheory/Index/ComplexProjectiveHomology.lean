import IndexTheory.Index.ComplexProjectiveRelativeHomology
import Mathlib.Tactic.Linter

/-!
# Integral singular homology of complex projective space

`CP m` is the actual projectivization of `ℂ^{m+1}` with its quotient topology. Using
the top-cell attachment `ℙ(ℂ^{m+1} × ℂ) = ℙ(ℂ^{m+1}) ∪ e^{2m+2}` and the exact
sequence of the pair, its actual integral singular homology vanishes above degree
`2m` and in every odd degree, and is infinite cyclic in degree `2m`. The hyperplane
inclusion `CP m → CP (m+1)`, `[v] ↦ [0 : v]`, is bijective on homology in every degree
at most `2m`, and in the top degree the absolute homology maps bijectively onto the
homology relative to the hyperplane.

No cohomology, cap product or fundamental-class normalization is asserted here.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.ComplexProjectiveHomology
open Topology DifferentialGeometry.Topology DifferentialGeometry.ProjectiveSpace
open IndexTheory.Donaldson IndexTheory.Donaldson.ComplexProjectiveLink
open IndexTheory.Index.ComplexProjectiveDiskAttachment IndexTheory.Index.ComplexProjectiveCellHomology
open IndexTheory.Index.ComplexProjectiveRelativeHomology

universe u

section Pair
variable {X : Type u} [TopologicalSpace X] (A : Set X)

/-- When both adjacent relative groups vanish, the subspace inclusion is bijective. -/
theorem inclusion_bijective_of_relative_subsingleton (k : ℕ)
    (h1 : Subsingleton (integralRelativeHomology (k + 1) A))
    (h0 : Subsingleton (integralRelativeHomology k A)) :
    Function.Bijective (integralSingularHomologyMap k (singularSubspaceInclusion A)) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := ((integralRelative_exact_subspace k A) x).mp hx
    rw [Subsingleton.elim r 0, map_zero]
  · intro y
    exact ((integralRelative_exact_absolute k A) y).mp (Subsingleton.elim _ _)

/-- Vanishing of the subspace and pair groups forces vanishing of the space. -/
theorem absolute_subsingleton_of_subspace_relative (k : ℕ)
    (hA : Subsingleton (integralSingularHomology k A))
    (hrel : Subsingleton (integralRelativeHomology k A)) :
    Subsingleton (integralSingularHomology k X) := by
  have key : ∀ z : integralSingularHomology k X, z = 0 := fun z => by
    obtain ⟨a, rfl⟩ := ((integralRelative_exact_absolute k A) z).mp (Subsingleton.elim _ _)
    rw [Subsingleton.elim a 0, map_zero]
  exact ⟨fun x y => (key x).trans (key y).symm⟩

/-- If the subspace has no homology in degrees `n` and `n+1`, absolute homology in
degree `n+1` maps bijectively to relative homology. -/
theorem absoluteToRelative_bijective_of_subspace (n : ℕ)
    (h1 : Subsingleton (integralSingularHomology (n + 1) A))
    (h0 : Subsingleton (integralSingularHomology n A)) :
    Function.Bijective (integralAbsoluteToRelative (n + 1) A) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := ((integralRelative_exact_absolute (n + 1) A) x).mp hx
    rw [Subsingleton.elim a 0, map_zero]
  · intro r
    exact ((integralRelative_exact_relative n A) r).mp (Subsingleton.elim _ _)

end Pair

/-- Actual integral homology is invariant under homeomorphism. -/
def homologyEquivOfHomeomorph {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (k : ℕ) (e : X ≃ₜ Y) : integralSingularHomology k X ≃ₗ[ℤ] integralSingularHomology k Y :=
  LinearEquiv.ofLinearMap (integralSingularHomologyMap k e) (integralSingularHomologyMap k e.symm)
    (by
      rw [← integralSingularHomologyMap_comp]
      rw [show (e : C(X, Y)).comp (e.symm : C(Y, X)) = ContinuousMap.id Y by ext; simp]
      exact integralSingularHomologyMap_id k)
    (by
      rw [← integralSingularHomologyMap_comp]
      rw [show (e.symm : C(Y, X)).comp (e : C(X, Y)) = ContinuousMap.id X by ext; simp]
      exact integralSingularHomologyMap_id k)

@[simp] theorem homologyEquivOfHomeomorph_apply {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (k : ℕ) (e : X ≃ₜ Y) (c : integralSingularHomology k X) :
    homologyEquivOfHomeomorph k e c = integralSingularHomologyMap k e c := rfl

section Hyperplane
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem isClosedEmbedding_hyperplaneMap : IsClosedEmbedding (hyperplaneMap E) := by
  have := compactSpace_projectivization (E := E)
  exact continuous_hyperplaneInclusion.isClosedEmbedding hyperplaneInclusion_injective

/-- The hyperplane `ℙ(E)` is homeomorphic to its actual image in `ℙ(E × ℂ)`. -/
def hyperplaneRangeHomeomorph : Projectivization ℂ E ≃ₜ Set.range (hyperplaneMap E) :=
  (isClosedEmbedding_hyperplaneMap E).isEmbedding.toHomeomorph

end Hyperplane

/-- Actual complex projective `m`-space. -/
abbrev CP (m : ℕ) := Projectivization ℂ (Fin (m + 1) → ℂ)

/-- Coordinates `(v, t) ↦ (t, v)` identifying `ℂ^{m+1} × ℂ` with `ℂ^{m+2}`. -/
def coordinateEquiv (m : ℕ) : ((Fin (m + 1) → ℂ) × ℂ) ≃L[ℂ] (Fin (m + 2) → ℂ) :=
  (ContinuousLinearEquiv.prodComm ℂ (Fin (m + 1) → ℂ) ℂ).trans
    (Fin.consEquivL ℂ (fun _ : Fin (m + 2) => ℂ))

/-- The projective identification `ℙ(ℂ^{m+1} × ℂ) ≃ₜ CP (m+1)`. -/
def extensionHomeomorph (m : ℕ) : Projectivization ℂ ((Fin (m + 1) → ℂ) × ℂ) ≃ₜ CP (m + 1) :=
  homeomorphMap (coordinateEquiv m)

/-- The hyperplane inclusion `CP m → CP (m+1)`, `[v] ↦ [0 : v]`. -/
def hyperplaneEmbedding (m : ℕ) : C(CP m, CP (m + 1)) :=
  (extensionHomeomorph m : C(_, CP (m + 1))).comp
    ((singularSubspaceInclusion (Set.range (hyperplaneMap (Fin (m + 1) → ℂ)))).comp
      (hyperplaneRangeHomeomorph (Fin (m + 1) → ℂ) : C(CP m, _)))

theorem cellDim_CP (m : ℕ) : cellDim (Fin (m + 1) → ℂ) = 2 * (m + 1) := by
  rw [cellDim_eq, Module.finrank_fin_fun]

private def zeroEquiv : CP 0 ≃ₜ ComplexProjectiveZero :=
  homeomorphMap (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ)

private theorem zero_subsingleton (k : ℕ) (hk : k ≠ 0) :
    Subsingleton (integralSingularHomology k (CP 0)) := by
  have := integralSingularHomology_subsingleton_of_contractible k hk PUnit
  exact (homologyEquivOfHomeomorph k (zeroEquiv.trans complexProjectiveZeroHomeomorphPoint)).injective.subsingleton

private theorem zero_generator :
    ∃ c : integralSingularHomology 0 (CP 0), Function.Bijective (fun z : ℤ => z • c) := by
  let e := (homologyEquivOfHomeomorph 0 zeroEquiv).symm
  refine ⟨e complexProjectiveZeroClass, ?_⟩
  simpa only [Function.comp_def, map_zsmul] using e.bijective.comp complexProjectiveZeroClass_generator

/-- The integral homology of `CP m`: zero above degree `2m` and in odd degrees, and
infinite cyclic in degree `2m`. -/
theorem homology_CP (m : ℕ) :
    (∀ k, (2 * m < k ∨ Odd k) → Subsingleton (integralSingularHomology k (CP m))) ∧
      ∃ c : integralSingularHomology (2 * m) (CP m), Function.Bijective (fun z : ℤ => z • c) := by
  induction m with
  | zero =>
    refine ⟨fun k hk => zero_subsingleton k ?_, zero_generator⟩
    rcases hk with hk | hk
    · omega
    · rintro rfl; exact (Nat.not_odd_zero hk).elim
  | succ m ih =>
    set E := Fin (m + 1) → ℂ
    set A := Set.range (hyperplaneMap E)
    have hN := cellDim_CP m
    have hA : ∀ k, (2 * m < k ∨ Odd k) → Subsingleton (integralSingularHomology k A) :=
      fun k hk => by
        have := ih.1 k hk
        exact (homologyEquivOfHomeomorph k (hyperplaneRangeHomeomorph E)).symm.injective.subsingleton
    have hrel : ∀ k, k ≠ 2 * (m + 1) → Subsingleton (integralRelativeHomology k A) :=
      fun k hk => projectiveRelative_subsingleton E k (by rw [hN]; exact hk)
    let eX := fun k => homologyEquivOfHomeomorph k (extensionHomeomorph m)
    refine ⟨fun k hk => ?_, ?_⟩
    · have hk' : k ≠ 2 * (m + 1) := by
        rcases hk with hk | hk
        · omega
        · rintro rfl; exact (Nat.not_odd_iff_even.mpr (even_two_mul _)) hk
      have hA' : Subsingleton (integralSingularHomology k A) := hA k (by
        rcases hk with hk | hk
        · left; omega
        · right; exact hk)
      have := absolute_subsingleton_of_subspace_relative A k hA' (hrel k hk')
      exact (eX k).symm.injective.subsingleton
    · have key : ∃ c : integralRelativeHomology (cellDim E) A,
          Function.Bijective (fun z : ℤ => z • c) := projectiveRelative_generator E
      rw [hN] at key
      obtain ⟨c, hc⟩ := key
      have hbij : Function.Bijective (integralAbsoluteToRelative (2 * m + 1 + 1) A) :=
        absoluteToRelative_bijective_of_subspace A (2 * m + 1)
          (hA _ (Or.inl (by omega))) (hA _ (Or.inr ⟨m, rfl⟩))
      let e := (LinearEquiv.ofBijective _ hbij).symm.trans (eX (2 * m + 1 + 1))
      refine ⟨e c, ?_⟩
      simpa only [Function.comp_def, map_zsmul] using e.bijective.comp hc

/-- In the top degree `2(m+1)`, absolute homology of `ℙ(ℂ^{m+1} × ℂ)` maps bijectively
onto its homology relative to the hyperplane. -/
theorem absoluteToRelative_top_bijective (m : ℕ) :
    Function.Bijective (integralAbsoluteToRelative (2 * m + 1 + 1)
      (Set.range (hyperplaneMap (Fin (m + 1) → ℂ)))) := by
  have h1 := (homology_CP m).1
  have hA : ∀ k, (2 * m < k ∨ Odd k) →
      Subsingleton (integralSingularHomology k (Set.range (hyperplaneMap (Fin (m + 1) → ℂ)))) :=
    fun k hk => by
      have := h1 k hk
      exact (homologyEquivOfHomeomorph k
        (hyperplaneRangeHomeomorph (Fin (m + 1) → ℂ))).symm.injective.subsingleton
  exact absoluteToRelative_bijective_of_subspace _ (2 * m + 1)
    (hA _ (Or.inl (by omega))) (hA _ (Or.inr ⟨m, rfl⟩))

/-- The hyperplane inclusion is bijective on homology in every degree `k ≤ 2m`. -/
theorem hyperplaneEmbedding_bijective (m k : ℕ) (hk : k ≤ 2 * m) :
    Function.Bijective (integralSingularHomologyMap k (hyperplaneEmbedding m)) := by
  have hN := cellDim_CP m
  have hpair := inclusion_bijective_of_relative_subsingleton
    (Set.range (hyperplaneMap (Fin (m + 1) → ℂ))) k
    (projectiveRelative_subsingleton _ (k + 1) (by rw [hN]; omega))
    (projectiveRelative_subsingleton _ k (by rw [hN]; omega))
  rw [hyperplaneEmbedding, integralSingularHomologyMap_comp, integralSingularHomologyMap_comp]
  exact (homologyEquivOfHomeomorph k (extensionHomeomorph m)).bijective.comp
    (hpair.comp (homologyEquivOfHomeomorph k (hyperplaneRangeHomeomorph _)).bijective)

end IndexTheory.Index.ComplexProjectiveHomology
#lint- only unusedArguments simpNF checkType synTaut
