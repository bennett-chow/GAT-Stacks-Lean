import IndexTheory.Index.ActualSuppliedTargetDensityConsumer4
import IndexTheory.Index.CompletedDPlus4
import IndexTheory.Index.MetricCotangentCoulombH4
import Mathlib.Tactic.Linter

/-!
# Dense range of the completed Coulomb d⁺ (T3, dense-range item), pointwise form

The literal SW theorems use the bounded operator `L : K4 → allChartRange … imaginarySelfDual`,
which is a composite of three maps:
- the inclusion of Codex's imaginary Coulomb slice `K4`;
- multiplication by `-i` back to the real H4 completion (`realToImaginaryH4.symm`);
- Codex's completed d⁺ `T` (`CompletedDPlus4.exists_unique_completed_dPlus`), the unique bounded
  extension of the smooth physical d⁺ into the closed literal target.

Their T3 hypotheses say exactly that `L` has a two-sided continuous inverse.

The only declaration here is `literalTarget_subset_closure_coulombDPlus`. Assume every element of
the literal target is a limit of embedded smooth `d⁺ β` with `δβ = 0` (the item E/F density
conclusion). Then every element of the literal target is a limit, in the ambient H3 space, of
`T (e⁻¹ v)` with `v ∈ K4`. The reason is that each smooth coclosed `β` gives the K4 element `i·β`
(`ProCoulomb4.divergence_free_mem_K4`), whose image is `d⁺ β` by the defining identity of the
completed d⁺.

This is the dense range of `L`, stated pointwise. The `DenseRange` of the literal composite
itself is not stated here: elaborating that composite in source is pathologically slow. Not
claimed here: the `DenseRange` form, closed range, injectivity, or the inverse T3.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CoulombDenseRange4
open Bundle Set DifferentialGeometry DifferentialGeometry.Topology
open Spin4 Spin4.VariationWeitzenbock4 MetricComplexCotangent MetricComplexTwoForm4 MetricTwoFormRange4
open SmoothDPlus4 SmoothRealCodifferential4 HermitianSectionH3ClosedRange
open IndexTheory.Donaldson IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open scoped Manifold ContDiff
local notation "I₄" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {M : Type} [TopologicalSpace M] [ChartedSpace R4 M] [IsManifold I₄ ∞ M]
  [CompactSpace M] [T2Space M]

/-- **Density of the completed Coulomb d⁺ on `K4` in the literal target.** Every element of
the literal target is a limit of `T (e⁻¹ v)` with `v ∈ K4`, where `T` is Codex's completed d⁺ and
`e` is `realToImaginaryH4`. This is pointwise the dense range of the literal operator
`T ∘L e⁻¹ ∘L (K4 ↪ ·)`; it is stated without that composition, whose elaboration across the two
instance dictionaries is pathologically slow. -/
theorem literalTarget_subset_closure_coulombDPlus (g : SmoothRiemannianMetric I₄ M) {ι : Type*}
    (C : SpinCCocycle4 I₄ M ι) (q : ι → ∀ x : M, MetricTangentCoframe g x)
    (hm : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ v : R4, ContMDiffOn I₄ (I₄).tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I₄ M))
      (C.baseSet i))
    {κ : Type*} (Q : MetricCoframeCover g κ)
    {J₀ : Type*} [Fintype J₀] (σ : SmoothPartitionOfUnity J₀ I₄ M Set.univ) (a₀ b₀ : J₀ → M)
    (ha₀ : ∀ j, tsupport (σ j) ⊆ (chartAt R4 (a₀ j)).source)
    (hb₀ : ∀ j, tsupport (σ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b₀ j)).baseSet)
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I₄ M Set.univ) (a b : J → M)
    (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt R4 (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ C.baseSet (C.indexAt (b j)))
    (hdens : SelfDualH3Density4.literalTarget C g ρ a b ha hb ⊆
      closure ((SelfDualH3Density4.embC C g ρ a b ha hb) ''
        {s | ∃ β : SmoothRealOneForm (I := I₄) (M := M),
          And (dPlus C g q hm hq β = s) (delta0 Q β = 0)})) :
    SelfDualH3Density4.literalTarget C g ρ a b ha hb ⊆
      closure (Set.range (fun v : ProCoulomb4.K4 Q σ a₀ b₀ ha₀ hb₀ =>
        ((CompletedDPlus4.exists_unique_completed_dPlus C g q hm hq Q σ a₀ b₀ ha₀ hb₀ ρ a b ha
          hb).choose_spec.2.choose
          ((MetricCotangentImaginaryH4.realToImaginaryH4 Q σ a₀ b₀ ha₀ hb₀).symm v.1) :
          SelfDualH3Density4.H3C C g ρ a b ha hb))) := by
  refine hdens.trans (closure_mono ?_)
  rintro _ ⟨s, ⟨β, rfl, hβ⟩, rfl⟩
  have hdiv : ∀ x, DifferentialGeometry.Integral.DivergenceTheorem.divergenceG g
      (SmoothRealCovectorSharp4.sharpSection Q β) x = 0 := by
    intro x
    have h0 := congrFun hβ x
    rw [delta0_eq_neg_divergence] at h0
    exact neg_eq_zero.mp h0
  refine ⟨⟨MetricCotangentImaginaryH4.imaginarySmoothH4 Q σ a₀ b₀ ha₀ hb₀ β,
    ProCoulomb4.divergence_free_mem_K4 Q σ a₀ b₀ ha₀ hb₀ β hdiv⟩, ?_⟩
  have he : (MetricCotangentImaginaryH4.realToImaginaryH4 Q σ a₀ b₀ ha₀ hb₀).symm
      (MetricCotangentImaginaryH4.imaginarySmoothH4 Q σ a₀ b₀ ha₀ hb₀ β) =
      MetricCotangentH4Real.realSmoothH4 Q σ a₀ b₀ ha₀ hb₀ β :=
    (MetricCotangentImaginaryH4.realToImaginaryH4 Q σ a₀ b₀ ha₀ hb₀).symm_apply_apply _
  exact (congrArg (fun x => ((CompletedDPlus4.exists_unique_completed_dPlus C g q hm hq Q σ a₀ b₀ ha₀
    hb₀ ρ a b ha hb).choose_spec.2.choose x : SelfDualH3Density4.H3C C g ρ a b ha hb)) he).trans
    ((CompletedDPlus4.exists_unique_completed_dPlus C g q hm hq Q σ a₀ b₀ ha₀ hb₀ ρ a b ha
      hb).choose_spec.2.choose_spec.1.1 β)

end IndexTheory.Index.CoulombDenseRange4
#lint- only unusedArguments simpNF checkType synTaut
