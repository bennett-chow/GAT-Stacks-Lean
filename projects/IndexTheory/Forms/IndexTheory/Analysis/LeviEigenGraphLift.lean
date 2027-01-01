import IndexTheory.Analysis.LeviEigenGraph
import IndexTheory.Analysis.LeviSectionL2
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Linear lifting of heat eigenspaces into the actual closed operator graph -/
noncomputable section
open Set Filter Topology MeasureTheory Module.End
open scoped BoundedContinuousFunction
namespace IndexTheory.LeviL2
open FibreTransport
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : X → V →L[ℝ] V →L[ℝ] ℝ} (hP : PosPairing P) {Q R QL R' RL : ℝ → X → X → (V →L[ℝ] V)}
  {T A a β A' : ℝ} {S : Set ((X →ᵇ V) × (X →ᵇ V))}


/-- Every nonzero heat eigenspace lifts linearly into the same closed core graph. Its first
component realizes the original L² vector and its second component is the generator eigenvalue
`-log m / τ` times the first. -/
theorem exists_eigenGraph_lift (H : Volterra.ParametrixHyp μ Q R T A a β)
    (D : LeviHeat.CoreHyp μ H P QL R' RL S A') {τ : ℝ} (hτ : τ ∈ Ioo 0 (T / 2))
    (hτT : τ ∈ Ioo 0 T) {m : ℝ} (hm : m ≠ 0) :
    ∃ L : eigenspace (heatOp μ hP H hτT).toLinearMap m →ₗ[ℝ]
      (Submodule.span ℝ S).topologicalClosure,
      ∀ f, toLpB hP μ (L f).val.1 = (f : Lp (Fib V) 2 μ) ∧
        (L f).val.2 = (-Real.log m / τ) • (L f).val.1 := by
  let C := (Submodule.span ℝ S).topologicalClosure
  let ell := -Real.log m / τ
  let G : Submodule ℝ C :=
    { carrier := {p | p.val.2 = ell • p.val.1}
      zero_mem' := by simp
      add_mem' := by intro p q hp hq; change p.val.2 + q.val.2 = ell • (p.val.1 + q.val.1); rw [hp, hq, smul_add]
      smul_mem' := by
        intro r p hp
        change r • p.val.2 = ell • (r • p.val.1)
        rw [hp, smul_comm] }
  let aG : G →ₗ[ℝ] Lp (Fib V) 2 μ :=
    { toFun := fun p => toLpB hP μ p.val.val.1
      map_add' := fun p q => map_add (toLpB hP μ) _ _
      map_smul' := fun r p => map_smul (toLpB hP μ) r _ }
  have hle : eigenspace (heatOp μ hP H hτT).toLinearMap m ≤ aG.range := by
    intro f hf
    obtain ⟨u, hfu, hu⟩ := eigen_rep_mem_closed_core μ hP H D hτ hτT f hm
      (mem_eigenspace_iff.mp hf)
    refine ⟨⟨⟨(u, ell • u), hu⟩, rfl⟩, ?_⟩
    exact hfu.symm
  let b := Submodule.inclusion hle
  let : Module.Projective ℝ aG.range := Module.Projective.of_basis (Module.Basis.ofVectorSpace ℝ aG.range)
  obtain ⟨r, hr⟩ := aG.rangeRestrict.exists_rightInverse_of_surjective aG.range_rangeRestrict
  let L := G.subtype.comp (r.comp b)
  refine ⟨L, fun f => ⟨?_, ?_⟩⟩
  · have hh := LinearMap.congr_fun hr (b f)
    exact congrArg Subtype.val hh
  · exact (r (b f)).property

end IndexTheory.LeviL2
