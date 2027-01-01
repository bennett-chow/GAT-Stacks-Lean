import Mathlib.Topology.Sequences

/-! Generic graph closure: a simultaneous smooth graph limit gives a unique
representative in a graph whose range is exactly that closure. -/
namespace Smoothability.DiracLocalGraph
open Set Filter
open scoped Topology

/-- The first component alone is faithful; no continuity of a stronger operator
and no arbitrary choice of a new completed carrier enter this argument. -/
theorem existsUnique_of_smooth_graph_sequence
    {S Z X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (G : Z → X × Y) (j : Z → X) (A : Z → Y)
    (e : S → X) (d : S → Y)
    (hG : ∀ z, G z = (j z, A z)) (hj : Function.Injective j)
    (hrange : Set.range G = closure (Set.range (fun ψ => (e ψ, d ψ))))
    (u : X) (f : Y)
    (hseq : ∃ ψ : ℕ → S,
      Tendsto (fun n => e (ψ n)) atTop (𝓝 u) ∧
      Tendsto (fun n => d (ψ n)) atTop (𝓝 f)) :
    ∃! z : Z, j z = u ∧ A z = f := by
  obtain ⟨ψ, hu, hf⟩ := hseq
  have hmem : (u, f) ∈ closure (Set.range (fun φ => (e φ, d φ))) :=
    mem_closure_of_tendsto (hu.prodMk_nhds hf)
      (Eventually.of_forall fun n => ⟨ψ n, rfl⟩)
  rw [← hrange] at hmem
  obtain ⟨z, hz⟩ := hmem
  have hp : (j z, A z) = (u, f) := (hG z).symm.trans hz
  have hjz : j z = u := congrArg Prod.fst hp
  have hAz : A z = f := congrArg Prod.snd hp
  exact ⟨z, ⟨hjz, hAz⟩, fun z' hz' => hj (hz'.1.trans hjz.symm)⟩

end Smoothability.DiracLocalGraph
