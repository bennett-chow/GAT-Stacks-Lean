import Continuation.DiracLocalGraph.FiniteGraphAssembly
import Continuation.DiracLocalGraph.GraphLimitExistence
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! Finite graph assembly needs only the original additive maps and their continuity. -/
noncomputable section
namespace Smoothability.DiracLocalGraph
open Filter
open scoped Topology

/-- Assemble local witnesses using the same additive maps, without asking typeclass search
for extra scalar structures on the completed graph carriers. -/
theorem exists_finite_additive_graph_approximation
    {S A B LA LB J : Type*} [AddCommGroup S]
    [NormedAddCommGroup A] [NormedAddCommGroup B]
    [NormedAddCommGroup LA] [NormedAddCommGroup LB] [Fintype J]
    (e : S →+ A) (d : S →+ B)
    (iA : A →+ LA) (hiA : Function.Injective iA)
    (iB : B →+ LB) (hiB : Function.Injective iB) (ciB : Continuous iB)
    (D : A →+ LB) (cD : Continuous D) (hD : ∀ ψ, D (e ψ) = iB (d ψ))
    (P : J → LA → LA) (u : A) (f : B)
    (hpartition : ∑ j, P j (iA u) = iA u) (huf : D u = iB f)
    (hlocal : ∀ j, HasLocalizedGraphApproximation e d iA (P j (iA u))) :
    ∃ ψ : ℕ → S,
      Tendsto (fun n => e (ψ n)) atTop (𝓝 u) ∧
      Tendsto (fun n => d (ψ n)) atTop (𝓝 f) := by
  classical
  choose ψ v w hv hw hi using hlocal
  have hsumv : (∑ j, v j) = u := by
    apply hiA
    calc
      iA (∑ j, v j) = ∑ j, iA (v j) := map_sum iA _ _
      _ = ∑ j, P j (iA u) := Finset.sum_congr rfl (fun j _ => hi j)
      _ = iA u := hpartition
  have hgraph (j : J) : D (v j) = iB (w j) := by
    have hl := (cD.tendsto (v j)).comp (hv j)
    have hr : Tendsto (fun n => D (e (ψ j n))) atTop (𝓝 (iB (w j))) := by
      simpa only [Function.comp_def, hD] using (ciB.tendsto (w j)).comp (hw j)
    exact tendsto_nhds_unique hl hr
  have hsumw : (∑ j, w j) = f := by
    apply hiB
    calc
      iB (∑ j, w j) = ∑ j, iB (w j) := map_sum iB _ _
      _ = ∑ j, D (v j) := Finset.sum_congr rfl (fun j _ => (hgraph j).symm)
      _ = D (∑ j, v j) := (map_sum D _ _).symm
      _ = D u := congrArg D hsumv
      _ = iB f := huf
  refine ⟨fun n => ∑ j, ψ j n, ?_, ?_⟩
  · simpa only [map_sum, hsumv] using
      tendsto_finsetSum Finset.univ (fun j _ => hv j)
  · simpa only [map_sum, hsumw] using
      tendsto_finsetSum Finset.univ (fun j _ => hw j)

end Smoothability.DiracLocalGraph
