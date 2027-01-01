import Continuation.DiracLocalGraph.FiniteGraphAssembly
import Continuation.DiracLocalGraph.GraphLimitExistence

/-! Finite assembly with the local witnesses unpacked before native specialization. -/
noncomputable section
namespace Smoothability.DiracLocalGraph
open Filter
open scoped Topology

/-- Local graph approximations assemble to one global sequence
through the supplied original maps. -/
theorem exists_finite_graph_approximation
    {𝕜 S A B LA LB J : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup S] [Module 𝕜 S]
    [NormedAddCommGroup A] [NormedSpace 𝕜 A]
    [NormedAddCommGroup B] [NormedSpace 𝕜 B]
    [NormedAddCommGroup LA] [NormedSpace 𝕜 LA]
    [NormedAddCommGroup LB] [NormedSpace 𝕜 LB] [Fintype J]
    (e : S →ₗ[𝕜] A) (d : S →ₗ[𝕜] B)
    (iA : A →L[𝕜] LA) (hiA : Function.Injective iA)
    (iB : B →L[𝕜] LB) (hiB : Function.Injective iB)
    (D : A →L[𝕜] LB) (hD : ∀ ψ, D (e ψ) = iB (d ψ))
    (P : J → LA →L[𝕜] LA) (u : A) (f : B)
    (hpartition : ∑ j, P j (iA u) = iA u) (huf : D u = iB f)
    (hlocal : ∀ j, HasLocalizedGraphApproximation e d iA (P j (iA u))) :
    ∃ ψ : ℕ → S,
      Tendsto (fun n => e (ψ n)) atTop (𝓝 u) ∧
      Tendsto (fun n => d (ψ n)) atTop (𝓝 f) := by
  classical
  choose ψ v w hv hw hi using hlocal
  exact ⟨fun n => ∑ j, ψ j n,
    finite_graph_sequence_tendsto e d iA hiA iB hiB D hD P ψ v w u f
      hv hw hi hpartition huf⟩

end Smoothability.DiracLocalGraph
