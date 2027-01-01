import Mathlib.Topology.Algebra.Monoid

open Filter
open scoped Topology BigOperators
namespace IndexTheory.Index.FiniteFunctionAssembly

/-- A finite sum is identified through a faithful additive function, with no
module, norm, or bundled linear-map structure. -/
theorem sum_eq_of_injective
    {N P X : Type*} [Fintype N] [AddCommMonoid P] [AddCommMonoid X]
    (ip : P → X) (hinj : Function.Injective ip)
    (hsum : ∀ v : N → P, ip (∑ j, v j) = ∑ j, ip (v j))
    (v : N → P) (w : N → X) (u : P)
    (hv : ∀ j, ip (v j) = w j) (hw : ∑ j, w j = ip u) :
    ∑ j, v j = u := by
  apply hinj
  exact (hsum v).trans ((Finset.sum_congr rfl (fun j _ => hv j)).trans hw)

/-- Finite convergence uses a plain function's sum law; no continuity of that
function is assumed or needed. -/
theorem tendsto_of_map_sum
    {N S P : Type*} [Fintype N] [AddCommMonoid S] [AddCommMonoid P]
    [TopologicalSpace P] [ContinuousAdd P]
    (e : S → P) (he : ∀ v : N → S, e (∑ j, v j) = ∑ j, e (v j))
    (s : N → ℕ → S) (v : N → P) (u : P)
    (hs : ∀ j, Tendsto (fun n => e (s j n)) atTop (𝓝 (v j)))
    (hu : ∑ j, v j = u) :
    Tendsto (fun n => e (∑ j, s j n)) atTop (𝓝 u) := by
  have hh := tendsto_finsetSum Finset.univ (fun j _ => hs j)
  exact hu ▸ (hh.congr (fun n => (he (fun j => s j n)).symm))

/-- One sum sequence realizes both graph limits. The second function may be
an actual operator followed by an embedding, without bundling their composite. -/
theorem exists_graph_sequence
    {N S P Q : Type*} [Fintype N] [AddCommMonoid S]
    [AddCommMonoid P] [TopologicalSpace P] [ContinuousAdd P]
    [AddCommMonoid Q] [TopologicalSpace Q] [ContinuousAdd Q]
    (e : S → P) (d : S → Q)
    (he : ∀ v : N → S, e (∑ j, v j) = ∑ j, e (v j))
    (hd : ∀ v : N → S, d (∑ j, v j) = ∑ j, d (v j))
    (s : N → ℕ → S) (v : N → P) (w : N → Q) (u : P) (f : Q)
    (hs : ∀ j, Tendsto (fun n => e (s j n)) atTop (𝓝 (v j)))
    (hds : ∀ j, Tendsto (fun n => d (s j n)) atTop (𝓝 (w j)))
    (hu : ∑ j, v j = u) (hf : ∑ j, w j = f) :
    ∃ t : ℕ → S, Tendsto (fun n => e (t n)) atTop (𝓝 u) ∧
      Tendsto (fun n => d (t n)) atTop (𝓝 f) := by
  exact ⟨fun n => ∑ j, s j n, tendsto_of_map_sum e he s v u hs hu,
    tendsto_of_map_sum d hd s w f hds hf⟩

end IndexTheory.Index.FiniteFunctionAssembly
