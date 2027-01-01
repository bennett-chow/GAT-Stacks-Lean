import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.ContinuousOn
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section
open Set Filter
open scoped Topology

namespace IndexTheory

/-! ### Collar cutoffs (APS step A2.4(c))

On a manifold with a neck chart `σ : T → Y × ℝ` (`T` open), a function `ψ` of the neck time which
vanishes outside `[-a, a]` defines the global function `x ↦ ψ((σ x).2)` on `T`, extended by `0`.
It is continuous as soon as the part of `T` with `|time| ≤ a` lies in a compact subset of `T`
(for a compact cross-section `Y` this is the image of `Y × [-a, a]`). -/

/-- The collar cutoff: `ψ` of the neck time on `T`, and `0` off `T`. -/
def collarCutoff {M N : Type*} (T : Set M) [DecidablePred (· ∈ T)] (σ : M → N × ℝ)
    (ψ : ℝ → ℝ) (x : M) : ℝ :=
  if x ∈ T then ψ (σ x).2 else 0

theorem continuous_collarCutoff {M N : Type*} [TopologicalSpace M] [T2Space M] [TopologicalSpace N]
    {T : Set M} [DecidablePred (· ∈ T)] {σ : M → N × ℝ} {ψ : ℝ → ℝ} {a : ℝ} {K₀ : Set M}
    (hT : IsOpen T) (hσ : ContinuousOn σ T) (hψ : Continuous ψ)
    (hψa : ∀ u, a < |u| → ψ u = 0) (hK₀ : IsCompact K₀) (hK₀T : K₀ ⊆ T)
    (hsub : ∀ x ∈ T, |(σ x).2| ≤ a → x ∈ K₀) :
    Continuous (collarCutoff T σ ψ) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ T
  · have h : ContinuousAt (fun z => ψ (σ z).2) x :=
      hψ.continuousAt.comp (continuous_snd.continuousAt.comp (hσ.continuousAt (hT.mem_nhds hx)))
    refine h.congr (Filter.eventuallyEq_of_mem (hT.mem_nhds hx) fun z hz => ?_)
    simp [collarCutoff, hz]
  · have hxK : x ∉ K₀ := fun h => hx (hK₀T h)
    have hN : K₀ᶜ ∈ 𝓝 x := hK₀.isClosed.isOpen_compl.mem_nhds hxK
    refine (continuousAt_const (y := (0 : ℝ))).congr
      (Filter.eventuallyEq_of_mem hN fun z hz => ?_)
    simp only [collarCutoff]
    split_ifs with hzT
    · have : a < |(σ z).2| := lt_of_not_ge fun h => hz (hsub z hzT h)
      exact (hψa _ this).symm
    · rfl

end IndexTheory
