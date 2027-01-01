/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.Spacetime.Basic
import Mathlib.Topology.Connected.Clopen

/-! # Continuation of regular spacetime paths on a connected set of times -/
noncomputable section
open Set Filter Function RicciFlow.Geometry
open scoped Topology Manifold
namespace RicciFlow.VolumeDichotomy

/-- A chart representative at an interior time defines a continuous physical germ,
including when the path parameter is restricted to a closed interval. -/
theorem closedChart_path_continuousAt_of_local_representation
    {I J : Set ℝ} {X : Type*} [TopologicalSpace X] {time : X → ℝ}
    (A : SpacetimeChart I X time) (c : J → X) (q : J) (γ : ℝ → A.Carrier)
    (hγ : ContinuousAt γ (q : ℝ)) (hA : A.times ∈ 𝓝 (q : ℝ))
    (coord : ∀ᶠ (r : J) in 𝓝 q, ∃ hr : (r : ℝ) ∈ A.times, c r = A (γ r, ⟨r, hr⟩)) :
    ContinuousAt c q := by
  classical
  let τ (r : J) : A.times := if hr : (r : ℝ) ∈ A.times then ⟨r, hr⟩
    else ⟨q, mem_of_mem_nhds hA⟩
  have times : ∀ᶠ (r : J) in 𝓝 q, (r : ℝ) ∈ A.times := continuous_subtype_val.continuousAt hA
  have clock : ContinuousAt τ q := by
    apply tendsto_subtype_rng.mpr
    rw [show (τ q : ℝ) = (q : ℝ) by simp [τ, mem_of_mem_nhds hA]]
    apply (continuous_subtype_val.tendsto q).congr'
    filter_upwards [times] with r hr
    simp [τ, hr]
  have curve : ContinuousAt (fun r : J => A (γ r, τ r)) q :=
    A.isOpenEmbedding.continuous.continuousAt.comp
      ((hγ.comp continuous_subtype_val.continuousAt).prodMk clock)
  apply curve.congr
  filter_upwards [coord] with r ⟨hr, eq⟩
  simpa only [τ, dite_eq_left hr] using eq.symm

/-- In the Hausdorff regular part, local uniqueness propagates in both directions
on a connected parameter set. Equality at either endpoint determines the path. -/
theorem closedRegularPaths_equal_at_iff {T X : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] [TopologicalSpace X] [T2Space X] (c d : T → X)
    (hc : Continuous c) (hd : Continuous d)
    (unique : ∀ q, c q = d q → c =ᶠ[𝓝 q] d) (s t : T) : c s = d s ↔ c t = d t := by
  have propagate (u v : T) (eq : c u = d u) : c v = d v := by
    let S := {r | c r = d r}
    have closed : IsClosed S := isClosed_eq hc hd
    have op : IsOpen S := isOpen_iff_mem_nhds.mpr (fun q hq => unique q hq)
    have all : S = univ := (show IsClopen S from ⟨closed, op⟩).eq_univ ⟨u, eq⟩
    exact (show v ∈ S from all ▸ mem_univ v)
  exact ⟨propagate s t, propagate t s⟩

end RicciFlow.VolumeDichotomy
