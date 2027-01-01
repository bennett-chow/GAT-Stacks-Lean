/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Basic.Real.Basic

/-! A compact set with a positive local radius at each point admits a finite
choice of centers and a uniform positive lower bound on their radii. No
continuity of the radius function is required. -/

open Set

namespace RicciFlow.Topology

/-- Every point of a compact set lies in one of the prescribed balls whose
radius is at least a common positive number. The compact set may be empty. -/
theorem exists_uniform_local_radius {X : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK : IsCompact K) (radius : K → ℝ) (hpos : ∀ c, 0 < radius c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ∃ c : K, dist x c < radius c ∧ ε ≤ radius c := by
  classical
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun c : K => Metric.ball (c : X) (radius c))
    (fun _ => Metric.isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩,
      by simpa only [Metric.mem_ball, dist_self] using hpos ⟨x, hx⟩⟩)
  rcases F.eq_empty_or_nonempty with hF0 | hFne
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hx
    have h := hF hx
    simp [hF0] at h
  · refine ⟨F.inf' hFne radius, ?_, ?_⟩
    · exact (Finset.lt_inf'_iff hFne).mpr (fun c _ => hpos c)
    · intro x hx
      obtain ⟨c, hc⟩ := mem_iUnion.mp (hF hx)
      obtain ⟨hcF, hxc⟩ := mem_iUnion.mp hc
      exact ⟨c, hxc, Finset.inf'_le radius hcF⟩

end RicciFlow.Topology
