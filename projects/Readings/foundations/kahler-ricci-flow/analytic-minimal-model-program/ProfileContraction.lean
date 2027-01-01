/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ProfileMesh

/-! # Equicontinuity before and after the mesh

Start with a continuous family on a compact metric space. A common
modulus on the parameter interval restricts to any set of marks
and is preserved at every step, even with varying time increments.
-/

open Filter Set
open scoped Topology

namespace MeasureTheory

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {n : ℕ} {R r s ε : ℝ} {ψ u : X → ℝ → ℝ}

/-- Use contraction at each step on two slices of the same family. -/
theorem IsProfileMesh.contract (mesh : IsProfileMesh Y n R ψ u)
    (hr : r ∈ Icc (-R) R) (hs : s ∈ Icc (-R) R)
    (close : ∀ x, |ψ x r - ψ x s| ≤ ε) : ∀ x, |u x r - u x s| ≤ ε := by
  obtain ⟨V, N, start, last, steps⟩ := mesh
  have pass (j : ℕ) (hj : j ≤ N) : ∀ x, |V j x r - V j x s| ≤ ε := by
    induction j with
    | zero => rwa [start]
    | succ j ih =>
      obtain ⟨C, P, S, m, τ, μ, h, sf, op, hh, hm, _, _, sol⟩ := steps j hj
      obtain ⟨mr, sr, _⟩ := sol r hr
      obtain ⟨ms, ss, _⟩ := sol s hs
      exact sr.abs_sub_le ss hm hh mr ms (Eventually.of_forall (ih (Nat.le_of_succ_le hj)))
  rw [← last]
  exact pass N le_rfl

/-- Uniformity in the spatial mark comes from compactness downstairs.
The mark map need not be continuous or surjective. -/
theorem uniform_at_parameter {Z W : Type*} [MetricSpace Z] [CompactSpace Z]
    (b : W → Z) {F : Z × ℝ → ℝ} (hf : ContinuousOn F (univ ×ˢ Icc (-R) R))
    (hs : s ∈ Icc (-R) R) (he : 0 < ε) :
    ∀ᶠ r in 𝓝[Icc (-R) R] s, ∀ x, |F (b x, r) - F (b x, s)| ≤ ε := by
  have unif := (isCompact_univ.prod isCompact_Icc).uniformContinuousOn_of_continuous hf
  obtain ⟨δ, hδ, small⟩ := Metric.uniformContinuousOn_iff.mp unif ε he
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds s hδ)] with r hr near
  intro x
  rw [← Real.dist_eq]
  apply le_of_lt
  apply small (b x, r) (show (b x, r) ∈ univ ×ˢ Icc (-R) R from ⟨trivial, hr⟩)
    (b x, s) (show (b x, s) ∈ univ ×ˢ Icc (-R) R from ⟨trivial, hs⟩)
  rw [Prod.dist_eq, dist_self]
  exact max_lt hδ near

end MeasureTheory
