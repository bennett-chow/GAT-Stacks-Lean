/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! # Coordinate germs of one map in two charts

The two parameter spaces may differ. Actual input/output overlap and
continuity yield both inverse-coordinate identities and genuine transition
domains on one neighborhood. No agreement of separately defined maps is used.
-/

open Filter Set
open scoped Topology

namespace OpenPartialHomeomorph

variable {E F M : Type*} [TopologicalSpace E] [TopologicalSpace F]
  [TopologicalSpace M]

/-- Both chart expressions of one physical map have the genuine conjugacy
germs and transition source memberships. Only continuity at the physical
base point is needed. The reverse germ is needed for endpoint derivatives. -/
theorem eventually_coordinate_conjugacy
    (Fb : OpenPartialHomeomorph E M) (Fq : OpenPartialHomeomorph F M) (R : M → M) (z : E)
    (hz : z ∈ Fb.source) (hq : Fb z ∈ Fq.target)
    (hR : ContinuousAt R (Fb z))
    (hRb : R (Fb z) ∈ Fb.target) (hRq : R (Fb z) ∈ Fq.target) :
    let G := Fq.trans Fb.symm
    let Gamma := Fb.trans Fq.symm
    let Rb := fun w => Fb.symm (R (Fb w))
    let Rq := fun u => Fq.symm (R (Fq u))
    ∀ᶠ w in 𝓝 z,
      w ∈ Gamma.source ∧ Gamma w ∈ Fq.source ∧
      Rq (Gamma w) ∈ G.source ∧ Rb w ∈ Gamma.source ∧
      Rb w = G (Rq (Gamma w)) ∧ Rq (Gamma w) = Gamma (Rb w) := by
  let Gamma := Fb.trans Fq.symm
  let Rb := fun w => Fb.symm (R (Fb w))
  let Rq := fun u => Fq.symm (R (Fq u))
  have hFb : ContinuousAt Fb z := Fb.continuousAt hz
  have hRFb : ContinuousAt (fun w => R (Fb w)) z := hR.comp hFb
  dsimp only
  filter_upwards [Fb.open_source.mem_nhds hz,
    hFb.preimage_mem_nhds (Fq.open_target.mem_nhds hq),
    hRFb.preimage_mem_nhds (Fb.open_target.mem_nhds hRb),
    hRFb.preimage_mem_nhds (Fq.open_target.mem_nhds hRq)] with w hw hwq hwb hwout
  have hqin : Fq.symm (Fb w) ∈ Fq.source := Fq.map_target hwq
  have hqcancel : Fq (Fq.symm (Fb w)) = Fb w := Fq.right_inv hwq
  have houtput : Rq (Gamma w) = Fq.symm (R (Fb w)) := by
    change Fq.symm (R (Fq (Fq.symm (Fb w)))) = _
    rw [hqcancel]
  have hboutput : Fb (Rb w) = R (Fb w) := Fb.right_inv hwb
  have hqoutput : Fq (Rq (Gamma w)) = R (Fb w) := by
    rw [houtput]
    exact Fq.right_inv hwout
  refine ⟨?_, hqin, ?_, ?_, ?_, ?_⟩
  · exact ⟨hw, hwq⟩
  · change Rq (Gamma w) ∈ Fq.source ∧ Fq (Rq (Gamma w)) ∈ Fb.target
    refine ⟨?_, ?_⟩
    · rw [houtput]
      exact Fq.map_target hwout
    · rw [hqoutput]
      exact hwb
  · change Rb w ∈ Fb.source ∧ Fb (Rb w) ∈ Fq.target
    exact ⟨Fb.map_target hwb, hboutput.symm ▸ hwout⟩
  · change Rb w = Fb.symm (Fq (Rq (Gamma w)))
    rw [hqoutput]
  · change Rq (Gamma w) = Fq.symm (Fb (Rb w))
    rw [hboutput, houtput]

end OpenPartialHomeomorph
