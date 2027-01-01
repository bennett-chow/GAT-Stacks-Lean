/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Realization.Double
public import Smoothability.Realization.ProjectivePlane
public import Smoothability.Realization.SphereProduct
public import Smoothability.ConnectedSum.Invariants

/-! # Actual smooth odd zero-signature witnesses of every positive even rank -/

public section
noncomputable section

open DifferentialGeometry.Topology IndexTheory.Donaldson
open scoped Manifold ContDiff

namespace Smoothability.Realization

/-- The double of CP², followed by chosen sums with S² × S², gives actual smooth
odd zero-signature witnesses of rank `2(n+1)`. No lattice classification is used. -/
theorem exists_closed_smooth_balanced_odd (n : ℕ) :
    ∃ (M : Type) (t : TopologicalSpace M), letI := t;
      ∃ cs : ChartedSpace Model4 M, letI := cs;
        ∃ hC : CompactSpace M, letI := hC;
          ∃ hT : T2Space M, letI := hT;
            ∃ hSC : SimplyConnectedSpace M, letI := hSC;
              IsManifold (𝓡 4) ∞ M ∧ Module.finrank ℤ (IntegralH2 M) = 2 * (n + 1) ∧
                ∀ (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u),
                  intersectionSignature u hu = 0 ∧
                  ¬∀ a : IntegralH2 M, Even (intersectionForm u a a) := by
  induction n with
  | zero =>
    obtain ⟨f, hf, _, hs⟩ := ChartConnectedSum.exists_isManifold_double_at
      (E := Model4) (Classical.arbitrary ProjectivePlane)
    let := hs
    refine ⟨ChartConnectedSum f hf f hf, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, ?_, ?_⟩
    · rw [ChartConnectedSum.integralH2_finrank, projectivePlane_integralH2_finrank]
    · intro u hu
      refine ⟨ChartConnectedSum.intersectionSignature_double f hf u hu, ?_⟩
      obtain ⟨v, hv⟩ := exists_fundamentalClass4 ProjectivePlane
      intro h
      exact projectivePlane_intersectionForm_odd v hv
        ((ChartConnectedSum.intersectionForm_even_iff f hf f hf u hu v hv v hv).mp h).1
  | succ n ih =>
    obtain ⟨M, t, cs, hC, hT, hSC, hS, hRank, hForm⟩ := ih
    let := t
    let := cs
    let := hC
    let := hT
    let := hSC
    let := hS
    obtain ⟨f, hf, g, hg, _, _, hs⟩ := ChartConnectedSum.exists_isManifold_at
      (E := Model4) (Classical.arbitrary SphereProduct) (Classical.arbitrary M)
    let := hs
    refine ⟨ChartConnectedSum f hf g hg, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, ?_, ?_⟩
    · rw [ChartConnectedSum.integralH2_finrank, sphereProduct_integralH2_finrank, hRank]
      omega
    · intro u hu
      obtain ⟨v, w, hv, hw, hs, hE⟩ :=
        ChartConnectedSum.exists_intersection_invariants f hf g hg u hu
      refine ⟨?_, fun h => (hForm w hw).2 (hE.mp h).2⟩
      rw [hs, sphereProduct_intersectionSignature v hv, (hForm w hw).1, add_zero]

end Smoothability.Realization
