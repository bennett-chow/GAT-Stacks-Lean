/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.ConnectedSum.CompatibleOrientation
public import Smoothability.ConnectedSum.Smooth
public import Smoothability.Topology.SmoothOrientedCoordinates

/-! # Actual smooth connected sums with independently prescribed orientations -/

public section
noncomputable section

open Set Topology DifferentialGeometry.Topology IndexTheory.Donaldson
open Smoothability.TopOrientation
open scoped Manifold ContDiff

namespace Smoothability.ChartConnectedSum

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
  [ChartedSpace Model4 M] [ChartedSpace Model4 N]
  [SimplyConnectedSpace M] [SimplyConnectedSpace N]
  [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ N]

/-- Two independently oriented smooth closed simply connected four-manifolds
admit actual smooth connected-sum coordinates for which the singular integral
pairing is the orthogonal sum with both prescribed signs. -/
theorem exists_oriented_smooth_connectedSum
    (uM : integralSingularHomology 4 M) (hM : IsFundamentalClass4 uM)
    (uN : integralSingularHomology 4 N) (hN : IsFundamentalClass4 uN) :
    ∃ (f : C(Model4, M)) (hf : IsOpenEmbedding f)
      (g : C(Model4, N)) (hg : IsOpenEmbedding g),
      IsManifold (𝓡 4) ∞ (ChartConnectedSum f hf g hg) ∧
      ∃ u : integralSingularHomology 4 (ChartConnectedSum f hf g hg),
        IsFundamentalClass4 u ∧
        Nonempty (@LinearMap.BilinForm.IsometryEquiv ℤ
          (IntegralH2 (ChartConnectedSum f hf g hg)) (IntegralH2 M × IntegralH2 N)
          _ _ _ _ Prod.instModule (intersectionForm u)
          (LinearMap.BilinForm.prod (intersectionForm uM) (intersectionForm uN))) := by
  obtain ⟨v, hv⟩ := exists_norm_eq Model4 (show (0 : ℝ) ≤ 1 by norm_num)
  have hv0 : v ≠ 0 := by
    intro h
    rw [h, norm_zero] at hv
    norm_num at hv
  have hdim : Module.finrank ℝ Model4 = 4 := by simp [Model4]
  have hc := exists_integralLocalHomology_generator v
  rw [hdim] at hc
  obtain ⟨c, hc⟩ := hc
  have hnc : Function.Bijective (fun k : ℤ => k • (-c)) := by
    simpa only [Function.comp_def, zsmul_neg] using neg_bijective.comp hc
  obtain ⟨f, hf, _, hfs, q, hqs, hqf, hfclass⟩ :=
    exists_smooth_coordinates_with_localHomologyPullback hdim v (Classical.arbitrary M)
      c hc uM (hM _)
  obtain ⟨g, hg, _, hgs, r, hrs, hrg, hgclass⟩ :=
    exists_smooth_coordinates_with_localHomologyPullback hdim v (Classical.arbitrary N)
      (-c) hnc uN (hN _)
  have hs := isManifold f hf g hg hfs hgs q hqs hqf r hrs hrg
  refine ⟨f, hf, g, hg, hs, ?_⟩
  exact exists_intersectionForm_isometry_of_compatible f hf g hg ⟨v, hv0⟩ hv uM hM uN
    (by rw [hgclass, hfclass])

end Smoothability.ChartConnectedSum
