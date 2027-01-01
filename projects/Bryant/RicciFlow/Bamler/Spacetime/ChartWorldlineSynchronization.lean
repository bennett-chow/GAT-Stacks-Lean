/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Spacetime.SliceTransition
import Mathlib.Topology.LocallyConstant.Basic

/-! # Synchronizing a regular chart with an ambient flow box along a time interval -/
noncomputable section
open Set Filter Topology
namespace Bamler.MetricFlow
universe u
variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- An entire regular chart worldline has one constant spatial coordinate
in any other chart containing it throughout a connected time interval. The
existence of a lift at each time is enough. -/
theorem TransitionsTimeIndependent.chart_worldline_eq
    (hF : F.TransitionsTimeIndependent) (φ ψ : F.RegularChart) {a b : ℝ}
    (hφ : Icc a b ⊆ φ.openTimes) (hψ : Icc a b ⊆ ψ.openTimes)
    (p : φ.Carrier) (q : Icc a b → ψ.Carrier)
    (h : ∀ t : Icc a b, φ.toSpaceTime (p, ⟨t, (hφ t.2).1⟩) =
      ψ.toSpaceTime (q t, ⟨t, (hψ t.2).1⟩)) (s t : Icc a b) : q s = q t := by
  have hloc : IsLocallyConstant q := by
    apply (IsLocallyConstant.iff_eventually_eq q).mpr
    intro r
    obtain ⟨χ, U, hU, V, hV, hm⟩ := hF φ ψ p (q r) r (hφ r.2) (hψ r.2) (h r)
    have hI : (r : ℝ) ∈ I := φ.times_subset (hφ r.2).1
    have hp : p ∈ U := mem_of_mem_nhds hU
    have he (r : Icc a b) (hr : (r : ℝ) ∈ V) : q r = χ p :=
      congrArg Prod.fst (ψ.injective_toSpaceTime ((h r).symm.trans
        (hm p hp r (hφ r.2).1 (hψ r.2).1 hr)))
    have hc : Tendsto (fun s : Icc a b => (s : ℝ)) (𝓝 r) (𝓝[I] (r : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.tendsto r,
        Eventually.of_forall fun s => φ.times_subset (hφ s.2).1⟩
    filter_upwards [hc hV] with s hs
    exact (he s hs).trans (he r (mem_of_mem_nhdsWithin hI hV)).symm
  let : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact hloc.apply_eq_of_preconnectedSpace s t

end Bamler.MetricFlow
