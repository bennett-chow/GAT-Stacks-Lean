/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.SliceTransition
import RicciFlow.Bamler.Spacetime.FlowBoxBasic

/-!
# Constancy of the dimension on slice balls of the regular part

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, remark after
Definition 9.11 (`dim x` is well defined) and Definition 9.2. Lane FB-0 of the flow-box plan
(scout S-FLOWBOX §7) toward the named hypothesis `UnscathedChartRealizationK`: the flow box over
`B(x, A)` is one regular chart, of one dimension, so every regular chart through a point of
`B(x, A)` must have the dimension of the charts through `x`.

## Main results

- `RegularChart.dim_eq_of_sliceEDist_lt_top`: in the Ricci flow spacetime `R` of the regular part
  (`regularPartSpacetime`), if `d_{g_t}(x, z) < ∞`, every regular chart through `x` and every
  regular chart through `z` have the same dimension. Induction along chains of atlas chart slices
  (`RicciFlowSpacetime.induction_of_sliceEDist_lt_top`), each step through the common atlas chart
  of the step and `RegularChart.dim_eq_of_toSpaceTime_eq` (local Myers–Steenrod).
- `RegularChart.dim_eq_of_mem_sliceBall`: the same for `z ∈ B(x, A)`.
-/

open Set Filter Topology
open RicciFlow.Geometry

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

/-- **Two regular charts through one point have the same dimension**, when the point is read at
possibly different chart times (they agree, as times of the same point). -/
theorem RegularChart.dim_eq_of_toSpaceTime_eq_of_mem (φ ψ : F.RegularChart) {a : φ.Carrier}
    {b : ψ.Carrier} {s s' : ℝ} (hs : s ∈ φ.times) (hs' : s' ∈ ψ.times)
    (h : φ.toSpaceTime (a, ⟨s, hs⟩) = ψ.toSpaceTime (b, ⟨s', hs'⟩)) : φ.dim = ψ.dim := by
  obtain rfl : s = s' := congrArg (fun w : F.SpaceTime => (w.time : ℝ)) h
  exact dim_eq_of_toSpaceTime_eq φ ψ hs hs' h

/-- **The dimension is constant on `{d_{g_t}(x, ·) < ∞}`** (lane FB-0). In the Ricci flow spacetime
`R` of the regular part, if `d_{g_t}(x, z) < ∞`, then every regular chart `φ` through `x` and every
regular chart `ψ` through `z` have `dim φ = dim ψ`. -/
theorem RegularChart.dim_eq_of_sliceEDist_lt_top (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    {t : ℝ} {x z : F.regularPart}
    (hxz : (F.regularPartSpacetime hI hIn hcompat).sliceEDist t x z < ⊤)
    (φ ψ : F.RegularChart) {a : φ.Carrier} {b : ψ.Carrier} {s s' : ℝ} (hs : s ∈ φ.times)
    (hs' : s' ∈ ψ.times) (ha : φ.toSpaceTime (a, ⟨s, hs⟩) = x)
    (hb : ψ.toSpaceTime (b, ⟨s', hs'⟩) = z) : φ.dim = ψ.dim := by
  refine (RicciFlowSpacetime.induction_of_sliceEDist_lt_top (p := fun u : F.regularPart =>
    ∀ (χ : F.RegularChart) (c : χ.Carrier) (r : ℝ) (hr : r ∈ χ.times),
      χ.toSpaceTime (c, ⟨r, hr⟩) = (u : F.SpaceTime) → χ.dim = φ.dim) ?_ ?_ hxz
    ψ b s' hs' hb).symm
  · rintro _ ⟨ω, rfl⟩ c d r - hu χ e q hq hχ
    exact (dim_eq_of_toSpaceTime_eq_of_mem χ ω hq r.2.1 hχ).trans (hu ω c r r.2.1 rfl)
  · intro χ c r hr hχ
    exact dim_eq_of_toSpaceTime_eq_of_mem χ φ hr hs (hχ.trans ha.symm)

/-- **The dimension is constant on slice balls** (lane FB-0, scout S-FLOWBOX §7(b)): if `z` lies in
the slice ball `B(x, A)` of the Ricci flow spacetime `R` of the regular part, every regular chart
through `x` and every regular chart through `z` have the same dimension. -/
theorem RegularChart.dim_eq_of_mem_sliceBall (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (hcompat : ∀ φ ψ : F.RegularChart, φ.toRegularPartChart.Compatible ψ.toRegularPartChart)
    {x z : F.regularPart} {A : ℝ}
    (hz : z ∈ (F.regularPartSpacetime hI hIn hcompat).sliceBall x A)
    (φ ψ : F.RegularChart) {a : φ.Carrier} {b : ψ.Carrier} {s s' : ℝ} (hs : s ∈ φ.times)
    (hs' : s' ∈ ψ.times) (ha : φ.toSpaceTime (a, ⟨s, hs⟩) = x)
    (hb : ψ.toSpaceTime (b, ⟨s', hs'⟩) = z) : φ.dim = ψ.dim :=
  dim_eq_of_sliceEDist_lt_top hI hIn hcompat (hz.2.trans ENNReal.ofReal_lt_top) φ ψ hs hs' ha hb

end Bamler.MetricFlow

end
