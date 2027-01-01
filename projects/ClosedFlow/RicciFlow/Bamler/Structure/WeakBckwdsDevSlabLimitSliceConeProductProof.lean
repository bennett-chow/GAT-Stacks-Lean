/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Pair
import RicciFlow.Bamler.MetricFlow.RegularPart

/-! # (S-a2) the slice cone product of the slab limit: truth check and the density step (J571)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`.

**Truth check of (S-a2)** `WeakBckwdsDevSlabLimitSliceConeProductStatement`
(`WeakBckwdsDevSlabLimitConePolarChartProof.lean`): true as a statement about `𝔽`-limits of
smooth flows (by the end of Bamler III the limit is the static `ℝⁿ`, `θ = 2π`), but not
provable on the non-circular route. Its slice-level content needs the structure theory at
`Δ ≥ 3` or `Δ ≥ 4`, which is downstream of the spine boxes that hDevWA gates:

* Thm 15.80 (`Thm_limit_from_almost_cone`, l.5742–5770) at `k = n - Δ = n - 2` gives only the
  regular part `ℛ = (M'∞ × ℝⁿ⁻²) × ℝ₋`, `{q∞ > 0} ⊆ M'∞` a cone over a compact link `N` with
  `vol N = 2π e^{W∞}`. `N` need not be connected; the paper's proof of `Lem_weak_bckwds_pseudo`
  works with a component (l.7207). The slice clause "the time-slices of `𝒳` are isometric to
  `X'∞ × ℝᵏ`, `X'∞` the metric completion of `M'∞`" (l.5767) needs `Δ ≥ 4`.
* `Thm_SS_dimension_bound_limit` (l.4986–5000): `ν(𝒮_t) = 0` at every `t ≠ 0` needs `Δ ≥ 3`
  (only almost every `t` for `Δ = 1, 2`); `d_t|_{ℛ_t}` equal to the length metric of `g_t` needs
  `Δ ≥ 4`.
* Where `Lem_weak_bckwds_pseudo` is used, Assumption 15.x is verified only for `Δ = 1, 2`
  (l.7150).

(S-a2) asks, at every `s ∈ [-131, -1]`, for one angle `θ` and a map `Ψ` onto `𝒳_s` with
`d_s = conePolarDist θ`. This needs a connected link, `ν(𝒮_s) = 0` at that `s`, and
`d_s = d_{g_s}` on `ℛ_s`. None of these follows from the `Δ = 2` theory.

**The `(c)` finding.** `IsLimitRowSlabLimit` and the structures do supply part of
"`𝒳_s` is the completion of `ℛ_s`": every slice is complete (`MetricFlow.complete`), the
distinguished conjugate flow has full support at every time (`MetricFlowPair.fullSupport`),
and `Rl.times = Iic 0`. They do not supply `ν_s(𝒮_s) = 0` at a given `s`, nor
`d_s|_{ℛ_s} = d_{g_s}`. The reduction from `ν_s(𝒮_s) = 0` to density of `ℛ_s` is proved
here (`MetricFlowPair.dense_regularSlice_of_null_singularSlice`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
universe u

namespace Bamler.MetricFlowPair

/-- **Density of the regular slice from full support.** If the singular points of the slice
`𝒳_s` of a metric flow pair are `ν_s`-null, then the regular points of `𝒳_s` are dense
(`MetricFlowPair.fullSupport`: `supp ν_s = 𝒳_s`). -/
theorem dense_regularSlice_of_null_singularSlice {I : Set ℝ} (P : MetricFlowPair.{u} I)
    (s : P.times)
    (hnull : (P.conjugate.probability s : Measure (P.flow.Slice s))
      {x | (⟨s, x⟩ : P.flow.SpaceTime) ∉ P.flow.regularPart} = 0) :
    Dense {x : P.flow.Slice s | (⟨s, x⟩ : P.flow.SpaceTime) ∈ P.flow.regularPart} := by
  set A := {x : P.flow.Slice s | (⟨s, x⟩ : P.flow.SpaceTime) ∈ P.flow.regularPart}
  have h0 : (P.conjugate.probability s : Measure (P.flow.Slice s)) (closure A)ᶜ = 0 :=
    measure_mono_null (fun x hx hxA => hx (subset_closure hxA)) hnull
  have hsub := Measure.subset_compl_support_of_isOpen isClosed_closure.isOpen_compl h0
  rw [P.fullSupport s, compl_univ, subset_empty_iff, compl_empty_iff] at hsub
  exact dense_iff_closure_eq.mpr hsub

end Bamler.MetricFlowPair
