/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.Basic

/-! # Child (P) of the glue centre of mass: a smooth partition of unity on `ℛ*`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: the gluing of the row charts into one
map by a centre of mass (proof of Theorem 9.21 in Bamler II, applied on the regular part)
uses a partition of unity on an open set `S` of a Ricci flow spacetime, subordinate to the
domains `W β` of the local atlas. The weights are evaluated in an arbitrary chart, so each
weight must be smooth when read through *every* atlas chart, at every chart point lying in
`S` (smooth up to the boundary of the chart's time interval, as in
`IsSmoothWithGradientTimeBounds`).

Support and local finiteness are relative to `S`: the closure in `S` of the support of `λ β`
lies in `W β`. The closure in the ambient spacetime may not: for `𝓜 = ℝ`, `S = W = (0, 1)`,
the weight is `1` on `S`, so its ambient closed support contains `0`. Shapes agreed between
Lanes A and C on 2026-11-29 (owner A); this file only states the child.
-/

set_option autoImplicit false
open Set Filter
open scoped Manifold Topology ContDiff
universe u
namespace RicciFlow.Bamler.Structure
open RicciFlow.Geometry

/-- **Child (P): a smooth partition of unity on an open subset of a Ricci flow spacetime,
subordinate to a countable open cover.** For a second countable Hausdorff open set `S` of
the spacetime `𝓢` and a countable family of open `W β ⊆ S` covering `S`, there are weights
`λ β ≥ 0` such that the closure in `S` of `{λ β ≠ 0} ∩ S` lies in `W β`, the supports are
locally finite on `S`, `∑ᶠ β, λ β = 1` on `S`, and each `λ β` is smooth near every chart
point of every atlas chart that maps into `S`. -/
def RegularPartPartitionOfUnityStatement : Prop :=
  ∀ {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime I 𝓜)
    (S : Set 𝓜), IsOpen S → SecondCountableTopology S → T2Space S →
    ∀ {ι : Type} [Countable ι] (W : ι → Set 𝓜), (∀ β, IsOpen (W β)) → (∀ β, W β ⊆ S) →
      S ⊆ ⋃ β, W β →
      ∃ wt : ι → 𝓜 → ℝ,
        (∀ β x, 0 ≤ wt β x) ∧
        (∀ β, closure {x : S | wt β x ≠ 0} ⊆ Subtype.val ⁻¹' W β) ∧
        LocallyFinite (fun β => {x : S | wt β x ≠ 0}) ∧
        (∀ x ∈ S, ∑ᶠ β, wt β x = 1) ∧
        ∀ β, ∀ φ ∈ 𝓢.atlas, ∀ p : φ.Carrier × φ.times, φ.toFun p ∈ S →
          ∃ w : φ.Carrier × ℝ → ℝ, ∃ V ∈ 𝓝 (p.1, (p.2 : ℝ)),
            ContMDiffOn ((𝓡 φ.dim).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ w V ∧
            ∀ q : φ.Carrier × φ.times, (q.1, (q.2 : ℝ)) ∈ V → w (q.1, q.2) = wt β (φ.toFun q)

end RicciFlow.Bamler.Structure
