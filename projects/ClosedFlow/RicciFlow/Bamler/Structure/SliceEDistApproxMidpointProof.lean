/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SpacetimeSliceFlowLiftSplit
import RicciFlow.Bamler.MetricFlow.RegularPartIntrinsicK

/-! # (d1-mid) The slice distance of a Ricci flow spacetime has approximate midpoints

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a), l.4802–4804; journal
Definition 9.2 (`sliceEDist`, the chain distance of chart slices). The node (d1-mid)
`SliceEDistApproxMidpointStatement` (`SpacetimeSliceFlowLiftSplit.lean`) is proved here.

*Proof.* `d_{g_t}(p, x)` is the infimum over chains `p = z₀, …, z_k = x` of the sums of the
one-chart distances `riemannianEDistOf (g'_t)`. Take a chain of length `< a + b`. Walk along it
to the first hop at which the partial sum reaches `a`; split that hop at an intermediate point of
its chart (`RicciFlow.Geometry.exists_riemannianEDistOf_lt_lt_of_lt_add`, the intermediate value
theorem along a `C¹` path of length `< α + β`). This is the spacetime analogue of
`Bamler.MetricFlow.exists_regularSliceEDist_lt_lt_of_lt_add`.

Main results:
* `exists_sliceEDist_lt_lt_of_lt_add` : `d_t(p, x) < α + β` gives `q` with `d_t(p, q) < α`,
  `d_t(q, x) < β` (`α, β > 0` in `[0, ∞]`);
* `sliceEDistApproxMidpoint` : (d1-mid);
* `spacetimeSliceFlowLift_of_local` : (d1) ⇐ (d1-loc);
* `nashRowLimitCurvatureRadiusFloor'_of_sliceLiftLocal_children` :
  B1-iii ⇐ (ii-a) + (d1-loc) + (B-iii).

Not used: `NashRowStarCoverStatement'`, B / B1 / B1-ii, `Lem_tdrrm` (g), constants of
`Box216BridgeTransport`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry RicciFlow.Geometry
open scoped Topology NNReal ENNReal Manifold

universe u uE
namespace RicciFlow.Bamler.Structure

section Split

variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime I 𝓜)

/-- **One chart hop splits at an intermediate point.** If the one-chart distance at time `t`
satisfies `d(p, x) < α + β` with `α, β > 0`, some `q` has `d_t(p, q) < α` and `d_t(q, x) < β`:
split the hop inside its chart by the intermediate point property of Riemannian distances. -/
theorem exists_sliceEDist_lt_lt_of_chartSliceEDist_lt {t : ℝ} {p x : 𝓜} {α β : ℝ≥0∞}
    (hα : 0 < α) (hβ : 0 < β) (h : 𝓢.chartSliceEDist t p x < α + β) :
    ∃ q, 𝓢.sliceEDist t p q < α ∧ 𝓢.sliceEDist t q x < β := by
  obtain ⟨φ, h₁⟩ := iInf_lt_iff.1 h
  obtain ⟨hφ, h₂⟩ := iInf_lt_iff.1 h₁
  obtain ⟨a, h₃⟩ := iInf_lt_iff.1 h₂
  obtain ⟨b, h₄⟩ := iInf_lt_iff.1 h₃
  obtain ⟨s, h₅⟩ := iInf_lt_iff.1 h₄
  obtain ⟨hs, h₆⟩ := iInf_lt_iff.1 h₅
  obtain ⟨ha, h₇⟩ := iInf_lt_iff.1 h₆
  obtain ⟨hb, hd⟩ := iInf_lt_iff.1 h₇
  subst ha hb
  obtain ⟨w, hw₁, hw₂⟩ :=
    RicciFlow.Geometry.exists_riemannianEDistOf_lt_lt_of_lt_add (φ.metric t) hα hβ hd
  exact ⟨φ (w, s), (𝓢.sliceEDist_le hφ a w s hs).trans_lt hw₁,
    (𝓢.sliceEDist_le hφ w b s hs).trans_lt hw₂⟩

/-- **A chain splits at an intermediate point.** If a chain from `p` to `x` at time `t` has
length `< α + β` with `α, β > 0`, some `q` has `d_t(p, q) < α` and `d_t(q, x) < β`: walk to the
first hop at which the partial sum reaches `α` and split that hop. -/
theorem exists_sliceEDist_lt_lt_of_chainEDist_lt (t : ℝ) (l : List 𝓜) :
    ∀ (p x : 𝓜) (α β : ℝ≥0∞), 0 < α → 0 < β → 𝓢.chainEDist t p l x < α + β →
      ∃ q, 𝓢.sliceEDist t p q < α ∧ 𝓢.sliceEDist t q x < β := by
  induction l with
  | nil => exact fun p x α β hα hβ h => exists_sliceEDist_lt_lt_of_chartSliceEDist_lt 𝓢 hα hβ h
  | cons z l ih =>
    intro p x α β hα hβ h
    rw [RicciFlowSpacetime.chainEDist] at h
    have hcr := ENNReal.add_ne_top.1 (ne_top_of_lt h)
    have hpz := 𝓢.sliceEDist_le_chartSliceEDist t p z
    have hzx : 𝓢.sliceEDist t z x ≤ 𝓢.chainEDist t z l x := iInf_le _ l
    by_cases hcα : 𝓢.chartSliceEDist t p z < α
    · have h' : 𝓢.chainEDist t z l x < α - 𝓢.chartSliceEDist t p z + β := by
        refine (ENNReal.add_lt_add_iff_left hcr.1).1 ?_
        rwa [← add_assoc, add_tsub_cancel_of_le hcα.le]
      obtain ⟨q, hq₁, hq₂⟩ := ih z x _ β (tsub_pos_of_lt hcα) hβ h'
      refine ⟨q, ?_, hq₂⟩
      calc 𝓢.sliceEDist t p q ≤ 𝓢.sliceEDist t p z + 𝓢.sliceEDist t z q :=
            𝓢.sliceEDist_triangle t p z q
        _ < 𝓢.chartSliceEDist t p z + (α - 𝓢.chartSliceEDist t p z) :=
            ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top hcr.1 hpz) hpz hq₁
        _ = α := add_tsub_cancel_of_le hcα.le
    · rw [not_lt] at hcα
      have hrβ : 𝓢.chainEDist t z l x < β :=
        (ENNReal.add_lt_add_iff_left hcr.1).1 (h.trans_le (add_le_add hcα le_rfl))
      have h' : 𝓢.chartSliceEDist t p z < α + (β - 𝓢.chainEDist t z l x) := by
        refine (ENNReal.add_lt_add_iff_right hcr.2).1 ?_
        rwa [add_assoc, tsub_add_cancel_of_le hrβ.le]
      obtain ⟨q, hq₁, hq₂⟩ :=
        exists_sliceEDist_lt_lt_of_chartSliceEDist_lt 𝓢 hα (tsub_pos_of_lt hrβ) h'
      refine ⟨q, hq₁, ?_⟩
      calc 𝓢.sliceEDist t q x ≤ 𝓢.sliceEDist t q z + 𝓢.sliceEDist t z x :=
            𝓢.sliceEDist_triangle t q z x
        _ < (β - 𝓢.chainEDist t z l x) + 𝓢.chainEDist t z l x :=
            ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top hcr.2 hzx) hq₂ hzx
        _ = β := tsub_add_cancel_of_le hrβ.le

/-- **Intermediate points for `d_{g_t}`** (journal Definition 9.2): if `d_{g_t}(p, x) < α + β`
with `α, β > 0` in `[0, ∞]`, some `q` has `d_{g_t}(p, q) < α` and `d_{g_t}(q, x) < β`. -/
theorem exists_sliceEDist_lt_lt_of_lt_add {t : ℝ} {p x : 𝓜} {α β : ℝ≥0∞} (hα : 0 < α)
    (hβ : 0 < β) (h : 𝓢.sliceEDist t p x < α + β) :
    ∃ q, 𝓢.sliceEDist t p q < α ∧ 𝓢.sliceEDist t q x < β := by
  obtain ⟨l, hl⟩ := iInf_lt_iff.1 h
  exact exists_sliceEDist_lt_lt_of_chainEDist_lt 𝓢 t l p x α β hα hβ hl

end Split

/-- **(d1-mid) The slice distance has approximate midpoints**: if `d_{g_t}(p, x) < a + b` with
`a, b > 0`, some `q` has `d_{g_t}(p, q) < a` and `d_{g_t}(q, x) < b`. -/
theorem sliceEDistApproxMidpoint : SliceEDistApproxMidpointStatement.{u} := by
  intro I 𝓜 _ 𝓢 t p x a b ha hb h
  rw [ENNReal.ofReal_add ha.le hb.le] at h
  exact exists_sliceEDist_lt_lt_of_lt_add 𝓢 (ENNReal.ofReal_pos.2 ha)
    (ENNReal.ofReal_pos.2 hb) h

/-- **(d1) ⇐ (d1-loc)**: `spacetimeSliceFlowLift_of_children` with (d1-mid) proved. -/
theorem spacetimeSliceFlowLift_of_local (hloc : SpacetimeSliceFlowLiftLocalStatement.{u}) :
    SpacetimeSliceFlowLiftStatement.{u} :=
  spacetimeSliceFlowLift_of_children hloc sliceEDistApproxMidpoint

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **B1-iii over (ii-a), (d1-loc), (B-iii)**:
`nashRowLimitCurvatureRadiusFloor'_of_sliceLiftSplit_children` with (d1-mid) proved. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_sliceLiftLocal_children
    (hA : RegularStarBoxSliceLiftNearStatement.{u})
    (hloc : SpacetimeSliceFlowLiftLocalStatement.{u})
    (hBiii : RegularStarBoxChainStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_sliceLiftSplit_children hA hloc sliceEDistApproxMidpoint
    hBiii

end RicciFlow.Bamler.Structure
