/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularParabolicBallSliceDepthProof

/-! # (d1) slice-ball flow lift over a local lift and approximate midpoints

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a), l.4802–4804
("bounded distortion of distances"). The node (d1) `SpacetimeSliceFlowLiftStatement`
(`RegularParabolicBallSliceDepthProof.lean`) is reduced to two children about an abstract Ricci
flow spacetime:

* (d1-loc) `SpacetimeSliceFlowLiftLocalStatement`: the same lift for radii `R ≤ δ`, with a
  uniform scale `δ > 0`, and with the sharper conclusion `v ∈ B(z, ρ₀ + κ R)`;
* (d1-mid) `SliceEDistApproxMidpointStatement`: the slice distance `d_{g_t}` has approximate
  midpoints (it is a length distance).

The glue `spacetimeSliceFlowLift_of_children` lifts a ball of radius `R ≤ n δ` by induction on `n`:
an approximate midpoint splits `d_t(y(t), x) < R` into `< R - δ` and `< δ`; the first piece lifts
by induction into `B(z, ρ₀ + κ (R - δ))`, the second by (d1-loc) from there.

Main results:
* `spacetimeSliceFlowLift_of_children` : (d1) ⇐ (d1-loc) + (d1-mid);
* `nashRowLimitCurvatureRadiusFloor'_of_sliceLiftSplit_children` :
  B1-iii ⇐ (ii-a) + (d1-loc) + (d1-mid) + (B-iii).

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

/-- **(d1-loc) Small slice balls near an unscathed centre lift along the flow.** Let `𝓢` be a
Ricci flow spacetime, `z ∈ 𝓜`, `s' > 0`, with `P(z; s')` unscathed and `sup_{P(z; s')} |Rm| ≤ s'⁻²`.
For `ρ < s'` and `κ > 1` there are `τ > 0` and `δ > 0` such that for every `t ∈ I` with
`|t - t(z)| ≤ τ`, every `y ∈ B(z, ρ₀)` and `0 < R ≤ δ` with `ρ₀ + κ R ≤ ρ`, every
`x ∈ B(y(t), R)` is `v(t)` for some `v ∈ B(z, ρ₀ + κ R)` surviving until `t`.

*Source.* Bamler III `Cl_rrm_conv_pt` (a), l.4802–4804; journal Definitions 9.2, 9.3, 9.6.

*Why true.* Fix `ρ < ρ' < s'` and `λ ∈ (1, κ)`. The set `K = cl B(z, ρ)` is compact and lies in
`B(z, ρ')` (unscathed; `d_{t(z)}` is upper semicontinuous in chart slices). By compactness `K` is
covered by finitely many flow boxes `φ_i(U_i × J)`, `J ∋ t(z)` a common time window, with
`φ_i(U_i × {t(z)}) ⊆ B(z, ρ')`; in a box the flow map is `φ_i(a, t(z)) ↦ φ_i(a, t)`. Take
`τ ≤ s'²` with `[t(z) - τ, t(z) + τ] ∩ I ⊆ J` and `exp(2 c(n) τ / s'²) ≤ λ` (`|Ric| ≤ c(n) |Rm|`,
`∂_s g' = -2 Ric`, `|Rm| ≤ s'⁻²` on the boxes, which lie in `P(z; s')`), so
`λ⁻¹ g'_{t(z)} ≤ g'_t ≤ λ g'_{t(z)}` on the boxes. Take `δ` below a Lebesgue number of the
cover at time `t` (uniform in `t` by the same compactness), so that a slice path of `g_t`-length
`< δ` from `y(t)` stays in one box. It pulls back to a path from `y` of `g_{t(z)}`-length
`< λ R`, ending at `v` with `v(t) = x` and `d_{t(z)}(z, v) < ρ₀ + λ R ≤ ρ₀ + κ R`.

*Size.* 250–350 lines (one-chart distortion under `|Rm| ≤ K`; uniform flow boxes over a compact
set, from `exists_flowBoxRep_chart`, `continuousOn_survivalPoint_prod`; small `d_t`-balls inside
one box). -/
def SpacetimeSliceFlowLiftLocalStatement : Prop :=
  ∀ {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime I 𝓜) (z : 𝓜)
    (s' : ℝ), 0 < s' → 𝓢.IsUnscathed z s' (s' ^ 2) (s' ^ 2) →
    𝓢.RmBoundedOn (𝓢.parabolicBall z s') (s' ^ 2)⁻¹ →
    ∀ ρ : ℝ, ρ < s' → ∀ κ : ℝ, 1 < κ → ∃ τ : ℝ, 0 < τ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ I, |t - 𝓢.time z| ≤ τ → ∀ ρ₀ R : ℝ, 0 < R → R ≤ δ → ρ₀ + κ * R ≤ ρ →
      ∀ y ∈ 𝓢.sliceBall z ρ₀, ∀ x ∈ 𝓢.sliceBall (𝓢.survivalPoint y t) R,
        ∃ v ∈ 𝓢.sliceBall z (ρ₀ + κ * R), t ∈ 𝓢.survivalTimes v ∧ 𝓢.survivalPoint v t = x

/-- **(d1-mid) The slice distance has approximate midpoints.** If `d_{g_t}(p, x) < a + b` with
`a, b > 0`, some `q` has `d_{g_t}(p, q) < a` and `d_{g_t}(q, x) < b`.

*Source.* Journal Definition 9.2 (`sliceEDist`, the chain distance of chart slices).

*Why true.* Take a chain `p = z₀, …, z_k = x` with `Σ d_i < a + b`, `d_i` one-chart distances
`riemannianEDistOf (g'_t)` (each `< ⊤`). Let `i` be the hop where the partial sum first reaches
`a·S/(a+b)`, `S = Σ d_i`. In its chart, `riemannianEDistOf` is an infimum of lengths of `C¹` paths;
a path of length `< d_i + ε` has a point splitting it at the required partial length (continuity
of the partial length, intermediate value theorem). Its image `q` satisfies both bounds.

*Size.* 120–200 lines (choice of the hop by `List` induction; splitting one `C¹` path by
`Manifold.riemannianEDist` and the affine reparametrisations of its two pieces). -/
def SliceEDistApproxMidpointStatement : Prop :=
  ∀ {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime I 𝓜) (t : ℝ)
    (p x : 𝓜) (a b : ℝ), 0 < a → 0 < b →
    𝓢.sliceEDist t p x < ENNReal.ofReal (a + b) →
    ∃ q, 𝓢.sliceEDist t p q < ENNReal.ofReal a ∧ 𝓢.sliceEDist t q x < ENNReal.ofReal b

/-- A point at finite slice distance from `p` at time `t` lies in the slice of `p`. -/
theorem time_eq_of_sliceEDist_lt {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
    (𝓢 : RicciFlowSpacetime I 𝓜) {t : ℝ} {p q : 𝓜} {r : ℝ≥0∞}
    (h : 𝓢.sliceEDist t p q < r) : 𝓢.time q = t := by
  by_contra hne
  have htop := 𝓢.sliceEDist_eq_top_of_time_ne hne p
  rw [𝓢.sliceEDist_comm] at htop
  rw [htop] at h
  exact (not_lt.2 le_top) h

/-- **(d1) ⇐ (d1-loc) + (d1-mid).** With `τ, δ` from (d1-loc), a ball of radius `R ≤ n δ` lifts
by induction on `n`: for `R > δ`, an approximate midpoint `q` has `d_t(y(t), q) < R - δ` and
`d_t(q, x) < δ`; by induction `q = v₁(t)` with `v₁ ∈ B(z, ρ₀ + κ (R - δ))`, and (d1-loc) at `v₁`
gives `x = v(t)` with `v ∈ B(z, ρ₀ + κ R) ⊆ B(z, ρ)`. -/
theorem spacetimeSliceFlowLift_of_children (hloc : SpacetimeSliceFlowLiftLocalStatement.{u})
    (hmid : SliceEDistApproxMidpointStatement.{u}) : SpacetimeSliceFlowLiftStatement.{u} := by
  intro I 𝓜 _ 𝓢 z s' hs' hU hRm ρ hρ κ hκ
  obtain ⟨τ, hτ, δ, hδ, hstep⟩ := hloc 𝓢 z s' hs' hU hRm ρ hρ κ hκ
  refine ⟨τ, hτ, fun t ht htz => ?_⟩
  have key : ∀ n : ℕ, ∀ ρ₀ R : ℝ, 0 < R → R ≤ n * δ → ρ₀ + κ * R ≤ ρ →
      ∀ y ∈ 𝓢.sliceBall z ρ₀, ∀ x ∈ 𝓢.sliceBall (𝓢.survivalPoint y t) R,
        ∃ v ∈ 𝓢.sliceBall z (ρ₀ + κ * R), t ∈ 𝓢.survivalTimes v ∧
          𝓢.survivalPoint v t = x := by
    intro n
    induction n with
    | zero =>
      intro ρ₀ R hR hRn
      simp only [Nat.cast_zero, zero_mul] at hRn
      linarith
    | succ n ih =>
      intro ρ₀ R hR hRn hρ₀ y hy x hx
      by_cases hRδ : R ≤ δ
      · exact hstep t ht htz ρ₀ R hR hRδ hρ₀ y hy x hx
      replace hRδ := not_le.1 hRδ
      obtain ⟨hxt, hxd⟩ := hx
      have hsplit : 𝓢.sliceEDist (𝓢.time (𝓢.survivalPoint y t)) (𝓢.survivalPoint y t) x <
          ENNReal.ofReal ((R - δ) + δ) := by
        rwa [sub_add_cancel]
      obtain ⟨q, hq1, hq2⟩ := hmid 𝓢 _ _ _ (R - δ) δ (by linarith) hδ hsplit
      have hqt := time_eq_of_sliceEDist_lt 𝓢 hq1
      have hRn' : R - δ ≤ n * δ := by push_cast at hRn; linarith
      have hκR : ρ₀ + κ * (R - δ) ≤ ρ := by nlinarith
      obtain ⟨v₁, hv₁, -, hv₁q⟩ :=
        ih ρ₀ (R - δ) (by linarith) hRn' hκR y hy q ⟨hqt, hq1⟩
      have hx' : x ∈ 𝓢.sliceBall (𝓢.survivalPoint v₁ t) δ := by
        rw [hv₁q]
        exact ⟨hxt.trans hqt.symm, by rw [hqt]; exact hq2⟩
      have hsum : ρ₀ + κ * (R - δ) + κ * δ = ρ₀ + κ * R := by ring
      obtain ⟨v, hv, hvt, hvx⟩ :=
        hstep t ht htz (ρ₀ + κ * (R - δ)) δ hδ le_rfl (by rw [hsum]; exact hρ₀) v₁ hv₁ x hx'
      rw [hsum] at hv
      exact ⟨v, hv, hvt, hvx⟩
  intro ρ₀ R hR hρ₀ y hy x hx
  obtain ⟨n, hn⟩ := exists_nat_ge (R / δ)
  have hRn : R ≤ n * δ := by rwa [div_le_iff₀ hδ] at hn
  obtain ⟨v, hv, hvt, hvx⟩ := key n ρ₀ R hR hRn hρ₀ y hy x hx
  exact ⟨v, ⟨hv.1, hv.2.trans_le (ENNReal.ofReal_le_ofReal hρ₀)⟩, hvt, hvx⟩

/-- **(B) over (ii-a), (d1-loc), (d1-mid), (B-iii)**. -/
theorem regularStarBoxLifting_of_sliceLiftSplit_children
    (hA : RegularStarBoxSliceLiftNearStatement.{u})
    (hloc : SpacetimeSliceFlowLiftLocalStatement.{u})
    (hmid : SliceEDistApproxMidpointStatement.{u})
    (hBiii : RegularStarBoxChainStatement.{u}) : RegularStarBoxLiftingStatement.{u} :=
  regularStarBoxLifting_of_sliceLift_children hA (spacetimeSliceFlowLift_of_children hloc hmid)
    hBiii

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **B1-iii over (ii-a), (d1-loc), (d1-mid), (B-iii)**. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_sliceLiftSplit_children
    (hA : RegularStarBoxSliceLiftNearStatement.{u})
    (hloc : SpacetimeSliceFlowLiftLocalStatement.{u})
    (hmid : SliceEDistApproxMidpointStatement.{u})
    (hBiii : RegularStarBoxChainStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_sliceLift_children hA
    (spacetimeSliceFlowLift_of_children hloc hmid) hBiii

end RicciFlow.Bamler.Structure
