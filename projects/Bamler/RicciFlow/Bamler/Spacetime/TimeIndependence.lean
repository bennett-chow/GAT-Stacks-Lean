/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Spacetime.SliceTransition
import RicciFlow.Bamler.MetricFlow.ForwardHeat
import RicciFlow.Analysis.Calculus.RightConstancy
import RicciFlow.Analysis.Heat.InitialRegularity
import RicciFlow.Geometry.Operator.Laplacian.LocalIsometry
import RicciFlow.Geometry.Manifold.CoordinateBump

/-!
# Time independence of slice transitions (Claim 9.12.1), modulo two named inputs

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, proof of
journal Theorem 9.12, Claim 9.12.1, last step: the slice transitions `χ_t = ψ_t⁻¹ ∘ φ_t` of two
regular charts do not depend on `t`.

## Main results

- `transitionsTimeIndependent_of_localInitialRegularity`: `F.TransitionsTimeIndependent` holds
  for every metric flow `F` (any set of times `I`), given
  - `RicciFlow.Analysis.Heat.LocalInitialRegularity`: the **named analytic statement**, local
    parabolic regularity of the heat equation of a smooth family of metrics up to the initial
    time (proved since IC-31: `RicciFlow.Analysis.Heat.localInitialRegularity`, module
    `InitialRegularityDischarge`); and
  - `InitialDataAttainment F`: bounded heat flows of `F` starting at a time `t₀` of a regular
    chart `ψ`, whose initial function is continuous at `ψ_{t₀}(z)`, pull back by `ψ` to
    functions jointly continuous at `(t₀, z)`. This is the "continuity on the entire domain"
    of Bamler's proof (input 3 of R-MS's assessment); see "Fidelity" below.
- `regularPartSpacetimeOfLocalInitialRegularity`: hence journal Theorem 9.12(a) (without second
  countability, which `RicciFlowSpacetime` does not encode) under the same two hypotheses.

The versions with `LocalInitialRegularity` discharged, so modulo `InitialDataAttainment F` only,
are `InitialDataAttainment.transitionsTimeIndependent` and
`InitialDataAttainment.regularPartSpacetime` (module `RegularPartUnconditional`); for
`H`-concentrated flows, which attain their initial data, see
`IsHConcentrated.transitionsTimeIndependent` and `IsHConcentrated.regularPartSpacetime` there.
- `RegularChart.exists_toSpaceTime_eq_right`: the one-sided core: if `φ(x, t₀) = ψ(z, t₀)` then
  `φ(x, s) = ψ(z, s)` for all `s ∈ [t₀, t₀ + δ)` in both chart intervals.

## Route

Fix `φ(x, t₀) = ψ(z, t₀)`, `n = dim ψ > 0` (dimension `0` is handled by discreteness).
1. (input 6) `exists_coordinate_bumps`: `ũ_1, …, ũ_n ∈ C^∞_c(M'_ψ)`, equal near `z` to the
   coordinates of the extended chart `e` at `z`.
2. (input 1) The data `ũ_i ∘ ψ_{t₀}⁻¹`, extended by `0` (`RegularChart.sliceData`), are bounded
   and Borel on `X_{t₀}`, and continuous on the open set `ψ_{t₀}(M'_ψ)` (`ψ_{t₀}` is an open map
   at a left-accumulation time; every time of a positive-dimensional chart is one). Their heat
   flows `u_i` (`heatFlowOfInitial`) over `I'_ψ ∩ [t₀, ∞)` pull back to `W_i = u_i ∘ ψ` and
   `V_i = u_i ∘ φ`.
3. (input 2) Definition 9.11 (4): `W_i`, `V_i` are classical solutions on compact subintervals
   after `t₀`. (input 3) `InitialDataAttainment`: `W_i` is continuous at time `t₀`.
4. (input 4) `LocalInitialRegularity` for `ψ`'s Ricci flow: (C1) and (C2) of
   `HeatInitialRegularity` near `z`. Since `W_i(t₀) = ũ_i`, `D_i(t₀, e z)` is the `i`-th
   coordinate functional, so (C1) and `RicciFlow.Analysis.norm_sub_le_two_mul_norm_sum` give
   `‖e a - e z‖ ≤ 2 ‖(W_i(s, a) - W_i(s, z))_i‖` for `s ∈ [t₀, t₀ + μ)` and `a` near `z`.
5. (input 7) Let `γ(s) = χ_s(x)` (continuous, `γ(t₀) = z`), and
   `G(s) = (V_i(s, x) - W_i(s, z))_i = (W_i(s, γ s) - W_i(s, z))_i`. (input 5) For `s > t₀`,
   `∂_s V_i(s, x) = Δ_{g_φ}(V_i)(x) = Δ_{g_ψ}(W_i)(γ s) = ∂_s W_i(s, γ s)`
   (`laplacianAt_leviCivitaFamily_comp`, `χ_s` a local isometry), so by (C2)
   `‖G'(s)‖ ≤ K ‖e(γ s) - e z‖ ≤ 2K ‖G(s)‖`. `G` is continuous at `t₀` with `G(t₀) = 0`;
   Grönwall without a derivative at `t₀` (`eq_zero_of_norm_hasDerivAt_le_mul_norm`) gives `G = 0`,
   hence `γ(s) = z`. No time derivative of `χ_s` is used: Bamler's computation of
   `∂_t (u_{2,t} ∘ χ_t)` presupposes it.
6. (input 8) `eq_of_forall_right_locally_const`: right-local constancy of the continuous curve
   `s ↦ χ_s(a)` at every time of an interval neighbourhood gives constancy on both sides.

## Fidelity

- Bamler justifies the continuity of `u ∘ φ_i` at the initial time `t̃` by Proposition 3.40(f) and
  Definition 9.11 (2). Proposition 3.40(f) concerns heat flows over **left-open** intervals and
  says nothing at `t̃`; the natural topology at `ψ(z, t̃)` only sees conjugate heat kernels at
  times before `t̃`. We did not find a derivation from (2)–(5) alone, so this input is the
  explicit hypothesis `InitialDataAttainment`. It is an added hypothesis, not a K: it fails for
  the ghost-sheet flow (scout S-TI3, verified by V-TI3), because by
  `mem_sliceSupport_of_initialDataAttainment` it puts every regular point in `sliceSupport`, and
  that flow has regular points outside it. In the dimension-0 form of that flow (scout S-GS)
  every transition is still time-independent, so the example refutes the printed step, not the
  conclusion; Claim 9.12.1 stays a paper gap for general flows. Lean certificate (module
  `GhostTwoPoint`, lane P-GS): `not_initialDataAttainment_ghostTwoPoint` for the explicit flow
  `ghostTwoPoint`, `ghostTwoPoint_not_continuousWithinAt_pullback_sliceData` for the printed
  datum `ũ ≡ 1`, and on the conclusion side `transitionsTimeIndependent_ghostTwoPoint` and
  `ghostTwoPointRegularPartSpacetime`. Conversely, the continuity
  property does not by itself force time independence: it holds for the translated map of
  R-MS's assessment, whose transition is time-dependent. (That map fails Definition 9.11 (4), so
  it is not a regular chart and `InitialDataAttainment`, which quantifies over regular charts,
  does not apply to it; time independence needs (4) together with input 4.)
- Bamler's `∂_t (u_{2,t} ∘ χ_t) = …` differentiates `χ_t` in `t`, which is not known to be
  differentiable; the Grönwall step above avoids it.
-/

open Set Filter Topology Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature RicciFlow.Geometry
open DifferentialGeometry.Analysis.Parabolic (IsHeatOn)
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.MetricFlow

universe u

variable {I : Set ℝ} {F : MetricFlow.{u} I}

namespace RegularChart

/-- The part `I' ∩ [t₀, ∞)` of a chart interval lies in `I`. -/
theorem times_inter_Ici_subset (ψ : F.RegularChart) (t₀ : ℝ) : ψ.times ∩ Ici t₀ ⊆ I :=
  fun _ h => ψ.times_subset h.1

/-- **The pullback `(s, a) ↦ u_s(ψ_s(a))`** of a heat flow `u` over `J ⊆ I` by a regular chart
`ψ`, extended by `0` at times outside `J ∩ I'`. -/
def pullback (ψ : F.RegularChart) {J : Set ℝ} (hJ : J ⊆ I) (u : (F.restrict hJ).HeatFlow)
    (s : ℝ) (a : ψ.Carrier) : ℝ :=
  haveI := Classical.propDecidable (s ∈ J ∧ s ∈ ψ.times)
  if h : s ∈ J ∧ s ∈ ψ.times then u.value ⟨s, h.1⟩ (ψ.slice ⟨s, h.2⟩ a) else 0

theorem pullback_of_mem (ψ : F.RegularChart) {J : Set ℝ} (hJ : J ⊆ I)
    (u : (F.restrict hJ).HeatFlow) {s : ℝ} (hs : s ∈ J) (hs' : s ∈ ψ.times) (a : ψ.Carrier) :
    ψ.pullback hJ u s a = u.value ⟨s, hs⟩ (ψ.slice ⟨s, hs'⟩ a) := by
  rw [pullback, dite_eq_left ⟨hs, hs'⟩]

/-- Equal space-time images at a common time have equal slice points. -/
theorem slice_eq_of_toSpaceTime_eq (φ ψ : F.RegularChart) {s : ℝ} (hsφ : s ∈ φ.times)
    (hsψ : s ∈ ψ.times) {a : φ.Carrier} {b : ψ.Carrier}
    (h : φ.toSpaceTime (a, ⟨s, hsφ⟩) = ψ.toSpaceTime (b, ⟨s, hsψ⟩)) :
    φ.slice ⟨s, hsφ⟩ a = ψ.slice ⟨s, hsψ⟩ b := by
  simp only [toSpaceTime, SpaceTime.mk.injEq, heq_eq_eq, true_and] at h
  exact h

/-- **Slice maps are open at left-accumulation times**: `ψ_t` maps open sets of `M'` to open
sets of `(X_t, d_t)` (Definition 9.11 (2) and the continuity of `X_t → X`, journal
Proposition 3.34(b)). -/
theorem isOpenMap_slice (ψ : F.RegularChart) {t : ℝ} (ht : t ∈ ψ.times)
    (hacc : IsLeftAccumulationTime I t) : IsOpenMap (ψ.slice ⟨t, ht⟩) := by
  intro U hU
  have hopen : IsOpen (ψ.toSpaceTime '' (U ×ˢ univ)) :=
    ψ.isOpenEmbedding_toSpaceTime.isOpenMap _ (hU.prod isOpen_univ)
  have hpre : (ψ.slice ⟨t, ht⟩ '' U : Set (F.Slice ⟨t, ψ.times_subset ht⟩)) =
      (fun y : F.Slice ⟨t, ψ.times_subset ht⟩ => (⟨_, y⟩ : F.SpaceTime)) ⁻¹'
        (ψ.toSpaceTime '' (U ×ˢ univ)) := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(a, ⟨t, ht⟩), ⟨ha, trivial⟩, rfl⟩
    · rintro ⟨⟨a, s'⟩, ⟨ha, -⟩, h⟩
      obtain ⟨rfl, hy⟩ := ψ.eq_slice_of_toSpaceTime_eq (t := ⟨t, ht⟩) h
      exact ⟨a, ha, hy⟩
  rw [hpre]
  exact hopen.preimage (F.continuous_sliceInclusion ⟨t, ψ.times_subset ht⟩ hacc)

/-- **Every time of a nonempty positive-dimensional chart is a left-accumulation time of `I`.**
At other times points are isolated in the natural topology (journal remark after
Definition 3.32), which is incompatible with Definition 9.11 (2) when `dim > 0`. -/
theorem isLeftAccumulationTime_of_dim_ne_zero (ψ : F.RegularChart) (hdim : ψ.dim ≠ 0)
    {t : ℝ} (ht : t ∈ ψ.times) (a : ψ.Carrier) : IsLeftAccumulationTime I t := by
  by_contra hacc
  have hsing := F.isOpen_singleton_of_not_leftAccumulation (ψ.toSpaceTime (a, ⟨t, ht⟩)) hacc
  have h1 := hsing.preimage (ψ.isOpenEmbedding_toSpaceTime.continuous.comp
    (Continuous.prodMk_left (⟨t, ht⟩ : ψ.times)))
  have h2 : (fun b : ψ.Carrier => ψ.toSpaceTime (b, ⟨t, ht⟩)) ⁻¹'
      {ψ.toSpaceTime (a, ⟨t, ht⟩)} = {a} := by
    ext b
    simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun h => congrArg Prod.fst (ψ.injective_toSpaceTime h), fun h => h ▸ rfl⟩
  change IsOpen ((fun b : ψ.Carrier => ψ.toSpaceTime (b, ⟨t, ht⟩)) ⁻¹'
    {ψ.toSpaceTime (a, ⟨t, ht⟩)}) at h1
  rw [h2] at h1
  exact not_isOpen_singleton_of_ne_zero hdim a h1

/-- **Transport of a chart function to a slice**: `ũ ∘ ψ_t⁻¹` on `ψ_t(M')`, extended by `0`. -/
def sliceData (ψ : F.RegularChart) {t : ℝ} (ht : t ∈ ψ.times) (f : ψ.Carrier → ℝ)
    (q : F.Slice ⟨t, ψ.times_subset ht⟩) : ℝ :=
  haveI := Classical.propDecidable (q ∈ range (ψ.slice ⟨t, ht⟩))
  if hq : q ∈ range (ψ.slice ⟨t, ht⟩) then f hq.choose else 0

theorem sliceData_slice (ψ : F.RegularChart) {t : ℝ} (ht : t ∈ ψ.times) (f : ψ.Carrier → ℝ)
    (a : ψ.Carrier) : ψ.sliceData ht f (ψ.slice ⟨t, ht⟩ a) = f a := by
  have hq : ψ.slice ⟨t, ht⟩ a ∈ range (ψ.slice ⟨t, ht⟩) := ⟨a, rfl⟩
  rw [sliceData, dite_eq_left hq, ψ.injective_slice _ hq.choose_spec]

/-- The transported function is continuous at every point of the chart slice. -/
theorem continuousAt_sliceData (ψ : F.RegularChart) {t : ℝ} (ht : t ∈ ψ.times)
    (hacc : IsLeftAccumulationTime I t) {f : ψ.Carrier → ℝ} (hf : Continuous f)
    (a : ψ.Carrier) : ContinuousAt (ψ.sliceData ht f) (ψ.slice ⟨t, ht⟩ a) := by
  intro W hW
  rw [sliceData_slice] at hW
  obtain ⟨V, hVsub, hVo, haV⟩ := mem_nhds_iff.1 (hf.continuousAt.preimage_mem_nhds hW)
  refine Filter.mem_map.2 (mem_of_superset
    ((ψ.isOpenMap_slice ht hacc V hVo).mem_nhds ⟨a, haV, rfl⟩) ?_)
  rintro _ ⟨b, hb, rfl⟩
  simp only [mem_preimage, sliceData_slice]
  exact hVsub hb

/-- The transported function is Borel. -/
theorem measurable_sliceData (ψ : F.RegularChart) {t : ℝ} (ht : t ∈ ψ.times)
    (hacc : IsLeftAccumulationTime I t) {f : ψ.Carrier → ℝ} (hf : Continuous f) :
    Measurable (ψ.sliceData ht f) := by
  classical
  set O := range (ψ.slice ⟨t, ht⟩) with hO
  have hOo : IsOpen O := (ψ.isOpenMap_slice ht hacc).isOpen_range
  have hcont : ContinuousOn (ψ.sliceData ht f) O := by
    rintro _ ⟨a, rfl⟩
    exact (ψ.continuousAt_sliceData ht hacc hf a).continuousWithinAt
  have heq : O.piecewise (ψ.sliceData ht f) (fun _ => 0) = ψ.sliceData ht f := by
    funext q
    by_cases hq : q ∈ O
    · rw [piecewise_eq_of_mem _ _ _ hq]
    · rw [piecewise_eq_of_notMem _ _ _ hq, sliceData, dite_eq_right hq]
  rw [← heq]
  exact hcont.measurable_piecewise continuousOn_const hOo.measurableSet

/-- The transported function has the same bound as `f`. -/
theorem norm_sliceData_le (ψ : F.RegularChart) {t : ℝ} (ht : t ∈ ψ.times) {f : ψ.Carrier → ℝ}
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ a, ‖f a‖ ≤ C) (q : F.Slice ⟨t, ψ.times_subset ht⟩) :
    ‖ψ.sliceData ht f q‖ ≤ C := by
  unfold sliceData
  split_ifs
  · exact hC _
  · simpa using hC0

/-- **The transition curve** `γ(s) = χ_s(x) = ψ_s⁻¹(φ_s(x))` through `φ(x, t₀) = ψ(z, t₀)`:
`γ(t₀) = z`, `γ` is continuous at `t₀` within `I'_φ`, and `φ(x, s) = ψ(γ(s), s)` for `s` near `t₀`
in both chart intervals. -/
theorem exists_transitionCurve (φ ψ : F.RegularChart) {t₀ : ℝ} (h0φ : t₀ ∈ φ.times)
    (h0ψ : t₀ ∈ ψ.times) {x : φ.Carrier} {z : ψ.Carrier}
    (hxz : φ.toSpaceTime (x, ⟨t₀, h0φ⟩) = ψ.toSpaceTime (z, ⟨t₀, h0ψ⟩)) :
    ∃ γ : ℝ → ψ.Carrier, γ t₀ = z ∧ Tendsto γ (𝓝[φ.times] t₀) (𝓝 z) ∧ ∃ η > 0,
      ∀ (s : ℝ) (hsφ : s ∈ φ.times) (hsψ : s ∈ ψ.times), |s - t₀| < η →
        φ.toSpaceTime (x, ⟨s, hsφ⟩) = ψ.toSpaceTime (γ s, ⟨s, hsψ⟩) := by
  classical
  have : Nonempty (ψ.Carrier × ψ.times) := ⟨(z, ⟨t₀, h0ψ⟩)⟩
  have hψe := ψ.isOpenEmbedding_toSpaceTime
  set e := hψe.toOpenPartialHomeomorph ψ.toSpaceTime with he
  have htarget : e.target = range ψ.toSpaceTime := hψe.toOpenPartialHomeomorph_target
  set c : φ.times → F.SpaceTime := fun s => φ.toSpaceTime (x, s) with hcdef
  have hcc : Continuous c :=
    φ.isOpenEmbedding_toSpaceTime.continuous.comp (Continuous.prodMk_right x)
  set γ : ℝ → ψ.Carrier := fun s => if hs : s ∈ φ.times then (e.symm (c ⟨s, hs⟩)).1 else z
    with hγdef
  have hγs : ∀ s (hs : s ∈ φ.times), γ s = (e.symm (c ⟨s, hs⟩)).1 := fun s hs => by
    rw [hγdef]
    exact dite_eq_left hs
  have hc0 : c ⟨t₀, h0φ⟩ = ψ.toSpaceTime (z, ⟨t₀, h0ψ⟩) := hxz
  have hc0t : c ⟨t₀, h0φ⟩ ∈ e.target := by rw [htarget, hc0]; exact ⟨_, rfl⟩
  have hγ0 : γ t₀ = z := by
    rw [hγs t₀ h0φ, hc0, hψe.toOpenPartialHomeomorph_left_inv]
  refine ⟨γ, hγ0, ?_, ?_⟩
  · rw [tendsto_nhdsWithin_iff_subtype h0φ]
    change Tendsto (fun s : φ.times => γ s) _ _
    have hres : (fun s : φ.times => γ s) = fun s : φ.times => (e.symm (c s)).1 := by
      funext s
      exact hγs s s.2
    have hcont : ContinuousAt (fun s : φ.times => (e.symm (c s)).1) ⟨t₀, h0φ⟩ :=
      continuous_fst.continuousAt.comp ((e.continuousAt_symm hc0t).comp hcc.continuousAt)
    rw [hres]
    have h := hcont.tendsto
    rwa [show (e.symm (c ⟨t₀, h0φ⟩)).1 = z from (hγs t₀ h0φ).symm.trans hγ0] at h
  · have hopen : IsOpen (c ⁻¹' e.target) := e.open_target.preimage hcc
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hopen ⟨t₀, h0φ⟩ hc0t
    refine ⟨η, hη, fun s hsφ hsψ hs => ?_⟩
    have hmem : c ⟨s, hsφ⟩ ∈ e.target := hball (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      exact hs)
    have hright : ψ.toSpaceTime (e.symm (c ⟨s, hsφ⟩)) = c ⟨s, hsφ⟩ :=
      hψe.toOpenPartialHomeomorph_right_inv _ (htarget ▸ hmem)
    have htime : (e.symm (c ⟨s, hsφ⟩)).2 = ⟨s, hsψ⟩ :=
      Subtype.ext (congrArg (fun q : F.SpaceTime => (q.time : ℝ)) hright)
    calc φ.toSpaceTime (x, ⟨s, hsφ⟩) = c ⟨s, hsφ⟩ := rfl
      _ = ψ.toSpaceTime (e.symm (c ⟨s, hsφ⟩)) := hright.symm
      _ = ψ.toSpaceTime (γ s, ⟨s, hsψ⟩) := by rw [hγs s hsφ, ← htime]

end RegularChart

/-- **Attainment of initial data along regular charts** (input 3 of Claim 9.12.1). For every
regular chart `ψ`, every left-accumulation time `t₀` of `I` in `I'_ψ`, every uniformly bounded
heat flow `u` over `I'_ψ ∩ [t₀, ∞)` and every `z ∈ M'_ψ` at which the initial function `u_{t₀}`
is continuous (as a function on `(X_{t₀}, d_{t₀})`), the pullback `(s, a) ↦ u_s(ψ_s(a))` is
jointly continuous at `(t₀, z)` within `(I'_ψ ∩ [t₀, ∞)) × M'_ψ`.

Bamler's proof of Claim 9.12.1 asserts this, citing journal Proposition 3.40(f) and
Definition 9.11 (2); that proposition only covers left-open intervals of times. This `Prop` is an
explicit hypothesis of `transitionsTimeIndependent_of_localInitialRegularity`, an added one and
not a K: it fails for some flows, for example the ghost-sheet flow of scout S-TI3 (see the
Fidelity section of the module docstring; Lean certificate
`not_initialDataAttainment_ghostTwoPoint`). -/
def InitialDataAttainment (F : MetricFlow.{u} I) : Prop :=
  ∀ (ψ : F.RegularChart) (t₀ : ℝ) (ht₀ : t₀ ∈ ψ.times), IsLeftAccumulationTime I t₀ →
    ∀ u : (F.restrict (ψ.times_inter_Ici_subset t₀)).HeatFlow,
      (∃ C : ℝ, ∀ t y, |u.value t y| ≤ C) → ∀ z : ψ.Carrier,
      ContinuousAt (u.value ⟨t₀, ht₀, self_mem_Ici⟩) (ψ.slice ⟨t₀, ht₀⟩ z) →
      ContinuousWithinAt
        (fun q : ℝ × ψ.Carrier => ψ.pullback (ψ.times_inter_Ici_subset t₀) u q.1 q.2)
        ((ψ.times ∩ Ici t₀) ×ˢ univ) (t₀, z)

open RicciFlow.Analysis.Heat in
/-- **The heat-flow argument (positive dimension).** Let `φ(x, s) = ψ(γ s, s)` near `t₀` along a
curve `γ` continuous at `t₀` with `γ(t₀) = z`, `dim ψ > 0`, and `[t₀, r]` in both chart
intervals. Given the named analytic statement `LocalInitialRegularity` and
`InitialDataAttainment F`, `γ(s) = z` for all `s ∈ [t₀, t₀ + δ)`. Steps 1–5 of the module
docstring. -/
theorem RegularChart.eventually_transitionCurve_eq (hreg : LocalInitialRegularity.{u})
    (hatt : F.InitialDataAttainment) (φ ψ : F.RegularChart) {t₀ r : ℝ} (h0φ : t₀ ∈ φ.times)
    (h0ψ : t₀ ∈ ψ.times) (hrφ : r ∈ φ.times) (hrψ : r ∈ ψ.times) (htr : t₀ < r)
    (hdim : ψ.dim ≠ 0) {x : φ.Carrier} {z : ψ.Carrier} {γ : ℝ → ψ.Carrier} (hγ0 : γ t₀ = z)
    (hγc : Tendsto γ (𝓝[φ.times] t₀) (𝓝 z)) {η : ℝ} (hη : 0 < η)
    (hγ : ∀ (s : ℝ) (hsφ : s ∈ φ.times) (hsψ : s ∈ ψ.times), |s - t₀| < η →
      φ.toSpaceTime (x, ⟨s, hsφ⟩) = ψ.toSpaceTime (γ s, ⟨s, hsψ⟩)) :
    ∃ δ > 0, ∀ s, t₀ ≤ s → s < t₀ + δ → γ s = z := by
  classical
  -- **setup**
  have hacc : IsLeftAccumulationTime I t₀ := ψ.isLeftAccumulationTime_of_dim_ne_zero hdim h0ψ z
  have hIφ : Icc t₀ r ⊆ φ.times := φ.ordConnected_times.out h0φ hrφ
  have hIψ : Icc t₀ r ⊆ ψ.times := ψ.ordConnected_times.out h0ψ hrψ
  have hJc : (ψ.times ∩ Ici t₀).OrdConnected := ψ.ordConnected_times.inter ordConnected_Ici
  have hJmem : ∀ s, t₀ ≤ s → s ≤ r → s ∈ ψ.times ∩ Ici t₀ := fun s h1 h2 => ⟨hIψ ⟨h1, h2⟩, h1⟩
  let hJ : ψ.times ∩ Ici t₀ ⊆ I := ψ.times_inter_Ici_subset t₀
  let t₀J : ↥(ψ.times ∩ Ici t₀) := ⟨t₀, h0ψ, self_mem_Ici⟩
  set n := ψ.dim with hn
  set e := extChartAt (𝓡 n) z with he
  -- **input 6**: coordinate functions with compact support
  obtain ⟨ũ, hũs, hũc, hũe⟩ := exists_coordinate_bumps (n := n) z
  have hbd : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ a, ‖ũ i a‖ ≤ C := fun i => by
    obtain ⟨C, hC⟩ := (hũc i).exists_bound_of_continuous (hũs i).continuous
    exact ⟨max C 0, le_max_right _ _, fun a => (hC a).trans (le_max_left _ _)⟩
  choose C hC0 hC using hbd
  -- **input 1**: heat flows with the transported data
  let f : Fin n → F.Slice ⟨t₀, ψ.times_subset h0ψ⟩ → ℝ := fun i => ψ.sliceData h0ψ (ũ i)
  have hfm : ∀ i, Measurable (f i) := fun i =>
    ψ.measurable_sliceData h0ψ hacc (hũs i).continuous
  have hfb : ∀ i q, ‖f i q‖ ≤ C i := fun i => ψ.norm_sliceData_le h0ψ (hC0 i) (hC i)
  let u : Fin n → (F.restrict hJ).HeatFlow := fun i =>
    heatFlowOfInitial (F.restrict hJ) t₀J (fun t => t.2.2) (f i) (hfm i) (C i) (hfb i)
  have hu0 : ∀ i, (u i).value t₀J = f i := fun i => heatFlowOfInitial_initial _ _ _ _ _ _ _
  have hub : ∀ i, ∃ C' : ℝ, ∀ t y, |(u i).value t y| ≤ C' := fun i => ⟨C i, fun t y => by
    have hup : ∀ q, (u i).value t₀J q ≤ C i := fun q => by
      rw [hu0 i]
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hfb i q)
    have hlo : ∀ q, -C i ≤ (u i).value t₀J q := fun q => by
      rw [hu0 i]
      exact neg_le.1 ((neg_le_abs _).trans (by simpa [Real.norm_eq_abs] using hfb i q))
    exact abs_le.2 ⟨HeatFlow.ge_of_ge (F.restrict hJ) (u i) t₀J t t.2.2 hlo y,
      HeatFlow.le_of_le (F.restrict hJ) (u i) t₀J t t.2.2 hup y⟩⟩
  let W : Fin n → ℝ → ψ.Carrier → ℝ := fun i => ψ.pullback hJ (u i)
  let V : Fin n → ℝ → φ.Carrier → ℝ := fun i => φ.pullback hJ (u i)
  -- **input 2**: Definition 9.11 (4) after `t₀`
  have hWheat : ∀ i c d (hcd : c ≤ d), t₀ < c → d ≤ r →
      IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily ψ.metric) (W i) :=
    fun i c d hcd hc hd => ψ.isHeatOn_of_heatFlow hJ hJc (u i) (hub i) (W i)
      (fun t ht ht' y => ψ.pullback_of_mem hJ (u i) ht ht' y) (hJmem t₀ le_rfl htr.le) h0ψ hc
      (hJmem d (hc.le.trans hcd) hd) (hIψ ⟨hc.le.trans hcd, hd⟩) hcd
  have hVheat : ∀ i c d (hcd : c ≤ d), t₀ < c → d ≤ r →
      IsHeatOn (RealTimeInterval.closed c d hcd) (leviCivitaFamily φ.metric) (V i) :=
    fun i c d hcd hc hd => φ.isHeatOn_of_heatFlow hJ hJc (u i) (hub i) (V i)
      (fun t ht ht' y => φ.pullback_of_mem hJ (u i) ht ht' y) (hJmem t₀ le_rfl htr.le) h0φ hc
      (hJmem d (hc.le.trans hcd) hd) (hIφ ⟨hc.le.trans hcd, hd⟩) hcd
  -- **input 3**: continuity up to `t₀`
  have hWcont : ∀ i, ContinuousOn (fun q : ℝ × ψ.Carrier => W i q.1 q.2) (Ico t₀ r ×ˢ univ) := by
    rintro i ⟨s, a⟩ ⟨hs, -⟩
    have h := hatt ψ t₀ h0ψ hacc (u i) (hub i) a (by
      change ContinuousAt ((u i).value t₀J) _
      rw [hu0 i]
      exact ψ.continuousAt_sliceData h0ψ hacc (hũs i).continuous a)
    rcases eq_or_lt_of_le hs.1 with hst | hst
    · have hst' : s = t₀ := hst.symm
      rw [hst']
      exact h.mono (prod_mono (fun s hs => hJmem s hs.1 hs.2.le) subset_rfl)
    · have hheat := hWheat i ((t₀ + s) / 2) ((s + r) / 2) (by linarith [hs.2]) (by linarith)
        (by linarith [hs.2])
      have hnhds : Icc ((t₀ + s) / 2) ((s + r) / 2) ×ˢ (univ : Set ψ.Carrier) ∈ 𝓝 (s, a) :=
        prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith [hs.2])) univ_mem
      exact ((hheat.jointCont (s, a) ⟨⟨by linarith, by linarith [hs.2]⟩, trivial⟩).continuousAt
        hnhds).continuousWithinAt
  have hW0 : ∀ i, W i t₀ = ũ i := fun i => funext fun a => by
    change ψ.pullback hJ (u i) t₀ a = ũ i a
    rw [ψ.pullback_of_mem hJ (u i) (hJmem t₀ le_rfl htr.le) h0ψ a]
    change (u i).value t₀J (ψ.slice ⟨t₀, h0ψ⟩ a) = ũ i a
    rw [hu0 i]
    exact ψ.sliceData_slice h0ψ (ũ i) a
  -- **input 4**: local regularity up to `t₀` of `ψ`'s heat equation
  have hR : HeatInitialRegularity ψ.metric t₀ r :=
    heatInitialRegularity_of_isRicciFlowOn hreg ψ.isRicciFlowOn h0ψ hrψ htr
  have hRi := fun i => hR (W i) (fun c d hcd hc hd => hWheat i c d hcd hc hd.le) (hWcont i)
    (by rw [hW0 i]; exact hũs i) z
  choose δ hδ ε hε L D hball hDc hDd hLip using hRi
  -- the initial differentials are the coordinate functionals
  have hD0 : ∀ i, D i t₀ (e z) = EuclideanSpace.proj i := by
    intro i
    have h1 := hDd i t₀ ⟨le_rfl, by linarith [hδ i]⟩ (e z) (Metric.mem_ball_self (hε i))
    have h2 : HasFDerivAt (fun y' => W i t₀ (e.symm y'))
        (EuclideanSpace.proj i : StrongDual ℝ (EuclideanSpace ℝ (Fin n))) (e z) := by
      refine (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [hũe] with y hy
      rw [hW0 i, hy i]
      simp
    exact h1.unique h2
  -- a uniform radius on which the differentials stay close to the coordinate functionals
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hdim)
  set κ : ℝ := 1 / (2 * n) with hκdef
  have hκ0 : 0 < κ := by positivity
  have hκ : (n : ℝ) * κ ≤ 1 / 2 := by
    rw [hκdef]
    field_simp
    exact le_rfl
  have hρ : ∀ i, ∃ ρ > 0, ∀ s y, s ∈ Ico t₀ (t₀ + δ i) → y ∈ Metric.ball (e z) (ε i) →
      |s - t₀| < ρ → ‖y - e z‖ < ρ → ‖D i s y - EuclideanSpace.proj i‖ < κ := by
    intro i
    have hc := hDc i (t₀, e z) ⟨⟨le_rfl, by linarith [hδ i]⟩, Metric.mem_ball_self (hε i)⟩
    obtain ⟨ρ, hρ, hρc⟩ := Metric.continuousWithinAt_iff.1 hc κ hκ0
    refine ⟨ρ, hρ, fun s y hs hy hs' hy' => ?_⟩
    have h := hρc (x := (s, y)) ⟨hs, hy⟩ (by
      rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
      exact max_lt hs' hy')
    rwa [dist_eq_norm, hD0 i] at h
  choose ρ hρ hρc using hρ
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hdim⟩⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min (fun i : Fin n => min (δ i) (min (ρ i) (ε i)))
  set μ := min (δ i₀) (min (ρ i₀) (ε i₀)) with hμdef
  have hμ : 0 < μ := lt_min (hδ i₀) (lt_min (hρ i₀) (hε i₀))
  have hμδ : ∀ i, μ ≤ δ i := fun i => (hi₀ i).trans (min_le_left _ _)
  have hμρ : ∀ i, μ ≤ ρ i := fun i => (hi₀ i).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμε : ∀ i, μ ≤ ε i := fun i =>
    (hi₀ i).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- **the lower Lipschitz bound** for `a ↦ (W_i(s, a))_i` near `z`
  have hanti : ∀ s ∈ Ico t₀ (t₀ + μ), ∀ y ∈ Metric.ball (e z) μ, ‖y - e z‖ ≤
      2 * ‖∑ i, (W i s (e.symm y) - W i s (e.symm (e z))) • EuclideanSpace.single i (1 : ℝ)‖ := by
    intro s hs y hy
    refine RicciFlow.Analysis.norm_sub_le_two_mul_norm_sum (w := fun i y' => W i s (e.symm y'))
      (D := fun i y' => D i s y') (convex_ball _ _) ?_ ?_ hκ hy (Metric.mem_ball_self hμ)
    · intro i y' hy'
      exact hDd i s ⟨hs.1, hs.2.trans_le (by linarith [hμδ i])⟩ y'
        (Metric.ball_subset_ball (hμε i) hy')
    · intro i y' hy'
      refine (hρc i s y' ⟨hs.1, hs.2.trans_le (by linarith [hμδ i])⟩
        (Metric.ball_subset_ball (hμε i) hy') ?_ ?_).le
      · rw [abs_of_nonneg (by linarith [hs.1])]
        linarith [hs.2, hμρ i]
      · exact (mem_ball_iff_norm.1 hy').trans_le (hμρ i)
  -- **the transition curve stays in the coordinate ball**
  have hsrc : {a | a ∈ e.source ∧ e a ∈ Metric.ball (e z) μ} ∈ 𝓝 z :=
    inter_mem (extChartAt_source_mem_nhds z)
      ((continuousAt_extChartAt z).preimage_mem_nhds (Metric.ball_mem_nhds _ hμ))
  obtain ⟨θ, hθ, hθsub⟩ := Metric.mem_nhdsWithin_iff.1 (hγc hsrc)
  set T := min (min μ θ) (min η (r - t₀)) with hTdef
  have hT : 0 < T := lt_min (lt_min hμ hθ) (lt_min hη (by linarith))
  have hTμ : T ≤ μ := (min_le_left _ _).trans (min_le_left _ _)
  have hTθ : T ≤ θ := (min_le_left _ _).trans (min_le_right _ _)
  have hTη : T ≤ η := (min_le_right _ _).trans (min_le_left _ _)
  have hTr : T ≤ r - t₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hsT : ∀ s ∈ Ico t₀ (t₀ + T), ∃ (hsφ : s ∈ φ.times) (hsψ : s ∈ ψ.times),
      s ∈ ψ.times ∩ Ici t₀ ∧ |s - t₀| < η ∧ γ s ∈ e.source ∧
        e (γ s) ∈ Metric.ball (e z) μ ∧ s < t₀ + μ ∧ s < r ∧
        φ.toSpaceTime (x, ⟨s, hsφ⟩) = ψ.toSpaceTime (γ s, ⟨s, hsψ⟩) := by
    intro s hs
    have hsr : s < r := by linarith [hs.2]
    have hsφ : s ∈ φ.times := hIφ ⟨hs.1, hsr.le⟩
    have hsψ : s ∈ ψ.times := hIψ ⟨hs.1, hsr.le⟩
    have habs : |s - t₀| < T := by
      rw [abs_of_nonneg (by linarith [hs.1])]
      linarith [hs.2]
    have hγs := hθsub ⟨(by rw [Metric.mem_ball, Real.dist_eq]; linarith), hsφ⟩
    exact ⟨hsφ, hsψ, hJmem s hs.1 hsr.le, habs.trans_le hTη, hγs.1, hγs.2,
      by linarith [hs.2], hsr, hγ s hsφ hsψ (habs.trans_le hTη)⟩
  -- **the comparison function** `G(s) = (V_i(s, x) - W_i(s, z))_i`
  let G : ℝ → EuclideanSpace ℝ (Fin n) := fun s =>
    ∑ i, (V i s x - W i s z) • EuclideanSpace.single i (1 : ℝ)
  have hVW : ∀ s ∈ Ico t₀ (t₀ + T), ∀ i, V i s x = W i s (γ s) := by
    intro s hs i
    obtain ⟨hsφ, hsψ, hsJ, -, -, -, -, -, hform⟩ := hsT s hs
    change φ.pullback hJ (u i) s x = ψ.pullback hJ (u i) s (γ s)
    rw [φ.pullback_of_mem hJ (u i) hsJ hsφ, ψ.pullback_of_mem hJ (u i) hsJ hsψ,
      RegularChart.slice_eq_of_toSpaceTime_eq φ ψ hsφ hsψ hform]
  have hGlow : ∀ s ∈ Ico t₀ (t₀ + T), ‖e (γ s) - e z‖ ≤ 2 * ‖G s‖ := by
    intro s hs
    obtain ⟨-, -, -, -, hγsrc, hγball, hsμ, -, -⟩ := hsT s hs
    have hG : G s = ∑ i, (W i s (e.symm (e (γ s))) - W i s (e.symm (e z))) •
        EuclideanSpace.single i (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hVW s hs i, e.left_inv hγsrc, he, extChartAt_to_inv]
    rw [hG]
    exact hanti s ⟨hs.1, hsμ⟩ (e (γ s)) hγball
  -- **input 5**: the derivative of `G`
  let G' : ℝ → EuclideanSpace ℝ (Fin n) := fun s =>
    ∑ i, (deriv (fun r' => W i r' (γ s)) s - deriv (fun r' => W i r' z) s) •
      EuclideanSpace.single i (1 : ℝ)
  have hGd : ∀ s ∈ Ioo t₀ (t₀ + T), HasDerivAt G (G' s) s := by
    intro s hs
    have hsI : s ∈ Ico t₀ (t₀ + T) := ⟨hs.1.le, hs.2⟩
    obtain ⟨hsφ, hsψ, hsJ, hsη, -, -, -, hsr, hform⟩ := hsT s hsI
    obtain ⟨-, χ, U, hU, hxU, hχx, hformU, hdiff, hiso⟩ :=
      RegularChart.exists_sliceTransition_isometry φ ψ hsφ hsψ hform
    have hcd : (t₀ + s) / 2 ≤ (s + r) / 2 := by linarith
    have hsreg : s ∈ (RealTimeInterval.closed ((t₀ + s) / 2) ((s + r) / 2) hcd).regular :=
      ⟨by linarith [hs.1], by linarith⟩
    have hscar : s ∈ (RealTimeInterval.closed ((t₀ + s) / 2) ((s + r) / 2) hcd).carrier :=
      ⟨by linarith [hs.1], by linarith⟩
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hWh := hWheat i _ _ hcd (by linarith [hs.1]) (by linarith)
    have hVh := hVheat i _ _ hcd (by linarith [hs.1]) (by linarith)
    have hWs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (W i s) := hWh.sliceSmooth s hscar
    have hVs : ContMDiff (𝓡 φ.dim) 𝓘(ℝ, ℝ) ∞ (V i s) := hVh.sliceSmooth s hscar
    have hev : V i s =ᶠ[𝓝 x] W i s ∘ χ := Filter.eventually_of_mem (hU.mem_nhds hxU)
      fun a ha => by
        change φ.pullback hJ (u i) s a = ψ.pullback hJ (u i) s (χ a)
        rw [φ.pullback_of_mem hJ (u i) hsJ hsφ, ψ.pullback_of_mem hJ (u i) hsJ hsψ,
          RegularChart.slice_eq_of_toSpaceTime_eq φ ψ hsφ hsψ (hformU a ha)]
    have hχsm : ContMDiffAt (𝓡 φ.dim) (𝓡 n) ∞ χ x := (hdiff ⟨x, hxU⟩).contMDiffAt
    have hlap : laplacianAt (leviCivitaFamily φ.metric) s (V i s) x =
        laplacianAt (leviCivitaFamily ψ.metric) s (W i s) (γ s) := by
      have h1 : laplacianAt (leviCivitaFamily φ.metric) s (V i s) x =
          laplacianAt (leviCivitaFamily φ.metric) s (W i s ∘ χ) x :=
        DifferentialGeometry.Geometry.Operator.laplacian_congr_of_eventuallyEq _ _
          hVs.contMDiffAt (hWs.contMDiffAt.comp x hχsm) hev
      rw [h1, laplacianAt_leviCivitaFamily_comp φ.metric ψ.metric s hU hdiff hiso hWs hxU, hχx]
    have hWd := hWh.equation s hsreg (γ s)
    have hVd := hVh.equation s hsreg x
    have hWdz := hWh.equation s hsreg z
    have h1 : HasDerivAt (fun r' => V i r' x) (deriv (fun r' => W i r' (γ s)) s) s := by
      rw [hWd.deriv, ← hlap]
      simpa using hVd
    exact (h1.sub hWdz.differentiableAt.hasDerivAt).smul_const (EuclideanSpace.single i (1 : ℝ))
  -- the derivative bound, from (C2)
  set K : ℝ := 2 * ∑ i, |L i| with hKdef
  have hGb : ∀ s ∈ Ioo t₀ (t₀ + T), ‖G' s‖ ≤ K * ‖G s‖ := by
    intro s hs
    have hsI : s ∈ Ico t₀ (t₀ + T) := ⟨hs.1.le, hs.2⟩
    obtain ⟨-, -, -, -, hγsrc, hγball, hsμ, -, -⟩ := hsT s hsI
    have hterm : ∀ i, |deriv (fun r' => W i r' (γ s)) s - deriv (fun r' => W i r' z) s| ≤
        |L i| * ‖e (γ s) - e z‖ := by
      intro i
      have h := hLip i s ⟨hs.1, hsμ.trans_le (by linarith [hμδ i])⟩ (e (γ s))
        (Metric.ball_subset_ball (hμε i) hγball) (e z) (Metric.mem_ball_self (hε i))
      rw [e.left_inv hγsrc, he, extChartAt_to_inv] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
    calc ‖G' s‖ ≤ ∑ i, |deriv (fun r' => W i r' (γ s)) s - deriv (fun r' => W i r' z) s| := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
      _ ≤ ∑ i, |L i| * ‖e (γ s) - e z‖ := Finset.sum_le_sum fun i _ => hterm i
      _ = (∑ i, |L i|) * ‖e (γ s) - e z‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ i, |L i|) * (2 * ‖G s‖) :=
          mul_le_mul_of_nonneg_left (hGlow s hsI) (Finset.sum_nonneg fun i _ => abs_nonneg _)
      _ = K * ‖G s‖ := by rw [hKdef]; ring
  -- continuity of `G` on `[t₀, t₀ + T)` and `G(t₀) = 0`
  have hγcw : ContinuousWithinAt γ (Ico t₀ (t₀ + T)) t₀ := by
    have h : ContinuousWithinAt γ φ.times t₀ := by
      rw [ContinuousWithinAt, hγ0]
      exact hγc
    exact h.mono fun s hs => (hsT s hs).1
  have hmaps : ∀ g : ℝ → ψ.Carrier, MapsTo (fun s => (s, g s)) (Ico t₀ (t₀ + T))
      (Ico t₀ r ×ˢ univ) := fun g s hs => ⟨⟨hs.1, (hsT s hs).2.2.2.2.2.2.2.1⟩, trivial⟩
  have hG0 : G t₀ = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hVW t₀ ⟨le_rfl, by linarith⟩ i, hγ0, sub_self, zero_smul]
  have hGc : ContinuousOn G (Ico t₀ (t₀ + T)) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with hst | hst
    · rw [← hst]
      have hVc : ∀ i, ContinuousWithinAt (fun s => V i s x) (Ico t₀ (t₀ + T)) t₀ := by
        intro i
        have h := ContinuousWithinAt.comp (f := fun s => (s, γ s)) (x := t₀)
          (hWcont i (t₀, γ t₀) ⟨⟨le_rfl, htr⟩, trivial⟩)
          (continuousWithinAt_id.prodMk hγcw) (hmaps γ)
        exact h.congr (fun s hs => hVW s hs i) (hVW t₀ ⟨le_rfl, by linarith⟩ i)
      have hWz : ∀ i, ContinuousWithinAt (fun s => W i s z) (Ico t₀ (t₀ + T)) t₀ := by
        intro i
        exact ContinuousWithinAt.comp (f := fun s => (s, z)) (x := t₀)
          (hWcont i (t₀, z) ⟨⟨le_rfl, htr⟩, trivial⟩)
          (continuousWithinAt_id.prodMk continuousWithinAt_const) (hmaps fun _ => z)
      exact tendsto_finsetSum _ fun i _ =>
        ((hVc i).sub (hWz i)).smul continuousWithinAt_const
    · exact (hGd s ⟨hst, hs.2⟩).continuousAt.continuousWithinAt
  -- **input 7**: Grönwall without a derivative at `t₀`
  have hGz := RicciFlow.Analysis.eq_zero_of_norm_hasDerivAt_le_mul_norm hGc hGd hGb hG0
  refine ⟨T, hT, fun s hs1 hs2 => ?_⟩
  have hsI : s ∈ Ico t₀ (t₀ + T) := ⟨hs1, hs2⟩
  obtain ⟨-, -, -, -, hγsrc, -, -, -, -⟩ := hsT s hsI
  have h := hGlow s hsI
  rw [hGz s hsI, norm_zero, mul_zero] at h
  exact e.injOn hγsrc (mem_extChartAt_source z) (sub_eq_zero.1 (norm_le_zero_iff.1 h))

open RicciFlow.Analysis.Heat in
/-- **One-sided time independence** (Claim 9.12.1, the heat-flow step at one time). Given the
named analytic statement `LocalInitialRegularity` and `InitialDataAttainment F`: if
`φ(x, t₀) = ψ(z, t₀)`, then `φ(x, s) = ψ(z, s)` for every `s ∈ [t₀, t₀ + δ)` in both chart
intervals. Dimension `0` follows from discreteness; positive dimension is
`eventually_transitionCurve_eq`. -/
theorem RegularChart.exists_toSpaceTime_eq_right (hreg : LocalInitialRegularity.{u})
    (hatt : F.InitialDataAttainment) (φ ψ : F.RegularChart) {t₀ : ℝ} (h0φ : t₀ ∈ φ.times)
    (h0ψ : t₀ ∈ ψ.times) {x : φ.Carrier} {z : ψ.Carrier}
    (hxz : φ.toSpaceTime (x, ⟨t₀, h0φ⟩) = ψ.toSpaceTime (z, ⟨t₀, h0ψ⟩)) :
    ∃ δ > 0, ∀ (s : ℝ) (hsφ : s ∈ φ.times) (hsψ : s ∈ ψ.times), t₀ ≤ s → s < t₀ + δ →
      φ.toSpaceTime (x, ⟨s, hsφ⟩) = ψ.toSpaceTime (z, ⟨s, hsψ⟩) := by
  obtain ⟨γ, hγ0, hγc, η, hη, hγ⟩ := exists_transitionCurve φ ψ h0φ h0ψ hxz
  suffices h : ∃ δ > 0, ∀ s, s ∈ φ.times → s ∈ ψ.times → t₀ ≤ s → s < t₀ + δ → γ s = z by
    obtain ⟨δ, hδ, hδγ⟩ := h
    refine ⟨min δ η, lt_min hδ hη, fun s hsφ hsψ hs1 hs2 => ?_⟩
    have habs : |s - t₀| < η := by
      rw [abs_of_nonneg (by linarith)]
      linarith [min_le_right δ η]
    rw [hγ s hsφ hsψ habs, hδγ s hsφ hsψ hs1 (by linarith [min_le_left δ η])]
  by_cases hdim : ψ.dim = 0
  · have hev : γ ⁻¹' {z} ∈ 𝓝[φ.times] t₀ := hγc ((isOpen_singleton_of_eq_zero hdim z).mem_nhds rfl)
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
    refine ⟨δ, hδ, fun s hsφ _ hs1 hs2 => hsub ⟨?_, hsφ⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · by_cases hlater : ∃ r, r ∈ φ.times ∧ r ∈ ψ.times ∧ t₀ < r
    · obtain ⟨r, hrφ, hrψ, htr⟩ := hlater
      obtain ⟨δ, hδ, hδγ⟩ := RegularChart.eventually_transitionCurve_eq hreg hatt φ ψ h0φ h0ψ
        hrφ hrψ htr hdim hγ0 hγc hη hγ
      exact ⟨δ, hδ, fun s _ _ hs1 hs2 => hδγ s hs1 hs2⟩
    · push Not at hlater
      refine ⟨1, one_pos, fun s hsφ hsψ hs1 _ => ?_⟩
      rw [le_antisymm (hlater s hsφ hsψ) hs1, hγ0]

/-- **The joint slice transition** on a product neighbourhood: if `φ(y, t)` lies in the image of
`ψ`, there are a neighbourhood `U` of `y`, `ε > 0` and maps `c a : ℝ → M'_ψ` (`c a s = χ_s(a)`),
continuous on `I'_φ ∩ (t - ε, t + ε)` for `a ∈ U`, with `φ(a, s) = ψ(c a s, s)` there. -/
theorem RegularChart.exists_jointTransition (φ ψ : F.RegularChart) {t : ℝ} (htφ : t ∈ φ.times)
    {y : φ.Carrier} (hy : φ.toSpaceTime (y, ⟨t, htφ⟩) ∈ range ψ.toSpaceTime) :
    ∃ (c : φ.Carrier → ℝ → ψ.Carrier) (U : Set φ.Carrier) (ε : ℝ), U ∈ 𝓝 y ∧ 0 < ε ∧
      ∀ a ∈ U, ContinuousOn (c a) (φ.times ∩ Ioo (t - ε) (t + ε)) ∧
        ∀ (s : ℝ) (hsφ : s ∈ φ.times) (hsψ : s ∈ ψ.times), |s - t| < ε →
          φ.toSpaceTime (a, ⟨s, hsφ⟩) = ψ.toSpaceTime (c a s, ⟨s, hsψ⟩) := by
  classical
  obtain ⟨⟨z₀, s₀⟩, hz₀⟩ := hy
  have : Nonempty (ψ.Carrier × ψ.times) := ⟨(z₀, s₀)⟩
  have hψe := ψ.isOpenEmbedding_toSpaceTime
  set e := hψe.toOpenPartialHomeomorph ψ.toSpaceTime with he
  have htarget : e.target = range ψ.toSpaceTime := hψe.toOpenPartialHomeomorph_target
  set c : φ.Carrier → ℝ → ψ.Carrier := fun a s =>
    if hs : s ∈ φ.times then (e.symm (φ.toSpaceTime (a, ⟨s, hs⟩))).1 else z₀ with hcdef
  have hcs : ∀ a s (hs : s ∈ φ.times), c a s = (e.symm (φ.toSpaceTime (a, ⟨s, hs⟩))).1 :=
    fun a s hs => by
      rw [hcdef]
      exact dite_eq_left hs
  have hopen : IsOpen (φ.toSpaceTime ⁻¹' e.target) :=
    e.open_target.preimage φ.isOpenEmbedding_toSpaceTime.continuous
  have hmem : (y, (⟨t, htφ⟩ : φ.times)) ∈ φ.toSpaceTime ⁻¹' e.target := by
    rw [mem_preimage, htarget]
    exact ⟨_, hz₀⟩
  obtain ⟨U, V, hUo, hVo, hyU, htV, hUV⟩ := isOpen_prod_iff.1 hopen y ⟨t, htφ⟩ hmem
  obtain ⟨ε, hε, hballV⟩ := Metric.isOpen_iff.1 hVo ⟨t, htφ⟩ htV
  refine ⟨c, U, ε, hUo.mem_nhds hyU, hε, fun a ha => ?_⟩
  have hin : ∀ s (hsφ : s ∈ φ.times), |s - t| < ε →
      φ.toSpaceTime (a, ⟨s, hsφ⟩) ∈ e.target := fun s hsφ hs =>
    hUV ⟨ha, hballV (by rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]; exact hs)⟩
  refine ⟨fun s hs => ?_, fun s hsφ hsψ hs => ?_⟩
  · have hsφ : s ∈ φ.times := hs.1
    have habs : |s - t| < ε := abs_lt.2 ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩
    refine ContinuousWithinAt.mono ?_ inter_subset_left
    rw [continuousWithinAt_iff_continuousAt_domRestrict _ hsφ]
    have hres : φ.times.domRestrict (c a) =
        fun s' : φ.times => (e.symm (φ.toSpaceTime (a, s'))).1 := by
      funext s'
      exact hcs a s' s'.2
    rw [hres]
    have hcc : Continuous fun s' : φ.times => φ.toSpaceTime (a, s') :=
      φ.isOpenEmbedding_toSpaceTime.continuous.comp (Continuous.prodMk_right a)
    exact continuous_fst.continuousAt.comp (ContinuousAt.comp
      (f := fun s' : φ.times => φ.toSpaceTime (a, s')) (x := ⟨s, hsφ⟩)
      (e.continuousAt_symm (hin s hsφ habs)) hcc.continuousAt)
  · have hright : ψ.toSpaceTime (e.symm (φ.toSpaceTime (a, ⟨s, hsφ⟩))) =
        φ.toSpaceTime (a, ⟨s, hsφ⟩) :=
      hψe.toOpenPartialHomeomorph_right_inv _ (htarget ▸ hin s hsφ hs)
    have htime : (e.symm (φ.toSpaceTime (a, ⟨s, hsφ⟩))).2 = ⟨s, hsψ⟩ :=
      Subtype.ext (congrArg (fun q : F.SpaceTime => (q.time : ℝ)) hright)
    calc φ.toSpaceTime (a, ⟨s, hsφ⟩) = ψ.toSpaceTime (e.symm (φ.toSpaceTime (a, ⟨s, hsφ⟩))) :=
          hright.symm
      _ = ψ.toSpaceTime (c a s, ⟨s, hsψ⟩) := by rw [hcs a s hsφ, ← htime]

open RicciFlow.Analysis.Heat in
/-- **Claim 9.12.1, time independence, modulo two named inputs.** Every metric flow `F` (over
any set of times) has time-independent slice transitions, given
- `LocalInitialRegularity`: the named analytic statement (local parabolic regularity of the heat
  equation of a smooth family of metrics up to the initial time; proved as
  `localInitialRegularity`), and
- `InitialDataAttainment F`: bounded heat flows pulled back by regular charts are continuous at
  their initial time where the initial function is continuous (asserted in Bamler's proof).

The proof combines one-sided local constancy at every time
(`RegularChart.exists_toSpaceTime_eq_right`) with real induction
(`RicciFlow.Analysis.eq_of_forall_right_locally_const`). With `LocalInitialRegularity` discharged
this is `InitialDataAttainment.transitionsTimeIndependent` (module `RegularPartUnconditional`). -/
theorem transitionsTimeIndependent_of_localInitialRegularity (hreg : LocalInitialRegularity.{u})
    (hatt : F.InitialDataAttainment) : F.TransitionsTimeIndependent := by
  intro φ ψ y z t htφ htψ hyz
  obtain ⟨c, U, ε, hU, hε, hc⟩ :=
    RegularChart.exists_jointTransition φ ψ htφ.1 ⟨(z, ⟨t, htψ.1⟩), hyz.symm⟩
  set J := φ.openTimes ∩ ψ.openTimes ∩ Ioo (t - ε) (t + ε) with hJdef
  have hJc : J.OrdConnected :=
    (φ.ordConnected_openTimes.inter ψ.ordConnected_openTimes).inter ordConnected_Ioo
  have hJ : J ∈ 𝓝[I] t :=
    inter_mem (inter_mem (φ.openTimes_mem_nhdsWithin t htφ) (ψ.openTimes_mem_nhdsWithin t htψ))
      (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)))
  have htJ : t ∈ J := ⟨⟨htφ, htψ⟩, by linarith, by linarith⟩
  have hJabs : ∀ s ∈ J, |s - t| < ε := fun s hs =>
    abs_lt.2 ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩
  refine ⟨fun a => c a t, U, hU, J, hJ, fun a ha s hsφ hsψ hsJ => ?_⟩
  obtain ⟨hcont, hform⟩ := hc a ha
  have hconst : ∀ s ∈ J, ∀ r ∈ J, c a r = c a s := by
    refine RicciFlow.Analysis.eq_of_forall_right_locally_const hJc
      (hcont.mono fun s hs => ⟨φ.openTimes_subset hs.1.1, hs.2⟩) fun s hs => ?_
    have hsφ := φ.openTimes_subset hs.1.1
    have hsψ := ψ.openTimes_subset hs.1.2
    obtain ⟨δ, hδ, hδeq⟩ := RegularChart.exists_toSpaceTime_eq_right hreg hatt φ ψ hsφ hsψ
      (hform s hsφ hsψ (hJabs s hs))
    refine ⟨δ, hδ, fun r hr hsr hrδ => ?_⟩
    have hrφ := φ.openTimes_subset hr.1.1
    have hrψ := ψ.openTimes_subset hr.1.2
    have h := (hform r hrφ hrψ (hJabs r hr)).symm.trans (hδeq r hrφ hrψ hsr hrδ)
    exact congrArg Prod.fst (ψ.injective_toSpaceTime h)
  rw [hform s hsφ hsψ (hJabs s hsJ), hconst t htJ s hsJ]

open RicciFlow.Analysis.Heat in
/-- **Journal Theorem 9.12(a) modulo two named inputs.** Given `LocalInitialRegularity` (the
named analytic statement) and `InitialDataAttainment F`, the regular part `R` of a metric flow
over a non-degenerate interval, with the restricted regular charts as atlas, is a Ricci flow
spacetime. Second countability, part of Theorem 9.12(a), is not encoded in
`RicciFlowSpacetime`. With `LocalInitialRegularity` discharged this is
`InitialDataAttainment.regularPartSpacetime` (module `RegularPartUnconditional`). -/
def regularPartSpacetimeOfLocalInitialRegularity (F : MetricFlow.{u} I) (hI : I.OrdConnected)
    (hIn : I.Nontrivial) (hreg : LocalInitialRegularity.{u}) (hatt : F.InitialDataAttainment) :
    RicciFlowSpacetime I F.regularPart :=
  F.regularPartSpacetimeOfTransitionsTimeIndependent hI hIn
    (transitionsTimeIndependent_of_localInitialRegularity hreg hatt)

open RicciFlow.Analysis.Heat in
/-- The atlas of `regularPartSpacetimeOfLocalInitialRegularity`: the restricted regular
charts. -/
theorem regularPartSpacetimeOfLocalInitialRegularity_atlas {hI : I.OrdConnected}
    {hIn : I.Nontrivial} {hreg : LocalInitialRegularity.{u}} {hatt : F.InitialDataAttainment} :
    (F.regularPartSpacetimeOfLocalInitialRegularity hI hIn hreg hatt).atlas =
      range RegularChart.toRegularPartChart :=
  rfl

end Bamler.MetricFlow

end
