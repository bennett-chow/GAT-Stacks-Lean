/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitExtensionBounds
import RicciFlow.Bamler.MetricFlow.ParabolicLimitIdentification
import RicciFlow.Bamler.MetricFlow.SliceManifoldBridge
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SpatialBoundedCurvatureAtDistance

/-!
# Theorem 9.24, lane B6: the open–closed argument on one parabolic stage (the core C)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, §9.4, the proof
of Theorem 9.24 (`Thm_conv_parab_nbhd`), TeX `synthflow31-arxiv-2.tex` l.6232–6273. Lane B6
(with B6a), checkpoint B6-3: the core C of the B6 plan (§2.3), the step "by iterating
Claim 9.24.1 and the uniformity statement of Lemma 9.23" (l.6266) on one parabolic stage.

Write `ψ′_k(σ, y) = φ_k(ι_k y, t_k + σ)` for the stage points, `x′` for the stage centre,
`B(y, ρ)` for the balls of `g′_0`, and `R*(θ)` for `R*` along a subsequence `θ`, read in the flat
reindexed correspondence `C.reindex (Option.map θ)` (in the proof, `R*` is `R*` of the current
subsequence, l.6236–6238).

## Main results

- `ParabolicStage.exists_unscathed_of_pos` (B6.C): let the stage window `[a, b] ∋ 0` have room in
  `I^∞`, and let `v′` be the locally uniform limit of the stage densities along `φ ∘ κ` for every
  `κ`. If `v′ > 0` on `(a, T_s) × B(x′, r′)`, `r′ < r`, `0 < T_s ≤ b`, then for every
  `D₁ ∈ (0, r′)` and `T₁⁻ > 0` with `a < -T₁⁻` there is a further subsequence `ψ` such that
  `P°(x_∞; D₁, -T₁⁻, T_s)` is unscathed in `R^∞` and lies in `R*(St.sub ∘ φ ∘ ψ)`.

## Route (M-B6-1: a proof repair, recorded as a route and not a ground)

The paper iterates Claim 9.24.1 with the uniformity of Lemma 9.23. This needs three things the
paper leaves implicit: a uniform `r_*` on compact sets of the stage where `v′ > 0`, a radius
induction in `R^∞`, and one subsequence fixed at time `0` along which everything else moves by
R5. Fix `D₁ < D₃ < D₂ < r′`.

- **W on compact sets** (`unifRStar_of_isCompact`): B6-2's `ParabolicStage.exists_rStar` on a
  compact `K ⊆ (a, b) × B(x′, r′)` where `v′ > 0`, with the margin of `K` in the window, a scale of
  W1 (`exists_regularClauses_scale`), the stage's volume bound
  (`ParabolicStage.exists_le_regularBallVolume`) and the density bound `min_K v′ / 2` from the
  locally uniform convergence of the stage densities along every further subsequence.
- **(A) Time `0`, one subsequence.** The `y ∈ B(x′, D₂)` whose stage points converge within `𝔉`
  along a further subsequence of every subsequence form a set containing `x′` that is uniformly
  open in the preconnected ball (`St.ball`): at such a `y`, W makes `P°(z; r_*, -r_*², ·)`
  unscathed and in `R*`, and B4ab's recentred core (`exists_limitIdentification` at `(0, y)`, on
  the own stage of `St.reindex (φ ∘ μ)`, radius `ρ₁ ≤ r_*`) gives convergence on `B(y, ρ₁)`. A
  finite cover of `B̄(x′, D₃)` by `ρ₁`-balls, one further subsequence per ball, gives one `ψ` and
  the limit map `χ` on `B̄(x′, D₃)`.
- **(C) Radius induction in `R^∞`.** `B(x_∞, ρ) ⊆ χ(B(x′, ρ))` for `ρ ≤ D₃`, in steps `δ < r_*`:
  the length-space step in the slice manifold of `R^∞` through `x_∞`
  (`SliceManifold.sliceEDist_eq_riemannianEDistOf`, DG's `exists_riemannianEDistOf_lt_of_lt_add`)
  gives an intermediate point `y₁ ∈ B(x_∞, ρ - δ)`, `y₁ = χ(y₁′)`; B4ab's core at `(0, y₁′)` with
  radius `δ` puts `B(y₁, δ)` in its image (the slice-image property of
  `limitIdentification_properties`); its limits are those of `χ` by uniqueness of within-limits
  in `R*` (`pointConvergesWithin_unique_of_mem_smoothSet`). The same local statement on a finite
  cover of `B̄(x′, D₁)` by `δ`-balls gives the relative compactness of the balls `B(x_∞, D′)`,
  `D′ < D₁`, from that of the `δ`-balls of W.
- **(B) Worldlines, no new subsequence.** For `y ∈ B(x′, D₃)` and `T″ < T_s`, on
  `[-T₁⁻, T″] × B̄(x′, D₃)`: the times `σ` at which `χ(y)` survives until `t_∞ + σ`, to the limit
  of `ψ′(σ, y)` along `ψ`, are uniformly open in `[-T₁⁻, T″]` (W at `(σ, y)` and R5,
  `pointConvergesWithin_of_survivesTo` on the own stage), hence all of it.
- **(D)** Survival and `R*` of the points of `P°(x_∞; D₁, -T₁⁻, T_s)` follow from (B) and (C).

B4ab is used only through its public statements, on `(St.reindex (φ ∘ μ) _).ownStage` (so that its
`hR` is `R*` along the subsequence, R-AIR24 A3), with `hball` only for radii below the core's
radius (A6).

## Deviations from the plan (§1.4, §2.3)

- W is B6-2's `ParabolicStage.exists_rStar` (the lead's Q3 shape, scale and `α` as inputs); its
  compact-set form for C is derived here (`unifRStar_of_isCompact`), with the stage's volume
  bound, which is legitimate inside one stage. `hv` is used for the continuity of `v′`.
- The radius induction keeps the lifts in `B(x′, ρ)` exactly (B4ab's core at radius `δ`), so the
  plan's factor `1 + η` is not needed.

## Labels

Every declaration is **P**. No D, no K.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v

/-! ## Spacetime helpers -/

namespace RicciFlow.Geometry.RicciFlowSpacetime

variable {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] {𝓢 : RicciFlowSpacetime I 𝓜}

/-- Survival composes: if `x(t₁) = w` and `w(t₂) = w′`, then `x(t₂) = w′` (the survival map of
`w` is a worldline on its interval of survival times, which contains `t(x)`, `t₁` and `t₂`). -/
private theorem SurvivesTo.trans_core {x w w' : 𝓜} {t₁ t₂ : ℝ} (h₁ : 𝓢.SurvivesTo x t₁ w)
    (h₂ : 𝓢.SurvivesTo w t₂ w') : 𝓢.SurvivesTo x t₂ w' := by
  have hw : 𝓢.time w = t₁ := h₁.time_eq
  have hx : 𝓢.SurvivesTo w (𝓢.time x) x := by
    obtain ⟨γ, hγ, hγx, hγw⟩ := h₁
    exact ⟨γ, by rw [hw, uIcc_comm]; exact hγ, by rw [hw]; exact hγw, hγx⟩
  exact ⟨𝓢.survivalPoint w, isWorldlineOn_survivalPoint
    ((𝓢.ordConnected_survivalTimes w).uIcc_subset hx.mem_survivalTimes h₂.mem_survivalTimes),
    hx.survivalPoint_eq, h₂.survivalPoint_eq⟩

/-- The points of `P°(z; ρ, -T⁻, T⁺)` at the time of `z` are the points of `B(z, ρ)`. -/
private theorem mem_sliceBall_of_mem_openParabolicNbhd_core {z q : 𝓜} {ρ Tm Tp : ℝ}
    (hq : q ∈ 𝓢.openParabolicNbhd z ρ Tm Tp) (ht : 𝓢.time q = 𝓢.time z) :
    q ∈ 𝓢.sliceBall z ρ := by
  obtain ⟨y, hy, t, -, hyq⟩ := 𝓢.mem_parabolicNbhd.1 hq.1
  obtain rfl : t = 𝓢.time y := by rw [← hyq.time_eq, ht, hy.1]
  rw [hyq.unique (𝓢.survivesTo_self y)]
  exact hy

end RicciFlow.Geometry.RicciFlowSpacetime

/-- **Uniform openness on a preconnected set.** If `G` meets the preconnected set `U` and every
point of `U ∩ G` carries, inside `U`, the whole of a symmetric open neighbourhood `B x` into `G`,
then `U ⊆ G`. -/
private theorem subset_of_isPreconnected_core {X : Type*} [TopologicalSpace X] {U G : Set X}
    (hU : IsPreconnected U) (B : X → Set X) (hBo : ∀ x, IsOpen (B x)) (hBs : ∀ x, x ∈ B x)
    (hBc : ∀ x y, y ∈ B x → x ∈ B y) (h0 : ∃ x ∈ U, x ∈ G)
    (hstep : ∀ x ∈ U, x ∈ G → ∀ y ∈ U, y ∈ B x → y ∈ G) : U ⊆ G := by
  classical
  have hcov : U ⊆ (⋃ x ∈ U ∩ G, B x) ∪ ⋃ x ∈ U \ G, B x := fun y hy => by
    by_cases hyG : y ∈ G
    · exact Or.inl (mem_iUnion₂.2 ⟨y, ⟨hy, hyG⟩, hBs y⟩)
    · exact Or.inr (mem_iUnion₂.2 ⟨y, ⟨hy, hyG⟩, hBs y⟩)
  have hdisj : U ∩ ((⋃ x ∈ U ∩ G, B x) ∩ ⋃ x ∈ U \ G, B x) = ∅ := by
    refine eq_empty_of_forall_notMem fun q ⟨hqU, hq₁, hq₂⟩ => ?_
    obtain ⟨x₁, ⟨hx₁U, hx₁G⟩, hq₁⟩ := mem_iUnion₂.1 hq₁
    obtain ⟨x₂, ⟨hx₂U, hx₂G⟩, hq₂⟩ := mem_iUnion₂.1 hq₂
    exact hx₂G (hstep q hqU (hstep x₁ hx₁U hx₁G q hqU hq₁) x₂ hx₂U (hBc x₂ q hq₂))
  rcases isPreconnected_iff_subset_of_disjoint.1 hU _ _ (isOpen_biUnion fun x _ => hBo x)
    (isOpen_biUnion fun x _ => hBo x) hcov hdisj with h | h
  · intro y hy
    obtain ⟨x, ⟨hxU, hxG⟩, hyx⟩ := mem_iUnion₂.1 (h hy)
    exact hstep x hxU hxG y hy hyx
  · obtain ⟨x₀, hx₀U, hx₀G⟩ := h0
    obtain ⟨x, ⟨hxU, hxG⟩, hx₀x⟩ := mem_iUnion₂.1 (h hx₀U)
    exact absurd (hstep x₀ hx₀U hx₀G x hxU (hBc x x₀ hx₀x)) hxG

namespace Bamler.MetricFlow.SmoothConvergence

open RicciFlow.Geometry

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xs : ∀ n, (P (some n)).flow.SpaceTime}
  {D Tm Tp a b r : ℝ}

/-! ## The length-space step in a slice of `R^∞` -/

variable (hI hIn hcompat) in
/-- **The length-space step in a slice of `R^∞`**: if `d(x, y) < s + δ` in the slice of `R^∞`,
some `y₁` has `d(x, y₁) < s` and `d(y₁, y) < δ` (the slice distance is that of the slice manifold
through `x`, `SliceManifold.sliceEDist_eq_riemannianEDistOf`, and DG's length-space step). -/
private theorem exists_mem_sliceBall_of_lt_add_core {x y : (P none).flow.regularPart} {s δ : ℝ}
    (hs : 0 < s) (hδ : 0 < δ)
    (hy : y ∈ (regularSpacetime hI hIn hcompat none).sliceBall x (s + δ)) :
    ∃ y₁ ∈ (regularSpacetime hI hIn hcompat none).sliceBall x s,
      y ∈ (regularSpacetime hI hIn hcompat none).sliceBall y₁ δ := by
  obtain ⟨m, z, hz⟩ := SliceManifold.exists_val_eq x
  obtain ⟨w, hw⟩ := SliceManifold.exists_val_eq_of_sliceEDist_lt_top (hI none) (hIn none)
    (hcompat none) z (y := y) (by rw [hz]; exact hy.2.trans ENNReal.ofReal_lt_top)
  have hd : riemannianEDistOf (SliceManifold.metric (P none).flow _ m) z w <
      ENNReal.ofReal (s + δ) := by
    rw [← SliceManifold.sliceEDist_eq_riemannianEDistOf (hI none) (hIn none) (hcompat none), hz,
      hw]
    exact hy.2
  obtain ⟨u, hzu, huw⟩ := exists_riemannianEDistOf_lt_of_lt_add _ hs hδ hd
  have hut : (((u : (P none).flow.regularPart) : (P none).flow.SpaceTime).time : ℝ) =
      ((x : (P none).flow.SpaceTime).time : ℝ) := u.time_val
  have h1 : (regularSpacetime hI hIn hcompat none).sliceEDist
      ((x : (P none).flow.SpaceTime).time : ℝ) (z : (P none).flow.regularPart)
      (u : (P none).flow.regularPart) < ENNReal.ofReal s := by
    rw [SliceManifold.sliceEDist_eq_riemannianEDistOf (hI none) (hIn none) (hcompat none)]
    exact hzu
  have h2 : (regularSpacetime hI hIn hcompat none).sliceEDist
      ((x : (P none).flow.SpaceTime).time : ℝ) (u : (P none).flow.regularPart)
      (w : (P none).flow.regularPart) < ENNReal.ofReal δ := by
    rw [SliceManifold.sliceEDist_eq_riemannianEDistOf (hI none) (hIn none) (hcompat none)]
    exact huw
  rw [hz] at h1
  rw [hw] at h2
  refine ⟨u, ⟨hut, h1⟩, ⟨hy.1.trans hut.symm, ?_⟩⟩
  rw [show (regularSpacetime hI hIn hcompat none).time (u : (P none).flow.regularPart) =
    ((x : (P none).flow.SpaceTime).time : ℝ) from hut]
  exact h2

/-! ## Convergence of stage points along a further subsequence -/

variable (C J) in
/-- The stage points `ψ′_{φ (μ k)}(p)` converge within `𝔉` to `w`, along `St.sub ∘ φ ∘ μ` (the
form of B4ab's `hbase` and of B6.W's hypothesis). -/
private abbrev StConv (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) (φ μ : ℕ → ℕ)
    (p : ℝ × St.domain) (w : (P none).flow.SpaceTime) : Prop :=
  ∀ ys : ∀ k, (P (some (St.sub (φ (μ k))))).flow.SpaceTime,
    (∀ k (h : ((xs (St.sub (φ (μ k)))).time : ℝ) + p.1 ∈ (St.chart (φ (μ k))).times),
      ys k = (St.chart (φ (μ k))).toSpaceTime (St.toCarrier (φ (μ k)) p.2, ⟨_, h⟩)) →
    (C.reindex (Option.map (St.sub ∘ φ ∘ μ))).PointConvergesWithin
      (fun o => (extend (P := fun o => P (o.map (St.sub ∘ φ ∘ μ))) w ys o).time)
      (fun o => (extend (P := fun o => P (o.map (St.sub ∘ φ ∘ μ))) w ys o).point) J

variable (C J hI hIn hcompat) in
/-- `R*` along the subsequence `θ`, in the flat reindexed form. -/
private abbrev RStarAlong (θ : ℕ → ℕ) : Set (P none).flow.SpaceTime :=
  smoothSet (P := fun o => P (o.map θ)) (C.reindex (Option.map θ)) J (fun o => hI (o.map θ))
    (fun o => hIn (o.map θ)) (fun o => hcompat (o.map θ))

variable (C J) in
/-- The conclusion of B6.W on a compact set `K` of the stage, with radius `rStar`. -/
private abbrev UnifRStar (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) (φ : ℕ → ℕ)
    (K : Set (ℝ × St.domain)) (rStar : ℝ) : Prop :=
  ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ p ∈ K, ∀ z : (P none).flow.SpaceTime, StConv C J St φ ψ p z →
    ∃ hz : z ∈ (P none).flow.regularPart, z ∈ RStarAlong C J hI hIn hcompat (St.sub ∘ φ ∘ ψ) ∧
      ∀ T ∈ Ioc 0 (rStar ^ 2), (∃ s ∈ I none, (z.time : ℝ) + T ≤ s) →
        (regularSpacetime hI hIn hcompat none).IsOpenUnscathed ⟨z, hz⟩ rStar (rStar ^ 2) T ∧
        Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨z, hz⟩ rStar
            (rStar ^ 2) T ⊆ RStarAlong C J hI hIn hcompat (St.sub ∘ φ ∘ ψ)

/-- The stage points at `(0, x′)` are the points `x_{sub k}`, so they converge to `x_∞`. -/
private theorem stConv_center (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r)
    {xInf : (P none).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (h0 : (0 : ℝ) ∈ Icc a b) {φ μ : ℕ → ℕ} (hφ : StrictMono φ) (hμ : StrictMono μ) :
    StConv C J St φ μ (0, ⟨St.center, St.center_mem⟩) xInf := by
  intro ys hys
  obtain rfl : ys = fun k => xs (St.sub (φ (μ k))) := funext fun k => by
    have h' : ((xs (St.sub (φ (μ k)))).time : ℝ) ∈ (St.chart (φ (μ k))).times := by
      simpa only [add_zero] using St.times_mem (φ (μ k)) 0 h0
    rw [hys k (St.times_mem _ 0 h0)]
    exact (congrArg (fun u => (St.chart (φ (μ k))).toSpaceTime
      (St.toCarrier (φ (μ k)) ⟨St.center, St.center_mem⟩, u)) (Subtype.ext (add_zero _))).trans
      (St.center_eq _ h')
  exact (pointConvergesWithin_congr (extend_comp (St.sub ∘ φ ∘ μ) xInf xs) J).mp
    (hconv.comp_strictMono (St.strictMono_sub.comp (hφ.comp hμ)))

/-- Convergence of stage points passes to further subsequences. -/
private theorem stConv_comp (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r)
    {φ μ κ : ℕ → ℕ} (hκ : StrictMono κ) {p : ℝ × St.domain} (hp : p.1 ∈ Icc a b)
    {w : (P none).flow.SpaceTime} (h : StConv C J St φ μ p w) : StConv C J St φ (μ ∘ κ) p w :=
  St.pointConvergesWithin_comp (ns := φ ∘ μ) hκ hp h

/-- The limit of the stage points at `(σ, y)` has time `t(x_∞) + σ`. -/
private theorem stConv_time (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r)
    {xInf : (P none).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (h0 : (0 : ℝ) ∈ Icc a b) {φ μ : ℕ → ℕ} (hφ : StrictMono φ) (hμ : StrictMono μ)
    {p : ℝ × St.domain} (hp : p.1 ∈ Icc a b) {w : (P none).flow.SpaceTime}
    (h : StConv C J St φ μ p w) : (w.time : ℝ) = xInf.time + p.1 := by
  have h1 := St.tendsto_time_of_pointConvergesWithin (ns := φ ∘ μ) (τInf := (w.time : ℝ) - p.1)
    hp (by ring) h
  have h2 := St.tendsto_time_of_pointConvergesWithin (ns := φ ∘ μ) (σ₀ := 0)
    (y₀ := ⟨St.center, St.center_mem⟩) (τInf := (xInf.time : ℝ)) h0 (add_zero _).symm
    (stConv_center (φ := φ) (μ := μ) St hconv h0 hφ hμ)
  linarith [tendsto_nhds_unique h1 h2]

/-- Limits of stage points in `R*` below a time of `I^∞` are unique (B4ab's uniqueness, R4, in
the setting along `St.sub ∘ φ ∘ μ`). -/
private theorem stConv_unique {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {φ μ : ℕ → ℕ} (hφ : StrictMono φ)
    (hμ : StrictMono μ) {p : ℝ × St.domain} (hp : p.1 ∈ Icc a b) {w w' : (P none).flow.SpaceTime}
    (hw : w ∈ RStarAlong C J hI hIn hcompat (St.sub ∘ φ ∘ μ))
    (hw' : w' ∈ RStarAlong C J hI hIn hcompat (St.sub ∘ φ ∘ μ))
    (htop : ∃ s ∈ I none, (w.time : ℝ) < s) (h : StConv C J St φ μ p w)
    (h' : StConv C J St φ μ p w') : w = w' :=
  pointConvergesWithin_unique_of_mem_smoothSet
    (hS.comp_strictMono (St.strictMono_sub.comp (hφ.comp hμ))) (fun _ => hI _) (fun _ => hIn _)
    (fun _ => hcompat _) strictMono_id hw hw' htop
    ((pointConvergesWithin_reindex_map_map_iff (σ := St.sub ∘ φ ∘ μ) (κ := id) w _).2
      (h _ fun _ _ => rfl))
    ((pointConvergesWithin_reindex_map_map_iff (σ := St.sub ∘ φ ∘ μ) (κ := id) w' _).2
      (h' (fun k => (St.chart (φ (μ k))).toSpaceTime
        (St.toCarrier (φ (μ k)) p.2, ⟨_, St.times_mem (φ (μ k)) p.1 hp⟩)) fun _ _ => rfl))

/-- **R5 along a further subsequence**: within-limits move along a worldline segment in `R*` of
the subsequence (B4ab's `pointConvergesWithin_of_survivesTo` on the own stage of
`St.reindex (φ ∘ μ)`). -/
private theorem stConv_of_survivesTo {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {φ μ : ℕ → ℕ} (hφ : StrictMono φ)
    (hμ : StrictMono μ) (y : St.domain) {σ₀ σ₁ τInf : ℝ} (hσ₀ : σ₀ ∈ Ioo a b)
    (hσ₁ : σ₁ ∈ Ioo a b) {w w' : (P none).flow.regularPart}
    (hw : (((w : (P none).flow.SpaceTime)).time : ℝ) = τInf + σ₀)
    (hsurv : (regularSpacetime hI hIn hcompat none).SurvivesTo w (τInf + σ₁) w')
    (hR : ∀ s ∈ uIcc (τInf + σ₀) (τInf + σ₁), ∀ v,
      (regularSpacetime hI hIn hcompat none).SurvivesTo w s v →
        (v : (P none).flow.SpaceTime) ∈ RStarAlong C J hI hIn hcompat (St.sub ∘ φ ∘ μ))
    (htop : ∃ s ∈ I none, τInf + σ₀ < s ∧ τInf + σ₁ < s)
    (hc : StConv C J St φ μ (σ₀, y) w) : StConv C J St φ μ (σ₁, y) w' := by
  intro ys hys
  exact (pointConvergesWithin_reindex_map_map_iff (σ := St.sub ∘ φ ∘ μ) (κ := id ∘ id) _ ys).1
    ((St.reindex (φ ∘ μ) (hφ.comp hμ)).ownStage.pointConvergesWithin_of_survivesTo
      (hS.comp_strictMono (St.strictMono_sub.comp (hφ.comp hμ))) strictMono_id y hσ₀ hσ₁ hw
      hsurv hR htop (fun ys' hys' => (pointConvergesWithin_reindex_map_map_iff
        (σ := St.sub ∘ φ ∘ μ) (κ := id ∘ id) _ ys').2 (hc ys' hys')) ys hys)

/-- **B4ab at time `0` along a further subsequence** (the recentred core
`ParabolicStage.exists_limitIdentification` on the own stage of `St.reindex (φ ∘ μ)`, at
`(0, y₀)`): if the stage points at `(0, y₀)` converge to `z` and `P°(z; ρ, -ε, ε)` is unscathed
and in `R*` along `St.sub ∘ φ ∘ μ`, then along a further `κ` every `y ∈ B(y₀, ρ)` converges at
time `0` to a point `X y` of `B(z, ρ)`, and every point of `B(z, ρ)` is such a limit. -/
private theorem exists_limit_ball_core {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {φ μ : ℕ → ℕ} (hφ : StrictMono φ)
    (hμ : StrictMono μ) (y₀ : St.domain) (z : (P none).flow.regularPart) {τ : ℝ}
    (hz : (((z : (P none).flow.SpaceTime)).time : ℝ) = τ)
    (hc : StConv C J St φ μ (0, y₀) z) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε)
    (hwin : Ioo (-ε) ε ⊆ Ioo a b) (hbot : ∃ s ∈ I none, s ≤ τ - ε)
    (htop : ∃ s ∈ I none, τ + ε ≤ s)
    (hball : ∀ ρ' < ρ, IsCompact (closure (riemannianBallOf (St.limit 0) y₀ ρ')))
    (hU : (regularSpacetime hI hIn hcompat none).IsOpenUnscathed z ρ ε ε)
    (hR : Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd z ρ ε ε ⊆
      RStarAlong C J hI hIn hcompat (St.sub ∘ φ ∘ μ)) :
    ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ X : St.domain → (P none).flow.SpaceTime,
      (∀ y ∈ riemannianBallOf (St.limit 0) y₀ ρ, StConv C J St φ (μ ∘ κ) (0, y) (X y) ∧
        X y ∈ Subtype.val '' (regularSpacetime hI hIn hcompat none).sliceBall z ρ) ∧
      ∀ x ∈ (regularSpacetime hI hIn hcompat none).sliceBall z ρ,
        ∃ y ∈ riemannianBallOf (St.limit 0) y₀ ρ, X y = x := by
  set 𝓢 := regularSpacetime hI hIn hcompat none with h𝓢
  have hθ : StrictMono (φ ∘ μ) := hφ.comp hμ
  have hbot' : ∃ s ∈ I none, s ≤ τ + 0 - ε := by rwa [add_zero]
  have htop' : ∃ s ∈ I none, τ + 0 + ε ≤ s := by rwa [add_zero]
  obtain ⟨κ, hκ, X, -, -, himage, hiso, hb, -⟩ := ParabolicStage.exists_limitIdentification
    (hS.comp_strictMono (St.strictMono_sub.comp hθ)) (St.reindex (φ ∘ μ) hθ).ownStage
    strictMono_id y₀ (σ₀ := 0) (τInf := τ) z (by rw [hz, add_zero])
    (fun ys hys => (pointConvergesWithin_reindex_map_map_iff (σ := St.sub ∘ φ ∘ μ)
      (κ := id ∘ id) _ ys).2 (hc ys hys)) hρ hε hε (by rwa [zero_sub, zero_add]) hbot' htop'
    hball hU hR
  have h0 : (0 : ℝ) ∈ Ioo (0 - ε) (0 + ε) := ⟨by linarith, by linarith⟩
  have hsl : (fun y : St.domain => X (0, y)) '' riemannianBallOf (St.limit 0) y₀ ρ =
      Subtype.val '' 𝓢.openParabolicNbhd z ρ ε ε ∩
        {q | (q.time : ℝ) = τ + 0} :=
    (ParabolicStage.limitIdentification_properties (St.reindex (φ ∘ μ) hθ).ownStage
      himage hiso hR).2.2.2.1 0 h0
  refine ⟨κ, hκ, fun y => X (0, y), fun y hy => ⟨fun ys hys =>
    (pointConvergesWithin_reindex_map_map_iff (σ := St.sub ∘ φ ∘ μ) (κ := id ∘ id ∘ κ) _ ys).1
      (hb (0, y) ⟨h0, hy⟩ ys hys), ?_⟩, fun x hx => ?_⟩
  · obtain ⟨⟨q, hq, hqX⟩, hqt⟩ := hsl.subset ⟨y, hy, rfl⟩
    refine ⟨q, RicciFlowSpacetime.mem_sliceBall_of_mem_openParabolicNbhd_core hq ?_, hqX⟩
    change (((q : (P none).flow.SpaceTime)).time : ℝ) = _
    rw [hqX, show (((X (0, y)).time : ℝ)) = τ + 0 from hqt, add_zero]
    exact hz.symm
  · have hxt : (((x : (P none).flow.SpaceTime)).time : ℝ) = τ + 0 := by
      rw [add_zero, ← hz]; exact hx.1
    have hxP : x ∈ 𝓢.openParabolicNbhd z ρ ε ε := ⟨𝓢.sliceBall_subset_parabolicNbhd hε.le hε.le hx,
      by
        change 𝓢.time x ∈ Ioo (𝓢.time z - ε) (𝓢.time z + ε)
        rw [hx.1]
        constructor <;> linarith⟩
    obtain ⟨y, hy, hyx⟩ := hsl.symm.subset ⟨⟨x, hxP, rfl⟩, hxt⟩
    exact ⟨y, hy, hyx⟩

/-- Uniqueness of limits at a point of a compact set where B6.W applies. -/
private theorem unifRStar_unique {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {xInf : (P none).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (h0 : (0 : ℝ) ∈ Icc a b) (hb : ∃ s ∈ I none, (xInf.time : ℝ) + b < s) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) {K : Set (ℝ × St.domain)} {rStar : ℝ}
    (hK : UnifRStar C J St φ K rStar) {μ : ℕ → ℕ} (hμ : StrictMono μ) {p : ℝ × St.domain}
    (hp : p ∈ K) (hpab : p.1 ∈ Icc a b) {w w' : (P none).flow.SpaceTime}
    (h : StConv C J St φ μ p w) (h' : StConv C J St φ μ p w') : w = w' := by
  obtain ⟨-, hwR, -⟩ := hK μ hμ p hp w h
  obtain ⟨-, hw'R, -⟩ := hK μ hμ p hp w' h'
  obtain ⟨s, hs, hbs⟩ := hb
  exact stConv_unique hS St hφ hμ hpab hwR hw'R
    ⟨s, hs, by rw [stConv_time St hconv h0 hφ hμ hpab h]; linarith [hpab.2]⟩ h h'

/-- **B6.W on a compact set where `v′ > 0`** (TeX l.6266, "the uniformity statement of
Lemma 9.23"), from B6-2's `ParabolicStage.exists_rStar`: the margin `m` of `K` in the window, a
scale `ρ` of W1 (`exists_regularClauses_scale`), the stage's volume bound
(`ParabolicStage.exists_le_regularBallVolume`), and the density bound `v′_min / 2` on `K` from the
locally uniform convergence of the stage densities along every further subsequence; `α` is the
least of these bounds. -/
private theorem unifRStar_of_isCompact {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {xInf : (P none).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J) {Cc : ℝ}
    (hP : ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc)
    (ha0 : a < 0) (hb0 : 0 < b)
    (ha : ∃ s ∈ I none, s < (xInf.time : ℝ) + a) (hb : ∃ s ∈ I none, (xInf.time : ℝ) + b < s)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : ℝ × St.domain → ℝ}
    (hv : ContinuousOn v (Ioo a b ×ˢ univ))
    (hlim : ∀ κ : ℕ → ℕ, StrictMono κ → TendstoLocallyUniformlyOn
      (fun k z => pullFun (St.chart (φ (κ k))) (St.toCarrier (φ (κ k)))
        (nonterminalDensity (hI (some (St.sub (φ (κ k))))) (P (some (St.sub (φ (κ k))))).conjugate)
        (((xs (St.sub (φ (κ k)))).time : ℝ) + z.1, z.2)) v atTop (Ioo a b ×ˢ univ))
    {r' : ℝ} (hr' : r' < r) {K : Set (ℝ × St.domain)} (hK : IsCompact K)
    (hKab : K ⊆ Ioo a b ×ˢ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r')
    (hKpos : ∀ p ∈ K, 0 < v p) :
    ∃ rStar : ℝ, 0 < rStar ∧ UnifRStar C J St φ K rStar := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun _ _ p hp => absurd hp (notMem_empty p)⟩
  obtain ⟨p₀, hp₀, h₀⟩ := hK.exists_isMinOn hne continuous_fst.continuousOn
  obtain ⟨p₁, hp₁, h₁⟩ := hK.exists_isMaxOn hne continuous_fst.continuousOn
  obtain ⟨p₂, hp₂, h₂⟩ := hK.exists_isMinOn hne (hv.mono fun p hp => ⟨(hKab hp).1, mem_univ _⟩)
  have hv₂ := hKpos p₂ hp₂
  set m := min (min (p₀.1 - a) (b - p₁.1)) (min (-a) b) with hmdef
  have hm1 : m ≤ min (p₀.1 - a) (b - p₁.1) := min_le_left _ _
  have hm2 : m ≤ min (-a) b := min_le_right _ _
  have hm : 0 < m := lt_min (lt_min (by linarith [(hKab hp₀).1.1]) (by linarith [(hKab hp₁).1.2]))
    (lt_min (by linarith) hb0)
  have ham : a + m ≤ 0 := by linarith [min_le_left (-a) b]
  have hbm : 0 ≤ b - m := by linarith [min_le_right (-a) b]
  have hKm : ∀ p ∈ K, p.1 ∈ Icc (a + m) (b - m) := fun p hp => by
    have e₀ : p₀.1 ≤ p.1 := h₀ hp
    have e₁ : p.1 ≤ p₁.1 := h₁ hp
    exact ⟨by linarith [min_le_left (p₀.1 - a) (b - p₁.1)],
      by linarith [min_le_right (p₀.1 - a) (b - p₁.1)]⟩
  obtain ⟨ρ, hρ, hρm, hρC, hρr⟩ := exists_regularClauses_scale H Cc a b hm hr'
  obtain ⟨αv, hαv, hev⟩ := St.exists_le_regularBallVolume hS hP ham hbm hm hρ hρr
  have hH1 : (0 : ℝ) < (H : ℝ) + 1 := by positivity
  set α := min (min αv (v p₂ / 2)) (min (min ρ ρ⁻¹) (min ((H : ℝ) + 1)⁻¹ m)) with hαdef
  have hα : 0 < α := lt_min (lt_min hαv (by linarith)) (lt_min (lt_min hρ (inv_pos.2 hρ))
    (lt_min (inv_pos.2 hH1) hm))
  have hα1 : α ≤ αv := (min_le_left _ _).trans (min_le_left _ _)
  have hα2 : α ≤ v p₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hα3 : α ≤ ρ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hα4 : α ≤ ρ⁻¹ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hα5 : α ≤ ((H : ℝ) + 1)⁻¹ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα6 : α ≤ m := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨rStar, hrStar, hW⟩ := St.exists_rStar hS hconv hP ha hb ham hbm hρ hρm hρC hρr hα
    hα3 ((le_inv_comm₀ hα hρ).1 hα4) (by linarith [(le_inv_comm₀ hα hH1).1 hα5]) hα6
  have : LocallyCompactSpace St.domain := Manifold.locallyCompact_of_finiteDimensional (𝓡 St.dim)
  refine ⟨rStar, hrStar, fun ψ hψ p hp z hz => ?_⟩
  have hφψ : StrictMono (φ ∘ ψ) := hφ.comp hψ
  have hpm := hKm p hp
  have hpI : p.1 ∈ Icc a b := ⟨by linarith [hpm.1], by linarith [hpm.2]⟩
  have hU := (tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_Ioo.prod isOpen_univ)).1
    (hlim ψ hψ) K (fun q hq => ⟨(hKab hq).1, mem_univ _⟩) hK
  refine hW (φ ∘ ψ) hφψ p.1 hpm p.2 (hKab hp).2 z (fun k => (St.chart (φ (ψ k))).toSpaceTime
      (St.toCarrier (φ (ψ k)) p.2, ⟨_, St.times_mem (φ (ψ k)) p.1 hpI⟩)) (fun _ _ => rfl)
    (hz _ fun _ _ => rfl) ((ENNReal.ofReal_le_ofReal hα1).trans (le_liminf_of_le
      (by isBoundedDefault) ((hφψ.tendsto_atTop.eventually hev).mono fun k hk => by
        obtain ⟨_, hk⟩ := hk p.1 hpm p.2 (hKab hp).2
        exact hk))) ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hU (v p₂ / 2) (by linarith)] with k hk
  have h1 := hk p hp
  have e : pullFun (St.chart (φ (ψ k))) (St.toCarrier (φ (ψ k)))
      (nonterminalDensity (hI (some (St.sub (φ (ψ k))))) (P (some (St.sub (φ (ψ k))))).conjugate)
      (((xs (St.sub (φ (ψ k)))).time : ℝ) + p.1, p.2) =
      nonterminalDensity (hI (some (St.sub (φ (ψ k))))) (P (some (St.sub (φ (ψ k))))).conjugate
        ((St.chart (φ (ψ k))).toSpaceTime
          (St.toCarrier (φ (ψ k)) p.2, ⟨_, St.times_mem (φ (ψ k)) p.1 hpI⟩)) :=
    dite_eq_left (St.times_mem (φ (ψ k)) p.1 hpI)
  rw [Real.dist_eq, e] at h1
  have h2 : v p₂ ≤ v p := h₂ hp
  have h3 : α ≤ nonterminalDensity (hI (some (St.sub (φ (ψ k)))))
      (P (some (St.sub (φ (ψ k))))).conjugate ((St.chart (φ (ψ k))).toSpaceTime
        (St.toCarrier (φ (ψ k)) p.2, ⟨_, St.times_mem (φ (ψ k)) p.1 hpI⟩)) := by
    linarith [(abs_lt.1 h1).2]
  exact h3

/-- **B6.C, with B6.W as a hypothesis.** The open–closed argument of the proof of Theorem 9.24
on one stage; see `ParabolicStage.exists_unscathed_of_pos`. `hW` is the conclusion of B6.W on
every compact set of the stage window where `v′ > 0`. -/
private theorem exists_unscathed_core {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {xInf : (P none).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (hx : xInf ∈ (P none).flow.regularPart) (ha0 : a < 0) (hb0 : 0 < b)
    (ha : ∃ s ∈ I none, s < (xInf.time : ℝ) + a) (hb : ∃ s ∈ I none, (xInf.time : ℝ) + b < s)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : ℝ × St.domain → ℝ}
    {r' Ts : ℝ}
    (hW : ∀ K : Set (ℝ × St.domain), IsCompact K →
      K ⊆ Ioo a b ×ˢ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r' →
      (∀ p ∈ K, 0 < v p) → ∃ rStar : ℝ, 0 < rStar ∧ UnifRStar C J St φ K rStar)
    (hr' : r' < r) (hTs0 : 0 < Ts) (hTsb : Ts ≤ b)
    (hpos : ∀ σ ∈ Ioo a Ts, ∀ y ∈ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r',
      0 < v (σ, y))
    {D₁ T₁m : ℝ} (hD₁ : 0 < D₁) (hD₁r : D₁ < r') (hT₁m : 0 < T₁m) (haT : a < -T₁m) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      (regularSpacetime hI hIn hcompat none).IsOpenUnscathed ⟨xInf, hx⟩ D₁ T₁m Ts ∧
      Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, hx⟩ D₁ T₁m
          Ts ⊆ RStarAlong C J hI hIn hcompat (St.sub ∘ φ ∘ ψ) := by
  classical
  set 𝓢 := regularSpacetime hI hIn hcompat none with h𝓢
  set x' : St.domain := ⟨St.center, St.center_mem⟩ with hx'
  have h0 : (0 : ℝ) ∈ Icc a b := ⟨ha0.le, hb0.le⟩
  have hb' := hb
  obtain ⟨sa, hsa, hsal⟩ := ha
  obtain ⟨sb, hsb, hsbl⟩ := hb
  have hTimes : ∀ σ ∈ Ioo a b, (xInf.time : ℝ) + σ ∈ (P none).times := fun σ hσ =>
    hS.fullyDefined none ((hS.ordConnected none).out hsa hsb
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
  have e0 : 𝓢.time ⟨xInf, hx⟩ = (xInf.time : ℝ) := rfl
  /- metric facts on the stage balls at time `0` -/
  have hmem : ∀ (c : St.domain) (ρ : ℝ), 0 < ρ → c ∈ riemannianBallOf (St.limit 0) c ρ :=
    fun c ρ hρ => by
      change riemannianEDistOf _ c c < _
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.2 hρ
  have hmono : ∀ (c : St.domain) (ρ ρ' : ℝ), ρ ≤ ρ' →
      riemannianBallOf (St.limit 0) c ρ ⊆ riemannianBallOf (St.limit 0) c ρ' :=
    fun c ρ ρ' h y hy => lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal h)
  have htri : ∀ (c y : St.domain) (R ρ : ℝ), 0 ≤ R → 0 ≤ ρ →
      riemannianEDistOf (St.limit 0) x' c ≤ ENNReal.ofReal R →
      y ∈ riemannianBallOf (St.limit 0) c ρ → y ∈ riemannianBallOf (St.limit 0) x' (R + ρ) :=
    fun c y R ρ hR hρ hc hy => calc
      riemannianEDistOf (St.limit 0) x' y ≤
          riemannianEDistOf (St.limit 0) x' c + riemannianEDistOf (St.limit 0) c y :=
        riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal R + ENNReal.ofReal ρ :=
        ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hc) hc hy
      _ = ENNReal.ofReal (R + ρ) := (ENNReal.ofReal_add hR hρ).symm
  have hclb : ∀ R : ℝ, ∀ y ∈ closure (riemannianBallOf (St.limit 0) x' R),
      riemannianEDistOf (St.limit 0) x' y ≤ ENNReal.ofReal R := fun R =>
    closure_minimal (fun z (hz : z ∈ riemannianBallOf (St.limit 0) x' R) =>
      show riemannianEDistOf (St.limit 0) x' z ≤ ENNReal.ofReal R from le_of_lt hz)
      (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
  have hcl : ∀ R R' : ℝ, R < R' → 0 < R' → closure (riemannianBallOf (St.limit 0) x' R) ⊆
      riemannianBallOf (St.limit 0) x' R' := fun R R' h h' y hy =>
    lt_of_le_of_lt (hclb R y hy) ((ENNReal.ofReal_lt_ofReal_iff h').2 h)
  have hcpt : ∀ R < r, IsCompact (closure (riemannianBallOf (St.limit 0) x' R)) :=
    fun R hR => (St.ball R hR).1
  have hball_of : ∀ (c : St.domain) (ρ R : ℝ), R < r →
      riemannianBallOf (St.limit 0) c ρ ⊆ riemannianBallOf (St.limit 0) x' R →
      ∀ ρ' < ρ, IsCompact (closure (riemannianBallOf (St.limit 0) c ρ')) :=
    fun c ρ R hR hsub ρ' hρ' => (hcpt R hR).of_isClosed_subset isClosed_closure
      (closure_mono ((hmono c ρ' ρ hρ'.le).trans hsub))
  /- the radii -/
  obtain ⟨D₂, hD₁₂, hD₂r'⟩ := exists_between hD₁r
  obtain ⟨D₃, hD₁₃, hD₃₂⟩ := exists_between hD₁₂
  have hD₂r : D₂ < r := hD₂r'.trans hr'
  have hD₃r : D₃ < r := hD₃₂.trans hD₂r
  have hD₃D₂ : closure (riemannianBallOf (St.limit 0) x' D₃) ⊆
      riemannianBallOf (St.limit 0) x' D₂ := hcl D₃ D₂ hD₃₂ (by linarith)
  have hD₃cl : riemannianBallOf (St.limit 0) x' D₃ ⊆
      closure (riemannianBallOf (St.limit 0) x' D₂) := (hmono x' D₃ D₂ hD₃₂.le).trans subset_closure
  /- B6.W at time `0` on `K_A = {0} × B̄(x′, D₂)` -/
  obtain ⟨rA, hrA, hWA⟩ := hW ({0} ×ˢ closure (riemannianBallOf (St.limit 0) x' D₂))
    (isCompact_singleton.prod (hcpt D₂ hD₂r))
    (fun p hp => ⟨by rw [mem_singleton_iff.1 hp.1]; exact ⟨ha0, hb0⟩,
      hcl D₂ r' hD₂r' (by linarith) hp.2⟩)
    (fun p hp => by
      rw [show p = (0, p.2) from Prod.ext (mem_singleton_iff.1 hp.1) rfl]
      exact hpos 0 ⟨ha0, hTs0⟩ p.2 (hcl D₂ r' hD₂r' (by linarith) hp.2))
  set εA := min (rA ^ 2) (min (-a) b) with hεAdef
  have hεA : 0 < εA := lt_min (pow_pos hrA 2) (lt_min (by linarith) hb0)
  have hεA1 : εA ≤ rA ^ 2 := min_le_left _ _
  have hεA2 : εA ≤ -a := (min_le_right _ _).trans (min_le_left _ _)
  have hεA3 : εA ≤ b := (min_le_right _ _).trans (min_le_right _ _)
  have huA : ∀ μ : ℕ → ℕ, StrictMono μ → ∀ y ∈ closure (riemannianBallOf (St.limit 0) x' D₂),
      ∀ w w', StConv C J St φ μ (0, y) w → StConv C J St φ μ (0, y) w' → w = w' :=
    fun μ hμ y hy w w' h h' => unifRStar_unique hS St hconv h0 hb' hφ hWA hμ (p := (0, y))
      ⟨mem_singleton 0, hy⟩ h0 h h'
  /- B4ab at time `0` at the points of `B̄(x′, D₂)`, along any further subsequence -/
  have hloc0 : ∀ μ : ℕ → ℕ, StrictMono μ → ∀ c ∈ closure (riemannianBallOf (St.limit 0) x' D₂),
      ∀ w, StConv C J St φ μ (0, c) w → ∀ ρ, 0 < ρ → ρ ≤ rA →
      (∀ ρ' < ρ, IsCompact (closure (riemannianBallOf (St.limit 0) c ρ'))) →
      ∃ hw : w ∈ (P none).flow.regularPart, ∃ κ : ℕ → ℕ, StrictMono κ ∧
        ∃ X : St.domain → (P none).flow.SpaceTime,
          (∀ y ∈ riemannianBallOf (St.limit 0) c ρ, StConv C J St φ (μ ∘ κ) (0, y) (X y) ∧
            X y ∈ Subtype.val '' 𝓢.sliceBall ⟨w, hw⟩ ρ) ∧
          ∀ q ∈ 𝓢.sliceBall ⟨w, hw⟩ ρ, ∃ y ∈ riemannianBallOf (St.limit 0) c ρ, X y = q := by
    intro μ hμ c hc w hcw ρ hρ hρA hball
    obtain ⟨hw, -, hWw⟩ := hWA μ hμ (0, c) ⟨mem_singleton 0, hc⟩ w hcw
    have hwt : (w.time : ℝ) = xInf.time := (stConv_time St hconv h0 hφ hμ (p := (0, c)) h0
      hcw).trans (add_zero _)
    obtain ⟨hU, hR⟩ := hWw εA ⟨hεA, hεA1⟩ ⟨sb, hsb, by rw [hwt]; linarith⟩
    obtain ⟨κ, hκ, X, hX, hon⟩ := exists_limit_ball_core hS St hφ hμ c ⟨w, hw⟩ hwt hcw hρ hεA
      (Ioo_subset_Ioo (by linarith) hεA3) ⟨sa, hsa, by linarith⟩ ⟨sb, hsb, by linarith⟩ hball
      (hU.mono hρA hεA1)
      ((image_mono (RicciFlowSpacetime.openParabolicNbhd_mono hρA hεA1)).trans hR)
    exact ⟨hw, κ, hκ, X, hX, hon⟩
  /- (A) the open–closed step at time `0`: every point of `B(x′, D₂)` converges along a further
  subsequence of every subsequence -/
  set ρ₁ := min rA ((r - D₂) / 2) with hρ₁def
  have hρ₁ : 0 < ρ₁ := lt_min hrA (by linarith)
  have hρ₁A : ρ₁ ≤ rA := min_le_left _ _
  have hballA : ∀ y ∈ riemannianBallOf (St.limit 0) x' D₂,
      ∀ ρ' < ρ₁, IsCompact (closure (riemannianBallOf (St.limit 0) y ρ')) := fun y hy =>
    hball_of y ρ₁ (D₂ + ρ₁) (by linarith [min_le_right rA ((r - D₂) / 2)])
      (fun z hz => htri y z D₂ ρ₁ (by linarith) hρ₁.le (le_of_lt hy) hz)
  have hG : riemannianBallOf (St.limit 0) x' D₂ ⊆ {y | ∀ μ : ℕ → ℕ, StrictMono μ →
      ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ w, StConv C J St φ (μ ∘ κ) (0, y) w} := by
    refine subset_of_isPreconnected_core (St.ball D₂ hD₂r).2
      (fun c => riemannianBallOf (St.limit 0) c ρ₁)
      (fun c => LocalFlowLimitAdapter.isOpen_riemannianBallOf _ _ _) (fun c => hmem c ρ₁ hρ₁)
      (fun c y h => ?_) ⟨x', hmem x' D₂ (by linarith), fun μ hμ =>
        ⟨id, strictMono_id, xInf, stConv_center St hconv h0 hφ (hμ.comp strictMono_id)⟩⟩ ?_
    · change riemannianEDistOf _ y c < _
      rw [riemannianEDistOf_comm]
      exact h
    · intro y hy hyG y'' _ hy'' μ hμ
      obtain ⟨κ₁, hκ₁, w, hw⟩ := hyG μ hμ
      obtain ⟨_, κ₂, hκ₂, X, hX, -⟩ := hloc0 (μ ∘ κ₁) (hμ.comp hκ₁) y (subset_closure hy) w hw ρ₁
        hρ₁ hρ₁A (hballA y hy)
      exact ⟨κ₁ ∘ κ₂, hκ₁.comp hκ₂, X y'', (hX y'' hy'').1⟩
  /- (A) one subsequence `ψ` for `B̄(x′, D₃)`: a finite cover by `ρ₁`-balls -/
  obtain ⟨F, hFc, hFcov⟩ := (hcpt D₃ hD₃r).elim_nhds_subcover
    (fun c => riemannianBallOf (St.limit 0) c ρ₁)
    (fun c _ => (LocalFlowLimitAdapter.isOpen_riemannianBallOf _ _ _).mem_nhds (hmem c ρ₁ hρ₁))
  have hA2 : ∀ F' : Finset St.domain, (∀ c ∈ F', c ∈ riemannianBallOf (St.limit 0) x' D₂) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ c ∈ F', ∀ y ∈ riemannianBallOf (St.limit 0) c ρ₁,
        ∃ w, StConv C J St φ ψ (0, y) w := by
    intro F'
    induction F' using Finset.induction_on with
    | empty => exact fun _ => ⟨id, strictMono_id, fun c hc => (Finset.notMem_empty c hc).elim⟩
    | @insert c F' _ ih =>
      intro hF
      obtain ⟨ψ₁, hψ₁, h₁⟩ := ih fun c' hc' => hF c' (Finset.mem_insert_of_mem hc')
      have hc := hF c (Finset.mem_insert_self c F')
      obtain ⟨κ₂, hκ₂, w, hw⟩ := hG hc ψ₁ hψ₁
      obtain ⟨_, κ₃, hκ₃, X, hX, -⟩ := hloc0 (ψ₁ ∘ κ₂) (hψ₁.comp hκ₂) c (subset_closure hc) w hw
        ρ₁ hρ₁ hρ₁A (hballA c hc)
      refine ⟨ψ₁ ∘ κ₂ ∘ κ₃, hψ₁.comp (hκ₂.comp hκ₃), fun c' hc' y hy => ?_⟩
      rcases Finset.mem_insert.1 hc' with rfl | hc'
      · exact ⟨X y, (hX y hy).1⟩
      · obtain ⟨w', hw'⟩ := h₁ c' hc' y hy
        exact ⟨w', stConv_comp St (hκ₂.comp hκ₃) h0 hw'⟩
  obtain ⟨ψ, hψ, hψc⟩ := hA2 F fun c hc => hD₃D₂ (hFc c hc)
  have : Nonempty (P none).flow.regularPart := ⟨⟨xInf, hx⟩⟩
  have hconvψ : ∀ y ∈ closure (riemannianBallOf (St.limit 0) x' D₃),
      ∃ w : (P none).flow.regularPart, StConv C J St φ ψ (0, y) w := fun y hy => by
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 (hFcov hy)
    obtain ⟨w, hw⟩ := hψc c hc y hyc
    obtain ⟨hwR, -, -⟩ := hWA ψ hψ (0, y) ⟨mem_singleton 0, subset_closure (hD₃D₂ hy)⟩ w hw
    exact ⟨⟨w, hwR⟩, hw⟩
  choose! χ hχ using hconvψ
  have hχt : ∀ y ∈ closure (riemannianBallOf (St.limit 0) x' D₃), 𝓢.time (χ y) = xInf.time :=
    fun y hy => (stConv_time St hconv h0 hφ hψ (p := (0, y)) h0 (hχ y hy)).trans (add_zero _)
  have hχx' : χ x' = ⟨xInf, hx⟩ := Subtype.ext (huA ψ hψ x' (subset_closure (hmem x' D₂
    (by linarith))) _ _ (hχ x' (subset_closure (hmem x' D₃ (by linarith))))
    (stConv_center St hconv h0 hφ hψ))
  /- B4ab at time `0` along `ψ`, identified with `χ` by uniqueness -/
  have hlocψ : ∀ c ∈ riemannianBallOf (St.limit 0) x' D₃, ∀ ρ, 0 < ρ → ρ ≤ rA →
      riemannianBallOf (St.limit 0) c ρ ⊆ riemannianBallOf (St.limit 0) x' D₃ →
      (∀ y ∈ riemannianBallOf (St.limit 0) c ρ, χ y ∈ 𝓢.sliceBall (χ c) ρ) ∧
        ∀ q ∈ 𝓢.sliceBall (χ c) ρ, ∃ y ∈ riemannianBallOf (St.limit 0) c ρ, χ y = q := by
    intro c hc ρ hρ hρA hsub
    obtain ⟨_, κ, hκ, X, hX, hon⟩ := hloc0 ψ hψ c (hD₃cl hc) _ (hχ c (subset_closure hc)) ρ hρ
      hρA (hball_of c ρ D₃ hD₃r hsub)
    have heq : ∀ y ∈ riemannianBallOf (St.limit 0) c ρ, X y = χ y := fun y hy =>
      huA (ψ ∘ κ) (hψ.comp hκ) y (hD₃cl (hsub hy)) _ _ (hX y hy).1
        (stConv_comp St hκ h0 (hχ y (subset_closure (hsub hy))))
    refine ⟨fun y hy => ?_, fun q hq => ?_⟩
    · obtain ⟨q, hq, hqX⟩ := (hX y hy).2
      rw [heq y hy] at hqX
      exact (Subtype.ext hqX : q = χ y) ▸ hq
    · obtain ⟨y, hy, hyq⟩ := hon q hq
      exact ⟨y, hy, Subtype.ext ((heq y hy).symm.trans hyq)⟩
  /- (C) the radius induction in `R^∞`: `B(x_∞, ρ) ⊆ χ(B(x′, ρ))` -/
  set δ := min rA (D₃ - D₁) / 4 with hδdef
  have hδ : 0 < δ := div_pos (lt_min hrA (by linarith)) (by norm_num)
  have hδA : δ < rA := by have := min_le_left rA (D₃ - D₁); linarith
  have hδD : D₁ + δ ≤ D₃ := by have := min_le_right rA (D₃ - D₁); linarith
  have hInv : ∀ n : ℕ, ∀ ρ, 0 < ρ → ρ ≤ (n + 1) * δ → ρ ≤ D₃ →
      ∀ q ∈ 𝓢.sliceBall ⟨xInf, hx⟩ ρ, ∃ y ∈ riemannianBallOf (St.limit 0) x' ρ, χ y = q := by
    intro n
    induction n with
    | zero =>
      intro ρ hρ hρn hρD q hq
      have h := (hlocψ x' (hmem x' D₃ (by linarith)) ρ hρ
        (by simp only [Nat.cast_zero, zero_add, one_mul] at hρn; linarith)
        (hmono x' ρ D₃ hρD)).2
      rw [hχx'] at h
      exact h q hq
    | succ n ih =>
      intro ρ hρ hρn hρD q hq
      by_cases hle : ρ ≤ (n + 1) * δ
      · exact ih ρ hρ hle hρD q hq
      push Not at hle
      have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
      have hρ₀ : 0 < ρ - δ := by nlinarith [mul_nonneg hn0 hδ.le]
      have hρn' : ρ - δ ≤ (n + 1) * δ := by push_cast at hρn; linarith
      obtain ⟨q₁, hq₁, hqq₁⟩ := exists_mem_sliceBall_of_lt_add_core hI hIn hcompat hρ₀ hδ
        (by rwa [sub_add_cancel])
      obtain ⟨y₁, hy₁, hy₁q⟩ := ih (ρ - δ) hρ₀ hρn' (by linarith) q₁ hq₁
      have hsub : riemannianBallOf (St.limit 0) y₁ δ ⊆ riemannianBallOf (St.limit 0) x' ρ :=
        fun y hy => by
          have := htri y₁ y (ρ - δ) δ hρ₀.le hδ.le (le_of_lt hy₁) hy
          rwa [sub_add_cancel] at this
      have h := (hlocψ y₁ (hmono x' (ρ - δ) D₃ (by linarith) hy₁) δ hδ hδA.le
        (hsub.trans (hmono x' ρ D₃ hρD))).2
      rw [hy₁q] at h
      obtain ⟨y, hy, hyq⟩ := h q hqq₁
      exact ⟨y, hsub hy, hyq⟩
  have hInvD₁ : ∀ q ∈ 𝓢.sliceBall ⟨xInf, hx⟩ D₁,
      ∃ y ∈ riemannianBallOf (St.limit 0) x' D₁, χ y = q := by
    obtain ⟨n, hn⟩ := exists_nat_ge (D₁ / δ)
    refine hInv n D₁ hD₁ ?_ hD₁₃.le
    rw [div_le_iff₀ hδ] at hn
    nlinarith
  /- relative compactness of `B(x_∞, D′)`, `D′ < D₁`: a finite cover by `δ`-balls -/
  obtain ⟨F₂, hF₂c, hF₂cov⟩ := (hcpt D₁ (hD₁r.trans hr')).elim_nhds_subcover
    (fun c => riemannianBallOf (St.limit 0) c δ)
    (fun c _ => (LocalFlowLimitAdapter.isOpen_riemannianBallOf _ _ _).mem_nhds (hmem c δ hδ))
  have hF₂ : ∀ c ∈ F₂, c ∈ riemannianBallOf (St.limit 0) x' D₃ ∧
      riemannianBallOf (St.limit 0) c δ ⊆ riemannianBallOf (St.limit 0) x' D₃ := fun c hc =>
    ⟨hcl D₁ D₃ hD₁₃ (by linarith) (hF₂c c hc), fun y hy =>
      hmono x' (D₁ + δ) D₃ hδD (htri c y D₁ δ hD₁.le hδ.le (hclb D₁ c (hF₂c c hc)) hy)⟩
  have hcptc : ∀ c ∈ F₂, IsCompact (closure (((↑) : 𝓢.slice (𝓢.time ⟨xInf, hx⟩) →
      (P none).flow.regularPart) ⁻¹' 𝓢.sliceBall (χ c) δ)) := fun c hc => by
    have hcK := subset_closure (hF₂ c hc).1
    obtain ⟨hz, -, hWc⟩ := hWA ψ hψ (0, c) ⟨mem_singleton 0, hD₃cl (hF₂ c hc).1⟩ _ (hχ c hcK)
    have h1 := (hWc εA ⟨hεA, hεA1⟩ ⟨sb, hsb, by
      rw [show (((χ c : (P none).flow.regularPart) : (P none).flow.SpaceTime).time : ℝ) =
        xInf.time from hχt c hcK]; linarith⟩).1.1 δ hδA
    have e : 𝓢.time ⟨_, hz⟩ = 𝓢.time ⟨xInf, hx⟩ := hχt c hcK
    rw [e] at h1
    exact h1
  have hcl1 : ∀ D' < D₁, IsCompact (closure (((↑) : 𝓢.slice (𝓢.time ⟨xInf, hx⟩) →
      (P none).flow.regularPart) ⁻¹' 𝓢.sliceBall ⟨xInf, hx⟩ D')) := by
    intro D' hD'
    refine (F₂.isCompact_biUnion hcptc).of_isClosed_subset isClosed_closure ?_
    rw [← Finset.closure_biUnion]
    refine closure_mono fun q hq => ?_
    obtain ⟨y, hy, hyq⟩ := hInvD₁ q (𝓢.sliceBall_mono _ hD'.le hq)
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 (hF₂cov (subset_closure hy))
    refine mem_iUnion₂.2 ⟨c, hc, ?_⟩
    change (q : (P none).flow.regularPart) ∈ 𝓢.sliceBall (χ c) δ
    rw [← hyq]
    exact (hlocψ c (hF₂ c hc).1 δ hδ hδA.le (hF₂ c hc).2).1 y hyc
  /- (B) along the worldlines `σ ↦ (σ, y)`, by B6.W on `K_B` and R5, with no new subsequence -/
  have hB : ∀ y ∈ riemannianBallOf (St.limit 0) x' D₃, ∀ σ ∈ Ioo (-T₁m) Ts,
      ∃ w : (P none).flow.regularPart, 𝓢.SurvivesTo (χ y) ((xInf.time : ℝ) + σ) w ∧
        (w : (P none).flow.SpaceTime) ∈ RStarAlong C J hI hIn hcompat (St.sub ∘ φ ∘ ψ) := by
    intro y hy σ hσ
    obtain ⟨T'', hT''σ, hT''Ts⟩ := exists_between (max_lt hσ.2 hTs0)
    have hσT'' : σ < T'' := (le_max_left σ 0).trans_lt hT''σ
    have hT''0 : 0 < T'' := (le_max_right σ 0).trans_lt hT''σ
    have hyK : y ∈ closure (riemannianBallOf (St.limit 0) x' D₃) := subset_closure hy
    have hKBab : ∀ p ∈ Icc (-T₁m) T'' ×ˢ closure (riemannianBallOf (St.limit 0) x' D₃),
        p.1 ∈ Ioo a b := fun p hp => ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    obtain ⟨rB, hrB, hWB⟩ := hW (Icc (-T₁m) T'' ×ˢ closure (riemannianBallOf (St.limit 0) x' D₃))
      (isCompact_Icc.prod (hcpt D₃ hD₃r))
      (fun p hp => ⟨hKBab p hp, hcl D₃ r' (hD₃₂.trans hD₂r') (by linarith) hp.2⟩)
      (fun p hp => hpos p.1 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ p.2
        (hcl D₃ r' (hD₃₂.trans hD₂r') (by linarith) hp.2))
    set TB := min (rB ^ 2) (b - T'') with hTBdef
    have hTB : 0 < TB := lt_min (pow_pos hrB 2) (by linarith)
    have hTB1 : TB ≤ rB ^ 2 := min_le_left _ _
    have hTB2 : TB ≤ b - T'' := min_le_right _ _
    have hGall : Icc (-T₁m) T'' ⊆ {s | ∃ w : (P none).flow.regularPart,
        𝓢.SurvivesTo (χ y) ((xInf.time : ℝ) + s) w ∧ StConv C J St φ ψ (s, y) w} := by
      refine subset_of_isPreconnected_core isPreconnected_Icc (fun s => Metric.ball s TB)
        (fun _ => Metric.isOpen_ball) (fun _ => Metric.mem_ball_self hTB)
        (fun _ _ h => Metric.mem_ball_comm.1 h) ⟨0, ⟨by linarith, hT''0.le⟩, χ y,
          by rw [add_zero, ← hχt y hyK]; exact 𝓢.survivesTo_self _, hχ y hyK⟩ ?_
      rintro σ₁ hσ₁ ⟨w₁, hs₁, hc₁⟩ σ₂ hσ₂ hσ₁₂
      have hp₁ : (σ₁, y) ∈ Icc (-T₁m) T'' ×ˢ closure (riemannianBallOf (St.limit 0) x' D₃) :=
        ⟨hσ₁, hyK⟩
      have hσ₁ab : σ₁ ∈ Ioo a b := hKBab _ hp₁
      have hσ₂ab : σ₂ ∈ Ioo a b := hKBab (σ₂, y) ⟨hσ₂, hyK⟩
      obtain ⟨hz, -, hWw⟩ := hWB ψ hψ _ hp₁ _ hc₁
      have hwt : (((w₁ : (P none).flow.SpaceTime)).time : ℝ) = xInf.time + σ₁ :=
        stConv_time St hconv h0 hφ hψ (p := (σ₁, y)) (Ioo_subset_Icc_self hσ₁ab) hc₁
      have e : 𝓢.time ⟨_, hz⟩ = xInf.time + σ₁ := hwt
      obtain ⟨hU, hR⟩ := hWw TB ⟨hTB, hTB1⟩ ⟨sb, hsb, by rw [hwt]; linarith [hσ₁.2]⟩
      have hd := abs_lt.1 (show |σ₂ - σ₁| < TB from (Real.dist_eq σ₂ σ₁) ▸ hσ₁₂)
      have hsw : ∀ s ∈ uIcc ((xInf.time : ℝ) + σ₁) (xInf.time + σ₂),
          (xInf.time : ℝ) + σ₁ - TB < s ∧ s < xInf.time + σ₁ + TB := fun s hs => by
        rcases mem_uIcc.1 hs with h | h <;> constructor <;> linarith [h.1, h.2, hd.1, hd.2]
      obtain ⟨w₂, hs₂⟩ := hU.2 _ (𝓢.mem_sliceBall_self hrB)
        ⟨⟨by rw [e]; linarith [hd.1], by rw [e]; linarith [hd.2]⟩, hTimes σ₂ hσ₂ab⟩
      refine ⟨w₂, hs₁.trans_core hs₂, stConv_of_survivesTo hS St hφ hψ y hσ₁ab hσ₂ab hwt hs₂
        (fun s hs u hu => hR ⟨u, ⟨𝓢.mem_parabolicNbhd.2 ⟨_, 𝓢.mem_sliceBall_self hrB, s,
          ⟨by rw [e]; linarith [(hsw s hs).1], by rw [e]; linarith [(hsw s hs).2]⟩, hu⟩, ?_⟩,
          rfl⟩) ⟨sb, hsb, by linarith [hσ₁.2], by linarith [hσ₂.2]⟩ hc₁⟩
      change 𝓢.time u ∈ Ioo (𝓢.time ⟨_, hz⟩ - rB ^ 2) (𝓢.time ⟨_, hz⟩ + TB)
      rw [hu.time_eq, e]
      exact ⟨by linarith [(hsw s hs).1], (hsw s hs).2⟩
    obtain ⟨w, hsurv, hc⟩ := hGall ⟨hσ.1.le, hσT''.le⟩
    exact ⟨w, hsurv, (hWB ψ hψ (σ, y) ⟨⟨hσ.1.le, hσT''.le⟩, hyK⟩ w hc).2.1⟩
  /- (D) assemble -/
  refine ⟨ψ, hψ, ⟨hcl1, fun q hq t ht => ?_⟩, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hInvD₁ q hq
    obtain ⟨w, hsurv, -⟩ := hB y (hmono x' D₁ D₃ hD₁₃.le hy) (t - xInf.time)
      ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩
    rw [show (xInf.time : ℝ) + (t - xInf.time) = t by ring] at hsurv
    exact hsurv.mem_survivalTimes
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨q₀, hq₀, t, -, hq₀q⟩ := 𝓢.mem_parabolicNbhd.1 hq.1
    obtain ⟨y, hy, rfl⟩ := hInvD₁ q₀ hq₀
    have htq : 𝓢.time q = t := hq₀q.time_eq
    have hqt : 𝓢.time q ∈ Ioo (𝓢.time ⟨xInf, hx⟩ - T₁m) (𝓢.time ⟨xInf, hx⟩ + Ts) := hq.2
    rw [htq, e0] at hqt
    obtain ⟨w, hsurv, hwR⟩ := hB y (hmono x' D₁ D₃ hD₁₃.le hy) (t - xInf.time)
      ⟨by linarith [hqt.1], by linarith [hqt.2]⟩
    rw [show (xInf.time : ℝ) + (t - xInf.time) = t by ring] at hsurv
    rw [hq₀q.unique hsurv]
    exact hwR

/-- **B6.C: the open–closed argument on one stage** (Bamler 2023, Theorem 9.24, TeX l.6266: "by
iterating Claim 9.24.1 and the uniformity statement of Lemma 9.23"). Let `St` be a parabolic stage
of `x_i → x_∞` (`x_∞` regular) with window `[a, b] ∋ 0` that has room in `I^∞` (`ha`, `hb`), and
let `v′`, smooth on `(a, b) × domain`, be the locally uniform limit of the stage densities along
`φ ∘ κ` for every `κ`. If `v′ > 0` on `(a, T_s) × B_{g′_0}(x′, r′)` with `r′ < r` and
`0 < T_s ≤ b`, then for every `D₁ ∈ (0, r′)` and `T₁⁻ > 0` with `a < -T₁⁻`, along a further
subsequence `φ ∘ ψ`, `P°(x_∞; D₁, -T₁⁻, T_s)` is unscathed in `R^∞` and lies in `R*` of
`St.sub ∘ φ ∘ ψ`. Route (M-B6-1, see the module docstring): (A) at `σ = 0` the open–closed
argument with B6.W's uniform `r_*` and B4ab's core on the own stage, and a finite cover for one
`ψ`; (C) the radius induction in `R^∞` with the length-space step and uniqueness of
within-limits; (B) along the worldlines by B6.W and R5, with no new subsequence. -/
theorem ParabolicStage.exists_unscathed_of_pos {H : ℝ≥0} (hS : Setting P C J H)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) {xInf : (P none).flow.SpaceTime}
    (hconv : C.PointConvergesWithin (fun o => (extend xInf xs o).time)
      (fun o => (extend xInf xs o).point) J)
    (hx : xInf ∈ (P none).flow.regularPart) {Cc : ℝ}
    (hP : ∀ᶠ n in atTop, ∃ h : xs n ∈ (P (some n)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some n)).IsOpenUnscathed ⟨xs n, h⟩ D Tm Tp ∧
      (regularSpacetime hI hIn hcompat (some n)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some n)).openParabolicNbhd ⟨xs n, h⟩ D Tm Tp) Cc)
    (ha0 : a < 0) (hb0 : 0 < b)
    (ha : ∃ s ∈ I none, s < (xInf.time : ℝ) + a) (hb : ∃ s ∈ I none, (xInf.time : ℝ) + b < s)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : ℝ × St.domain → ℝ}
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 St.dim)) 𝓘(ℝ, ℝ) ∞ v (Ioo a b ×ˢ univ))
    (hlim : ∀ κ : ℕ → ℕ, StrictMono κ → TendstoLocallyUniformlyOn
      (fun k z => pullFun (St.chart (φ (κ k))) (St.toCarrier (φ (κ k)))
        (nonterminalDensity (hI (some (St.sub (φ (κ k))))) (P (some (St.sub (φ (κ k))))).conjugate)
        (((xs (St.sub (φ (κ k)))).time : ℝ) + z.1, z.2)) v atTop (Ioo a b ×ˢ univ))
    {r' Ts : ℝ} (hr' : r' < r) (hTs0 : 0 < Ts) (hTsb : Ts ≤ b)
    (hpos : ∀ σ ∈ Ioo a Ts, ∀ y ∈ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r',
      0 < v (σ, y))
    {D₁ T₁m : ℝ} (hD₁ : 0 < D₁) (hD₁r : D₁ < r') (hT₁m : 0 < T₁m) (haT : a < -T₁m) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      (regularSpacetime hI hIn hcompat none).IsOpenUnscathed ⟨xInf, hx⟩ D₁ T₁m Ts ∧
      Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨xInf, hx⟩ D₁ T₁m
          Ts ⊆
        smoothSet (P := fun o => P (o.map (St.sub ∘ φ ∘ ψ)))
          (C.reindex (Option.map (St.sub ∘ φ ∘ ψ))) J (fun o => hI (o.map (St.sub ∘ φ ∘ ψ)))
          (fun o => hIn (o.map (St.sub ∘ φ ∘ ψ))) (fun o => hcompat (o.map (St.sub ∘ φ ∘ ψ))) :=
  exists_unscathed_core hS St hconv hx ha0 hb0 ha hb hφ (fun _ hK hKab hKpos =>
    unifRStar_of_isCompact hS St hconv hP ha0 hb0 ha hb hφ hv.continuousOn hlim hr' hK hKab hKpos)
    hr' hTs0 hTsb hpos hD₁ hD₁r hT₁m haT

end Bamler.MetricFlow.SmoothConvergence
