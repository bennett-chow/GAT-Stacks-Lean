/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RegularStarPathLiftingSplit
import RicciFlow.Bamler.MetricFlow.ConvergenceChartAtlas

/-! # The path-lifting core (PL) over a finite box cover and two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a) (l.4794–4806), citing
Bamler II, Theorem 9.21(c), Claim 9.21.1 and Theorem 9.31. `RegularStarPathLiftingCoreStatement`
(`RegularStarPathLiftingSplit.lean`) is split into three steps:

* (a) `FiniteChartBoxCoverStatement`, **proved** (`finiteChartBoxCover`): a compact set `L` inside
  an open set `O ⊆ R* ∩ {below the top}` is covered by the interiors of finitely many compact chart
  boxes `Q_j × [α_j, β_j]` of atlas members along `σ ∘ ns` (`thm921_atlas_of_setting_isOpen`),
  with the boxes inside `O`;
* (K) `RegularParabolicBallCompactNbhdStatement` (child): `P(z; s₁) ⊆ L ⊆ O ⊆ P(z; s')` with `L`
  compact and `O` open, for `s₁ < s'` and `P(z; s')` unscathed (`L` the worldlines of
  `cl B(z, s₁)` over `[t - s₁², t + s₁²]`);
* (B) `RegularStarBoxLiftingStatement` (child): the slice-path lifting through the stage maps and
  the chaining of stage worldlines across boxes (Bamler II Theorem 9.21(c), Claim 9.21.1).

Main results:
* `finiteChartBoxCover` : (a) proved;
* `regularStarPathLiftingCore_of_children` : (PL) ⇐ (K) + (B), with (a) and the curvature bound
  of the boxes read from `RegularCurvatureBound` at `z`;
* `nashRowLimitCurvatureRadiusFloor'_of_pathLiftingChildren` : B1-iii ⇐ (K) + (B).

Not used: `NashRowStarCoverStatement'`, `NashTransferCoreStatement'` consumers other than via
`nashTransferCore'`, B / B1 / B1-ii, `Lem_tdrrm` (g).
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology NNReal Manifold

universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## (a) The finite box cover, proved -/

/-- **One compact chart box inside an open set.** If the chart times of `φ` are open and
`φ(p₀, t₀) ∈ O` with `O` open, there are a compact `Q ∋ p₀` (in its interior) and `α < t₀ < β`
with `[α, β]` in the relatively interior chart times and `φ(Q × [α, β]) ⊆ O`. -/
theorem regularChart_exists_box_of_isOpen {J : Set ℝ} {F : MetricFlow.{u} J}
    (φ : F.RegularChart) (hφ : IsOpen φ.times) {O : Set F.SpaceTime} (hO : IsOpen O)
    (p₀ : φ.Carrier) (t₀ : φ.times) (hx : φ.toSpaceTime (p₀, t₀) ∈ O) :
    ∃ (Q : Set φ.Carrier) (α β : ℝ), IsCompact Q ∧ Icc α β ⊆ φ.openTimes ∧
      (∀ p ∈ Q, ∀ s (hs : s ∈ φ.times), s ∈ Icc α β → φ.toSpaceTime (p, ⟨s, hs⟩) ∈ O) ∧
      p₀ ∈ interior Q ∧ (t₀ : ℝ) ∈ Ioo α β := by
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin φ.dim)) φ.Carrier
  set V : Set (φ.Carrier × ℝ) := {q | ∃ hs : q.2 ∈ φ.times, φ.toSpaceTime (q.1, ⟨q.2, hs⟩) ∈ O}
  have hid : Topology.IsOpenEmbedding (id : φ.Carrier → φ.Carrier) := Topology.IsOpenEmbedding.id
  have hg : Topology.IsOpenEmbedding (Prod.map id ((↑) : φ.times → ℝ)) :=
    hid.prodMap hφ.isOpenEmbedding_subtypeVal
  have hV : V ∈ 𝓝 (p₀, (t₀ : ℝ)) := by
    have h1 : Prod.map id ((↑) : φ.times → ℝ) '' (φ.toSpaceTime ⁻¹' O) ∈ 𝓝 (p₀, (t₀ : ℝ)) :=
      (hg.isOpenMap _ (hO.preimage φ.isOpenEmbedding_toSpaceTime.continuous)).mem_nhds
        ⟨(p₀, t₀), hx, rfl⟩
    refine mem_of_superset h1 ?_
    rintro _ ⟨⟨p, s⟩, hps, rfl⟩
    exact ⟨s.2, hps⟩
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 hV
  obtain ⟨Q, hQn, hQu, hQ⟩ := local_compact_nhds hu
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hv
  have hIcc : Icc ((t₀ : ℝ) - ε / 2) (t₀ + ε / 2) ⊆ v := by
    have h1 : Icc ((t₀ : ℝ) - ε / 2) (t₀ + ε / 2) ⊆ Ioo ((t₀ : ℝ) - ε) (t₀ + ε) :=
      Icc_subset_Ioo (by linarith) (by linarith)
    rw [← Real.ball_eq_Ioo] at h1
    exact h1.trans hball
  refine ⟨Q, t₀ - ε / 2, t₀ + ε / 2, hQ, fun s hs => ?_, fun p hp s hs hsI => ?_,
    mem_interior_iff_mem_nhds.2 hQn, ⟨by linarith, by linarith⟩⟩
  · obtain ⟨hsT, -⟩ := huv (mk_mem_prod (mem_of_mem_nhds hu) (hIcc hs))
    exact ⟨hsT, mem_nhdsWithin_of_mem_nhds (hφ.mem_nhds hsT)⟩
  · obtain ⟨_, h⟩ := huv (mk_mem_prod (hQu hp) (hIcc hsI))
    exact h

/-- **(a) Finite box cover of a compact set along a further subsequence** (Bamler II Theorem 9.31
in the atlas form `thm921_atlas_of_setting_isOpen`; Bamler III l.4794–4798). Let `L` be compact
inside an open `O ⊆ R* ∩ {below a time of I^∞}`. For every subsequence `σ` there are `ns` and
finitely many atlas-form charts `K_j` along `σ ∘ ns` with compact `Q_j` and `[α_j, β_j]` in the
relatively interior limit chart times, `K_j(Q_j × [α_j, β_j]) ⊆ O`, such that every point of `L`
is `K_j(p, s)` with `p ∈ int Q_j` and `s ∈ (α_j, β_j)`. -/
def FiniteChartBoxCoverStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ) (H : ℝ≥0)
    (hS : Setting P C W H) (hIn : ∀ o, (P o).times.Nontrivial)
    (L O : Set (P none).flow.SpaceTime), IsCompact L → IsOpen O → L ⊆ O →
    O ⊆ smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' ∩
      {z | ∃ s ∈ I none, (z.time : ℝ) < s} →
    ∀ σ : ℕ → ℕ, StrictMono σ → ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ (m : ℕ)
      (K : Fin m → ConvergenceChart (fun o => P (o.map (σ ∘ ns)))
        (C.reindex (Option.map (σ ∘ ns))) W)
      (Q : ∀ j, Set (K j).lim.Carrier) (α β : Fin m → ℝ),
      (∀ j, IsCompact (Q j)) ∧ (∀ j, Icc (α j) (β j) ⊆ (K j).lim.openTimes) ∧
      (∀ j, ∀ p ∈ Q j, ∀ s (hs : s ∈ (K j).lim.times), s ∈ Icc (α j) (β j) →
        (K j).lim.toSpaceTime (p, ⟨s, hs⟩) ∈ O) ∧
      ∀ x ∈ L, ∃ j, ∃ p ∈ interior (Q j), ∃ s ∈ Ioo (α j) (β j),
        ∃ hs : s ∈ (K j).lim.times, (K j).lim.toSpaceTime (p, ⟨s, hs⟩) = x

/-- **(a) proved.** The atlas of `thm921_atlas_of_setting_isOpen` (open chart times) covers
`O ⊆ R*_{<top}`; around each point of `L` a compact box inside `O`
(`regularChart_exists_box_of_isOpen`) has an open image of its interior; a finite subcover of the
compact `L` gives the family. -/
theorem finiteChartBoxCover : FiniteChartBoxCoverStatement.{u} := by
  intro I P A C W H hS hIn L O hL hO hLO hOs σ hσ
  classical
  obtain ⟨ns, hns, ι, -, K, hU, -, -, -, -, hopen⟩ := thm921_atlas_of_setting_isOpen hS
    hS.ordConnected_times hIn hS.regularPartsCompatible' σ hσ
  have hbox : ∀ x : L, ∃ (a : ι) (Q : Set (K a).lim.Carrier) (α β : ℝ), IsCompact Q ∧
      Icc α β ⊆ (K a).lim.openTimes ∧
      (∀ p ∈ Q, ∀ s (hs : s ∈ (K a).lim.times), s ∈ Icc α β →
        (K a).lim.toSpaceTime (p, ⟨s, hs⟩) ∈ O) ∧
      ∃ p ∈ interior Q, ∃ s ∈ Ioo α β, ∃ hs : s ∈ (K a).lim.times,
        (K a).lim.toSpaceTime (p, ⟨s, hs⟩) = (x : (P none).flow.SpaceTime) := by
    rintro ⟨x, hx⟩
    have hx' : x ∈ ⋃ a, range (K a).lim.toSpaceTime := hU ▸ hOs (hLO hx)
    obtain ⟨a, ⟨p₀, t₀⟩, hpt⟩ := mem_iUnion.1 hx'
    obtain ⟨Q, α, β, hQ, hαβ, himg, hp₀, ht₀⟩ :=
      regularChart_exists_box_of_isOpen (K a).lim (hopen a) hO p₀ t₀ (hpt ▸ hLO hx)
    exact ⟨a, Q, α, β, hQ, hαβ, himg, p₀, hp₀, t₀, ht₀, t₀.2, hpt⟩
  choose a Q α β hQ hαβ himg hcov using hbox
  set U : ∀ x ∈ L, Set (P none).flow.SpaceTime := fun x hx =>
    {y | ∃ p ∈ interior (Q ⟨x, hx⟩), ∃ s ∈ Ioo (α ⟨x, hx⟩) (β ⟨x, hx⟩),
      ∃ hs : s ∈ (K (a ⟨x, hx⟩)).lim.times, (K (a ⟨x, hx⟩)).lim.toSpaceTime (p, ⟨s, hs⟩) = y}
    with hUdef
  have hnhds : ∀ x (hx : x ∈ L), U x hx ∈ 𝓝 x := by
    intro x hx
    obtain ⟨p, hp, s, hs, hsK, hpx⟩ := hcov ⟨x, hx⟩
    refine IsOpen.mem_nhds ?_ ⟨p, hp, s, hs, hsK, hpx⟩
    have hopen' : IsOpen ((K (a ⟨x, hx⟩)).lim.toSpaceTime ''
        {q | q.1 ∈ interior (Q ⟨x, hx⟩) ∧ (q.2 : ℝ) ∈ Ioo (α ⟨x, hx⟩) (β ⟨x, hx⟩)}) :=
      (K (a ⟨x, hx⟩)).lim.isOpenEmbedding_toSpaceTime.isOpenMap _
        ((isOpen_interior.preimage continuous_fst).inter
          (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd)))
    have hUeq : U x hx = (K (a ⟨x, hx⟩)).lim.toSpaceTime ''
        {q | q.1 ∈ interior (Q ⟨x, hx⟩) ∧ (q.2 : ℝ) ∈ Ioo (α ⟨x, hx⟩) (β ⟨x, hx⟩)} := by
      ext y
      constructor
      · rintro ⟨p, hp, s, hs, hsK, rfl⟩
        exact ⟨(p, ⟨s, hsK⟩), ⟨hp, hs⟩, rfl⟩
      · rintro ⟨⟨p, s⟩, ⟨hp, hs⟩, rfl⟩
        exact ⟨p, hp, s, hs, s.2, rfl⟩
    rw [hUeq]
    exact hopen'
  obtain ⟨t, ht⟩ := hL.elim_nhds_subcover' U hnhds
  set e := t.equivFin.symm
  refine ⟨ns, hns, t.card, fun j => K (a (e j).1), fun j => Q (e j).1, fun j => α (e j).1,
    fun j => β (e j).1, fun j => hQ _, fun j => hαβ _, fun j => himg _, ?_⟩
  intro x hx
  obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.1 (ht hx)
  have hz : ∃ z : t, x ∈ U z.1.1 z.1.2 := ⟨⟨y, hyt⟩, hxy⟩
  obtain ⟨z, hz⟩ := hz
  obtain ⟨j, rfl⟩ := e.surjective z
  exact ⟨j, hz⟩

/-! ## The two children -/

/-- **(K) A compact neighbourhood of `P(z; s₁)` inside `P(z; s')`**: if `P(z; s')` is unscathed
in `ℛ^o` and the window `[t - s'², t + s'²]` (`t = t(z)`) lies in the times of `X^o`, then for
`0 < s₁ < s'` there are a compact `L` and an open `O` with `P(z; s₁) ⊆ L ⊆ O ⊆ P(z; s')`.

*Source.* Bamler III `Cl_rrm_conv_pt` (a), l.4796 ("`cl P(z; s₁) ⊂ P(z; s₂)` compact").

*Why true.* Fix `s₁ < s₂ < s'`. `cl B(z, s₁)` (closure in the slice) is compact (unscathed) and
lies in `{d_t(z, ·) ≤ s₁} ⊆ B(z, s₂)` (the slice distance is continuous). Its points survive to
every time of `[t - s'², t + s'²]` (unscathed; the window lies in the times), and the worldline
map `(y, t') ↦ y(t')` is continuous on its open domain in `ℛ^o × ℝ` (local flow of `∂_t`). So
`L = {y(t') : y ∈ cl B(z, s₁), t' ∈ [t - s₁², t + s₁²]}` is compact and contains `P(z; s₁)`, and
`O = {y(t') : y ∈ B(z, s₂), t' ∈ (t - s₂², t + s₂²)}` is open in `ℛ^o` (flow boxes), hence in the
space-time (`isOpen_regularPart`), with `L ⊆ O ⊆ P(z; s')`.

*Size.* 120–180 lines (worldline map continuity on product charts; closure of slice balls). -/
def RegularParabolicBallCompactNbhdStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o))
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P) (o : Option ℕ) (z : (P o).flow.SpaceTime)
    (s₁ s' : ℝ), 0 < s₁ → s₁ < s' → RegularUnscathed hI hIn hcompat o z s' →
    Icc ((z.time : ℝ) - s' ^ 2) (z.time + s' ^ 2) ⊆ (P o).times →
    ∃ L O : Set (P o).flow.SpaceTime, IsCompact L ∧ IsOpen O ∧
      regularParabolicBall hI hIn hcompat o z s₁ ⊆ L ∧ L ⊆ O ∧
      O ⊆ regularParabolicBall hI hIn hcompat o z s'

/-- **(B) Lifting slice paths through a finite box cover, and chaining stage worldlines**, with
the hypotheses of `RegularStarPathLiftingCoreStatement`, a radius `s'' < s₁ < s'`, and a finite
family of atlas-form charts `K_j` along a subsequence `ms` with compact boxes
`Q_j × [α_j, β_j]` (relatively interior limit times) inside `P(z; s')` whose interiors cover
`P(z; s₁)`: for large `k`, `X'_{ms k}` is regular and every `y ∈ B(X'_{ms k}, s'')` survives in
`ℛ^{ms k}` to every `t' ∈ [t_k - s''², t_k + s''²] ∩ I^{ms k}`, with `y(t') = (K_j.chart k)
(ψ^j_k(p), t')` for some `j`, `p ∈ Q_j`, `t' ∈ [α_j, β_j]` a relatively interior stage time.

*Source.* Bamler III `Cl_rrm_conv_pt` (a), l.4798–4806; Bamler II Theorem 9.21(c) (chartwise
`converges_iff`, hereditary along subsequences) and Claim 9.21.1 (stage transitions, which follow
from `converges_iff` of two members at a common limit point).

*Why true.* `X'_{ms k} → z` and the box covering `z` give `X'_{ms k} = (K_j.chart k)(ψ(q_k))`,
`q_k → (p_z, t(z))` (`converges_iff`), so `X'_{ms k}` is regular. A `g_{t_k}`-path of length
`< s''` from `X'_{ms k}` lifts, box by box, through the injective local diffeomorphisms `ψ^j_k`
(`C⁰`-close metrics by `metric_tendsto`, compatible across boxes by Claim 9.21.1 at the finitely
many box pairs, with a Lebesgue number of the cover of the compact `cl P(z; s₁)`-slice) to a
`g^∞_{t_k}`-path of length `< s₁` from `x'_k → z`; it stays in `P(z; s₁)` for large `k`
(`|t_k - t(z)|` small, curvature distortion), hence in the box interiors, so the lift never
stops. Stage chart worldlines are constant; the limit worldline of the lifted endpoint over
`[t_k - s''², t_k + s''²] ⊆ (t(z) - s₁², t(z) + s₁²)` stays in `P(z; s₁)`, covered by box
interiors, and Claim 9.21.1 passes the stage worldline from box to box.

*Size.* 250–350 lines (to be split: base point regularity; slice-path lifting; chaining). -/
def RegularStarBoxLiftingStatement : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ) (H : ℝ≥0)
    (hS : Setting P C W H) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (z : (P none).flow.SpaceTime) (θ : ℝ), 0 < θ →
    (∃ a ∈ (P none).times, a < (z.time : ℝ) - θ ^ 2) →
    (∃ b ∈ (P none).times, (z.time : ℝ) + θ ^ 2 < b) →
    ∀ s' : ℝ, 0 < s' → s' < θ →
      RegularUnscathed hS.ordConnected_times hIn hS.regularPartsCompatible' none z s' →
      RegularCurvatureBound hS.ordConnected_times hIn hS.regularPartsCompatible' none z s' →
      regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z s' ⊆
        smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' →
    ∀ X' : ∀ k, (P (some k)).flow.SpaceTime,
      C.PointConvergesWithin (fun o => (extend z X' o).time) (fun o => (extend z X' o).point) W →
    ∀ s'' s₁ : ℝ, 0 < s'' → s'' < s₁ → s₁ < s' →
    ∀ ms : ℕ → ℕ, StrictMono ms → ∀ (m : ℕ)
      (K : Fin m → ConvergenceChart (fun o => P (o.map ms)) (C.reindex (Option.map ms)) W)
      (Q : ∀ j, Set (K j).lim.Carrier) (α β : Fin m → ℝ),
      (∀ j, IsCompact (Q j)) → (∀ j, Icc (α j) (β j) ⊆ (K j).lim.openTimes) →
      (∀ j, ∀ p ∈ Q j, ∀ s (hs : s ∈ (K j).lim.times), s ∈ Icc (α j) (β j) →
        (K j).lim.toSpaceTime (p, ⟨s, hs⟩) ∈
          regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z s') →
      (∀ x ∈ regularParabolicBall hS.ordConnected_times hIn hS.regularPartsCompatible' none z s₁,
        ∃ j, ∃ p ∈ interior (Q j), ∃ s ∈ Ioo (α j) (β j),
          ∃ hs : s ∈ (K j).lim.times, (K j).lim.toSpaceTime (p, ⟨s, hs⟩) = x) →
      ∀ᶠ k in atTop, ∃ hX : X' (ms k) ∈ (P (some (ms k))).flow.regularPart,
        ∀ y ∈ (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible'
            (some (ms k))).sliceBall ⟨X' (ms k), hX⟩ s'',
        ∀ t' ∈ Icc (((X' (ms k)).time : ℝ) - s'' ^ 2) ((X' (ms k)).time + s'' ^ 2) ∩
            (P (some (ms k))).times,
          ∃ j, ∃ p ∈ Q j, t' ∈ Icc (α j) (β j) ∧ ∃ hs : t' ∈ ((K j).chart k).openTimes,
            ∃ w, (regularSpacetime hS.ordConnected_times hIn hS.regularPartsCompatible'
                (some (ms k))).SurvivesTo y t' w ∧
              (w : (P (some (ms k))).flow.SpaceTime) =
                ((K j).chart k).toSpaceTime ((K j).toCarrier k p, ⟨t', hs.1⟩)

/-! ## The glue -/

/-- **(PL) ⇐ (K) + (B)**, with (a) proved. Take `s₁ = (s'' + s')/2`; (K) gives `L`, `O` with
`P(z; s₁) ⊆ L ⊆ O ⊆ P(z; s') ⊆ R*` below `b`; (a) gives the boxes inside `O`, whose interiors cover
`L`; `|Rm| ≤ s'⁻²` on the boxes is `RegularCurvatureBound` at `z` read in the limit charts; (B)
along `σ ∘ ns` gives the rest. -/
theorem regularStarPathLiftingCore_of_children
    (hK : RegularParabolicBallCompactNbhdStatement.{u})
    (hB : RegularStarBoxLiftingStatement.{u}) :
    RegularStarPathLiftingCoreStatement.{u} := by
  intro I P A C W H hS hIn z θ hθ ha hb s' hs' hs'θ hun hcurv hsub X' hX' s'' hs'' hs''s' σ hσ
  have h₁ : s'' < (s'' + s') / 2 := by linarith
  have h₂ : (s'' + s') / 2 < s' := by linarith
  have hsq : s' ^ 2 < θ ^ 2 := pow_lt_pow_left₀ hs'θ hs'.le two_ne_zero
  obtain ⟨a₀, ha₀, ha₀'⟩ := ha
  obtain ⟨b₀, hb₀, hb₀'⟩ := hb
  have hwin : Icc ((z.time : ℝ) - s' ^ 2) (z.time + s' ^ 2) ⊆ (P none).times :=
    (Icc_subset_Icc (by linarith) (by linarith)).trans
      ((hS.ordConnected_times none).out ha₀ hb₀)
  obtain ⟨L, O, hL, hO, hPL, hLO, hOP⟩ := hK P hS.ordConnected_times hIn
    hS.regularPartsCompatible' none z ((s'' + s') / 2) s' (by linarith) h₂ hun hwin
  have hOs : O ⊆ smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible' ∩
      {x | ∃ s ∈ I none, (x.time : ℝ) < s} := by
    intro w hw
    refine ⟨hsub (hOP hw), b₀, (P none).subset hb₀, ?_⟩
    have hw' := hOP hw
    rw [regularParabolicBall, dite_eq_left hun.1] at hw'
    obtain ⟨v, hv, rfl⟩ := hw'
    obtain ⟨y, -, t', ht', hyv⟩ := (regularSpacetime hS.ordConnected_times hIn
      hS.regularPartsCompatible' none).mem_parabolicNbhd.1 hv
    have h1 : (((v : (P none).flow.regularPart) : (P none).flow.SpaceTime).time : ℝ) = t' :=
      hyv.time_eq
    have h2 : t' ≤ (z.time : ℝ) + s' ^ 2 := ht'.2
    linarith
  obtain ⟨ns, hns, m, K, Q, α, β, hQ, hαβ, himg, hcov⟩ :=
    finiteChartBoxCover P C W H hS hIn L O hL hO hLO hOs σ hσ
  refine ⟨ns, hns, m, K, Q, α, β, hQ, fun j => (hαβ j).trans (K j).lim.openTimes_subset, ?_,
    hB P C W H hS hIn z θ hθ ⟨a₀, ha₀, ha₀'⟩ ⟨b₀, hb₀, hb₀'⟩ s' hs' hs'θ hun hcurv hsub X' hX'
      s'' ((s'' + s') / 2) hs'' h₁ h₂ (σ ∘ ns) (hσ.comp hns) m K Q α β hQ hαβ
      (fun j p hp s hs hsI => hOP (himg j p hp s hs hsI)) (fun x hx => hcov x (hPL hx))⟩
  intro j s hs p hp
  obtain ⟨hz, hRm⟩ := hcurv
  have hso := hαβ j hs
  have hw := hOP (himg j p hp s hso.1 hs)
  rw [regularParabolicBall, dite_eq_left hz] at hw
  obtain ⟨v, hv, hveq⟩ := hw
  have hchart : (K j).lim.toRegularPartChart (p, ⟨s, hso⟩) = v := Subtype.ext hveq.symm
  exact hRm _ ⟨(K j).lim, rfl⟩ (p, ⟨s, hso⟩) (hchart ▸ hv)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **B1-iii over (K) and (B)**: `nashRowLimitCurvatureRadiusFloor'_of_pathLifting` with (PL)
from `regularStarPathLiftingCore_of_children`. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_pathLiftingChildren
    (hK : RegularParabolicBallCompactNbhdStatement.{u})
    (hB : RegularStarBoxLiftingStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_pathLifting (regularStarPathLiftingCore_of_children hK hB)

end RicciFlow.Bamler.Structure
