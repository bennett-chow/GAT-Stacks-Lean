/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.BasicCoveringRecentre
import RicciFlow.Bamler.Structure.ContinuousEventualOriginalRadiusSublevelCover

/-! # The plain room-pole cover for finite `T_∞` (gap (1) of the room-pole bridge)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Proposition 15.26
(`Prop_cover_sublevel_tdrrm`, l.4931–4945), in the setting of Subsection
`subsec_setup_limit` (l.4471–4480), where `I_i = (-T_i, 0]` and `T_∞ ∈ (0, ∞]`.

## The split

`NoncollapsedRFLimitRoomPolePlainCoverStatement` (Lane A, `BasicCoveringRecentre.lean`) is split
into `…TopStatement` (`T_∞ = ⊤`) and `…FiniteStatement` (`T_∞ < ⊤`). These are the target with
one extra premise each, and `noncollapsedRFLimitRoomPolePlainCover_of_cases` recombines them.

## The finite case

The finite case is true. Proposition 15.26 is stated for `T_∞ ∈ (0, ∞]`. The margin
`t(x₁) - T⁻ - ε² ∈ I` only asks that the base time lies in `(-T_∞, 0)`, and Bamler's proof uses
only the window `[t(x₁) - T⁻ - ε², t(x₁)]`. The Lean original-sequence lemma
`CanonicalSplittingRegularity.exists_continuous_eventual_originalRadius_sublevel_cover` has the
same generality. It works for any row domains `D i` with greatest time `T`, any limit time set
`I_∞` with greatest time `T`, and a correspondence in which the pole kernels converge on every
compact `[a, b] ⊆ I_∞`. It never uses an infinite past.

The infinite past enters only through `LimitRow`, in Lane A's `thm1528FullSublevelCoverPole`.
There it is used (via `shiftStart → -∞`) to place every compact `[a, b] ⊆ (-∞, 0]` in the
slabs eventually. It is also used to identify the slab radius with the row radius
(`LimitRow.pole_min_curvatureRadius_le` needs `shiftStart < t - 1 - ρ²`). It is not used by
the covering estimate. A time shift or rescaling cannot reduce finite `T_∞` to `⊤`. So the
finite case is closed here directly. The proof feeds the original lemma with
the rows truncated at a pole.

`noncollapsedRFLimitRoomPolePlainCoverFinite_of_poleData` proves the finite statement over
one child, `NoncollapsedRFLimitFinitePoleDataStatement`. That child gives the truncated rows,
the past `𝒳_{≤ t(x₁)}` of `x₁` with the singleton slice `{x₁}` at `t(x₁)`, a correspondence
with pole-kernel convergence, and a truncated radius. These are compared with `L` through a
time-preserving map that preserves parabolic neighbourhoods. The glue here is proved: the
cover of the original lemma is pushed into `L`, and `r₀` shrinks to `√σ / 2` so that the
truncated and the two-sided sublevels agree below `t(x₁) - σ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace RicciFlow.Bamler.Structure

private local instance {n : ℕ} [NeZero n] :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

/-! ## The split -/

/-- **The plain room-pole cover for `T_∞ = ⊤`.** This is
`NoncollapsedRFLimitRoomPolePlainCoverStatement` with the added premise `Tinf = ⊤`. -/
def NoncollapsedRFLimitRoomPolePlainCoverTopStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    Tinf = ⊤ →
    ∀ (Δ : ℕ), CanonicalSplittingRegularity.{0} n Δ → 3 ≤ Δ → Δ ≤ n + 2 →
    ∀ (κ : ℕ → ℕ), StrictMono κ → ∀ rad : L.flow.SpaceTime → ℝ≥0∞,
      IsSubseqCurvatureRadius L κ rad →
      ∀ (x₁ : L.flow.SpaceTime) (σ : ℝ), 0 < σ →
      ∀ (A Tm : ℝ≥0) (hbase : (x₁.time : ℝ) - Tm ∈ L.limit.times) (ε : ℝ), 0 < ε →
        (x₁.time : ℝ) - Tm - ε ^ 2 ∈ L.limit.times → ∃ r₀ C₀ : ℝ, 0 < r₀ ∧ 0 ≤ C₀ ∧
        ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) r₀ →
          ∃ c : Finset L.flow.SpaceTime,
            (c : Set L.flow.SpaceTime) ⊆ L.flow.parabolicNeighborhood x₁ A Tm 0 hbase ∧
            (c.card : ℝ) ≤ C₀ * (r : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - ε) ∧
            ∀ z ∈ {z : L.flow.SpaceTime | (z.time : ℝ) + σ ≤ x₁.time ∧ rad z ≤ (r : ℝ≥0∞)} ∩
                L.flow.parabolicNeighborhood x₁ A Tm 0 hbase,
              ∃ q ∈ c, ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ L.limit.times,
                z ∈ L.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb

/-- **The plain room-pole cover for finite `T_∞`.** This is
`NoncollapsedRFLimitRoomPolePlainCoverStatement` with the added premise `Tinf < ⊤`. -/
def NoncollapsedRFLimitRoomPolePlainCoverFiniteStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    Tinf < ⊤ →
    ∀ (Δ : ℕ), CanonicalSplittingRegularity.{0} n Δ → 3 ≤ Δ → Δ ≤ n + 2 →
    ∀ (κ : ℕ → ℕ), StrictMono κ → ∀ rad : L.flow.SpaceTime → ℝ≥0∞,
      IsSubseqCurvatureRadius L κ rad →
      ∀ (x₁ : L.flow.SpaceTime) (σ : ℝ), 0 < σ →
      ∀ (A Tm : ℝ≥0) (hbase : (x₁.time : ℝ) - Tm ∈ L.limit.times) (ε : ℝ), 0 < ε →
        (x₁.time : ℝ) - Tm - ε ^ 2 ∈ L.limit.times → ∃ r₀ C₀ : ℝ, 0 < r₀ ∧ 0 ≤ C₀ ∧
        ∀ r : ℝ≥0, (r : ℝ) ∈ Ioc (0 : ℝ) r₀ →
          ∃ c : Finset L.flow.SpaceTime,
            (c : Set L.flow.SpaceTime) ⊆ L.flow.parabolicNeighborhood x₁ A Tm 0 hbase ∧
            (c.card : ℝ) ≤ C₀ * (r : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - ε) ∧
            ∀ z ∈ {z : L.flow.SpaceTime | (z.time : ℝ) + σ ≤ x₁.time ∧ rad z ≤ (r : ℝ≥0∞)} ∩
                L.flow.parabolicNeighborhood x₁ A Tm 0 hbase,
              ∃ q ∈ c, ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ L.limit.times,
                z ∈ L.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb

/-- **The two cases give the plain room-pole cover.** `T_∞ = ⊤` or `T_∞ < ⊤`. -/
theorem noncollapsedRFLimitRoomPolePlainCover_of_cases
    (htop : NoncollapsedRFLimitRoomPolePlainCoverTopStatement)
    (hfin : NoncollapsedRFLimitRoomPolePlainCoverFiniteStatement) :
    NoncollapsedRFLimitRoomPolePlainCoverStatement := by
  intro n _ Y₀ τ₀ Tinf L
  rcases eq_or_lt_of_le (le_top : Tinf ≤ ⊤) with h | h
  · exact htop L h
  · exact hfin L h

/-! ## The finite case over the pole data -/

/-- The closed past `I ∩ (-∞, t(x₁)]` of a point has greatest time `t(x₁)`. -/
theorem NoncollapsedRFLimit.isGreatest_pastTimes {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ}
    {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (x₁ : L.flow.SpaceTime) :
    IsGreatest (L.limit.times ∩ Iic (x₁.time : ℝ)) x₁.time :=
  ⟨⟨x₁.time.2, mem_Iic.2 le_rfl⟩, fun _ h => h.2⟩

/-- **Child: the original-sequence data at a pole of a finite-`T_∞` limit.** Let `T_∞ < ⊤`,
`r̃` be the radius along `κ`, `x₁ ∈ 𝒳_{<0}` and `σ > 0`. Then there are rows `ψ`, truncated at
`T = t(x₁)` (`IsGreatest (D i).carrier T`), with poles, entropy anchors at scale `τ > 0` and
`Y`. There is a flow `𝒳'` over `I_∞ = (-T_∞, 0) ∩ (-∞, T]` with a point `x'` at `T` whose
kernel has full support at every time. There is a correspondence in which the pole kernels
converge to `ν_{x'}` on compact intervals. There is a radius `R` that is the limit of the
truncated row radii, and a time-preserving map `ι : 𝒳' → 𝒳` with `ι x' = x₁`, onto
`{t < T}`, under which parabolic neighbourhoods are preimages. Finally `r̃ (ι w) ≤ r` gives
`R w ≤ r` when `t(w) + σ ≤ T` and `r² < σ`. These are exactly the hypotheses of
`exists_continuous_eventual_originalRadius_sublevel_cover`, with the comparison to `L`.

*Source.* Bamler III, `subsec_setup_limit` (l.4471–4480: `I_i = (-T_i, 0]`,
`T_∞ ∈ (0, ∞]`), `Prop_cover_sublevel_tdrrm` (l.4931–4945), `Lem_tdrrm`(a) (l.4741–4748),
`Lem_slight_timeshift` (Lemma 19.1, l.7380–7391) and `Thm_more_general_F_limit` (l.666–671).

*Why true.* Pick row points `(x_i, t_i) → x₁` within `𝔉 ∘ κ`, and shift row `i` in time by
`t(x₁) - t_i → 0` so that its pole sits at `T` (Lemma 19.1). Truncate it at `T`; that is
`D i`. The pole entropy at scale `τ < T + T_∞` is bounded below from (2.13) by
`rowPole_nash_floor` / `Prop_NN_variation_bound`. `𝒳'` is the pointed past pair
`MetricFlow.pointedPastPair` of `x₁` (support flow over `t < T`, kernels `ν_{x₁;·}`), with
the singleton slice `{x₁}` added at `T` (`PairSingletonTerminalExtension.lean`). The slices of
`L` are the supports of the kernels (`MetricFlowPair.kernel_support_eq_univ`), so the
inclusion `ι` is onto `{t < T}`. It preserves `W₁` of kernels
(`supportFlow_wassersteinOnePrimal_kernel`), hence parabolic neighbourhoods. The pole kernels
converge on compact `[a, b] ⊆ I_∞` because `x_i → x₁`, and since `T_i → T_∞` the
interval lies eventually in `D i`. Pass (`Lem_tdrrm`(a)) to a subsequence along which the
truncated radii converge; that limit is `R`. The truncated radius is at least the two-sided
one. Their minima with `ρ` agree when every row time within `ρ²` is `≤ T`. Since
`t_i → t(w) ≤ T - σ`, this holds eventually for every `ρ² < σ`. Then `min (R w, ρ) ≤ r̃ (ι w)`;
taking `r < ρ < √σ` gives the comparison. No step uses `T_∞ = ⊤`. -/
def NoncollapsedRFLimitFinitePoleDataStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    Tinf < ⊤ → ∀ (κ : ℕ → ℕ), StrictMono κ → ∀ rad : L.flow.SpaceTime → ℝ≥0∞,
    IsSubseqCurvatureRadius L κ rad → ∀ (x₁ : L.flow.SpaceTime) (σ : ℝ), 0 < σ →
    ∃ (Y τ : ℝ) (_ : 0 < τ) (ψ : ℕ → ℕ) (D : ℕ → RealTimeInterval)
      (S : ∀ i, SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        (M := L.toSmoothSeq.M (ψ i)) (D i))
      (hi : ∀ i, OrdConnected (D i).carrier)
      (_ : ∀ i, interior (D i).carrier ⊆ (D i).regular)
      (hf : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (S i).base.metric (D i).carrier)
      (K : ∀ i, KernelFunction (L.toSmoothSeq.M (ψ i)))
      (hK : ∀ i, IsEvolvingHeatKernelOn (S i).base.metric (D i).carrier (K i))
      (hT : ∀ i, IsGreatest (D i).carrier (x₁.time : ℝ))
      (pole : ∀ i, L.toSmoothSeq.M (ψ i))
      (Finf : MetricFlow.{0} (L.limit.times ∩ Iic (x₁.time : ℝ)))
      (pinf : Finf.Slice ⟨x₁.time, (L.isGreatest_pastTimes x₁).1⟩),
      let F : ∀ i, MetricFlow.{0} (D i).carrier :=
        fun i => metricFlowOfRicciFlowOn (hi i) (hf i) (hK i)
      let μ : ∀ i, (F i).ConjugateHeatFlow :=
        fun i => (F i).conjugateHeatKernelOfGreatest (hT i) (pole i)
      let ν := Finf.conjugateHeatKernelOfGreatest (L.isGreatest_pastTimes x₁) pinf
      let domains : Option ℕ → Set ℝ :=
        fun o => o.elim (L.limit.times ∩ Iic (x₁.time : ℝ)) (fun i => (D i).carrier)
      let full : ∀ o, MetricFlow.{0} (domains o) := fun o => match o with
        | none => Finf | some i => F i
      ∃ (C : Correspondence.{0, 0} full (L.limit.times ∩ Iic (x₁.time : ℝ)))
        (R : Finf.SpaceTime → ℝ≥0∞) (ι : Finf.SpaceTime → L.flow.SpaceTime),
        (∀ᶠ i in atTop, (x₁.time : ℝ) - τ ∈ (D i).carrier) ∧
        (∀ᶠ i in atTop, -Y ≤ pointedNashEntropy (S i).base.metric (K i) ((x₁.time : ℝ) - τ)
          x₁.time (pole i)) ∧
        Finf.IsHConcentrated (bamlerHn n) ∧
        (∀ t, ((Finf.conjugateHeatKernelOfGreatest (L.isGreatest_pastTimes x₁) pinf).probability
          t : Measure (Finf.Slice t)).support = univ) ∧
        (∀ a b : ℝ, Icc a b ⊆ L.limit.times ∩ Iic (x₁.time : ℝ) →
          (∀ᶠ i in atTop, Icc a b ⊆ (D i).carrier) ∧
          Tendsto (fun i => (C.restrictTime (inter_subset_left :
            (L.limit.times ∩ Iic (x₁.time : ℝ)) ∩ Icc a b ⊆
              L.limit.times ∩ Iic (x₁.time : ℝ))).fDistanceWithin
            (some i) none (μ i) ν ∅) atTop (𝓝 0)) ∧
        (∀ z : Finf.SpaceTime, (z.time : ℝ) < x₁.time →
          ∀ (t : ∀ i, (D i).carrier) (x : ∀ i, L.toSmoothSeq.M (ψ i)),
            C.PointConvergesWithin
              (fun o => match o with | none => z.time | some i => t i)
              (fun o => match o with | none => z.point | some i => x i) ∅ →
            Tendsto (fun i => curvatureRadius (S i) (x i) (t i)) atTop (𝓝 (R z))) ∧
        (∀ w, ((ι w).time : ℝ) = w.time) ∧
        ι ⟨⟨x₁.time, (L.isGreatest_pastTimes x₁).1⟩, pinf⟩ = x₁ ∧
        (∀ (w : Finf.SpaceTime) (A Tm Tp : ℝ≥0)
          (hb : (w.time : ℝ) - Tm ∈ L.limit.times ∩ Iic (x₁.time : ℝ))
          (hb' : ((ι w).time : ℝ) - Tm ∈ L.limit.times),
          ι ⁻¹' L.flow.parabolicNeighborhood (ι w) A Tm Tp hb' =
            Finf.parabolicNeighborhood w A Tm Tp hb) ∧
        (∀ z : L.flow.SpaceTime, (z.time : ℝ) < x₁.time → ∃ w, ι w = z) ∧
        (∀ w : Finf.SpaceTime, (w.time : ℝ) + σ ≤ x₁.time → ∀ r : ℝ≥0, (r : ℝ) ^ 2 < σ →
          rad (ι w) ≤ (r : ℝ≥0∞) → R w ≤ (r : ℝ≥0∞))

/-- **The finite case over the pole data.** Apply the original-sequence lemma at
`q = ((Y, τ), (A, T⁻), ε)` to the pole data. Its cover of
`{t < T, R ≤ r} ∩ P*(x'; A, T⁻, 0)` is pushed into `L` by `ι`; `r ≤ √σ / 2` makes the room
sublevel of `r̃` lie in the image of the `R`-sublevel. -/
theorem noncollapsedRFLimitRoomPolePlainCoverFinite_of_poleData
    (h : NoncollapsedRFLimitFinitePoleDataStatement) :
    NoncollapsedRFLimitRoomPolePlainCoverFiniteStatement := by
  intro n _ Y₀ τ₀ Tinf L hfin Δ hΔ _ hn κ hκ rad hrad x₁ σ hσ A Tm hbase ε hε hmargin
  classical
  obtain ⟨Y, τ, hτ, ψ, D, S, hi, hreg, hf, K, hK, hT, pole, Finf, pinf, hdata⟩ :=
    h L hfin κ hκ rad hrad x₁ σ hσ
  obtain ⟨C, R, ι, hanchor, hN, hH, hν, hdist, hR, hιt, hιx, hιP, hιsurj, hιR⟩ := hdata
  have hTinf := L.isGreatest_pastTimes x₁
  have hI : (L.limit.times ∩ Iic (x₁.time : ℝ)).OrdConnected :=
    L.ordConnected.inter ordConnected_Iic
  obtain ⟨r₀, C₀, hcover⟩ :=
    CanonicalSplittingRegularity.exists_continuous_eventual_originalRadius_sublevel_cover.{0, 0}
      hΔ
  let q : (ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ) :=
    ((Y, ⟨τ, hτ⟩), (A, Tm), ⟨ε, hε⟩)
  obtain ⟨hr₀, hC₀, hq⟩ := hcover q
  have hpast : (x₁.time : ℝ) - Tm - ((⟨ε, hε⟩ : Ioi (0 : ℝ)) : ℝ) ^ 2 ∈
      L.limit.times ∩ Iic (x₁.time : ℝ) := by
    refine ⟨hmargin, ?_⟩
    change (x₁.time : ℝ) - Tm - ε ^ 2 ≤ x₁.time
    nlinarith [Tm.coe_nonneg, sq_nonneg ε]
  have hbF : (x₁.time : ℝ) - Tm ∈ L.limit.times ∩ Iic (x₁.time : ℝ) :=
    ⟨hbase, by rw [mem_Iic]; linarith [Tm.coe_nonneg]⟩
  have key := hq (fun i => L.toSmoothSeq.M (ψ i)) D S hi hreg hf K hK x₁.time hT pole
    hanchor hN _ Finf hTinf pinf hI hH hν C hdist R hR hpast
  have hk : ((n + 2 - Δ : ℕ) : ℤ) = (n : ℤ) + 2 - Δ := by omega
  have hsq : 0 < Real.sqrt σ / 2 := by positivity
  refine ⟨min (r₀ q) (Real.sqrt σ / 2), C₀ q, lt_min hr₀.1 hsq,
    (zero_lt_one.trans hC₀).le, fun r hr => ?_⟩
  have hrσ : (r : ℝ) ^ 2 < σ := by
    have h1 : (r : ℝ) ≤ Real.sqrt σ / 2 := hr.2.trans (min_le_right _ _)
    have h2 := Real.sq_sqrt hσ.le
    nlinarith [r.coe_nonneg, Real.sqrt_nonneg σ]
  obtain ⟨c, hcQ, hcard, hcov⟩ :=
    key r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩ (n + 2 - Δ) hk hbF
  set w₀ : Finf.SpaceTime := ⟨⟨x₁.time, hTinf.1⟩, pinf⟩ with hw₀
  have hP₀ : ∀ y : Finf.SpaceTime, ι y ∈ L.flow.parabolicNeighborhood x₁ A Tm 0 hbase ↔
      y ∈ Finf.parabolicNeighborhood w₀ A Tm 0 hbF := by
    have hb' : ((ι w₀).time : ℝ) - Tm ∈ L.limit.times := by rw [hιt]; exact hbase
    have hgen : ∀ p (_ : p = x₁) (hb'' : (p.time : ℝ) - Tm ∈ L.limit.times),
        L.flow.parabolicNeighborhood p A Tm 0 hb'' =
          L.flow.parabolicNeighborhood x₁ A Tm 0 hbase := by
      rintro p rfl hb''
      rfl
    intro y
    rw [← hιP w₀ A Tm 0 hbF hb', hgen _ hιx hb']
    rfl
  refine ⟨c.image ι, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
    exact (hP₀ y).2 (hcQ (Finset.mem_coe.2 hy)).2
  · have h1 : ((c.image ι).card : ℝ) ≤ c.card := by exact_mod_cast Finset.card_image_le
    refine h1.trans ?_
    have hkR : ((n + 2 - Δ : ℕ) : ℝ) = (n : ℝ) + 2 - Δ := by
      rw [Nat.cast_sub hn]
      push_cast
      ring
    rw [show -(n : ℝ) - 2 + (Δ : ℝ) - ε = -((n + 2 - Δ : ℕ) : ℝ) - ε by rw [hkR]; ring]
    exact hcard
  · rintro z ⟨⟨hzt, hzr⟩, hzP⟩
    obtain ⟨w, rfl⟩ := hιsurj z (by linarith)
    have hwt : (w.time : ℝ) + σ ≤ x₁.time := by rw [← hιt]; exact hzt
    have hwQ : w ∈ {z : Finf.SpaceTime | (z.time : ℝ) < x₁.time ∧ R z ≤ (r : ℝ≥0∞)} ∩
        Finf.parabolicNeighborhood w₀ A Tm 0 hbF :=
      ⟨⟨by linarith, hιR w hwt r hrσ hzr⟩, (hP₀ w).1 hzP⟩
    obtain ⟨p, hp, hpb, hwp⟩ := hcov w hwQ
    have hpb' : ((ι p).time : ℝ) - (r ^ 2 : ℝ≥0) ∈ L.limit.times := by
      rw [hιt]
      exact hpb.1
    refine ⟨ι p, Finset.mem_image_of_mem ι hp, hpb', ?_⟩
    rw [← hιP p r (r ^ 2) (r ^ 2) hpb hpb'] at hwp
    exact hwp

/-- **The plain room-pole cover from the `⊤` case and the finite pole data.** -/
theorem noncollapsedRFLimitRoomPolePlainCover_of_top_of_poleData
    (htop : NoncollapsedRFLimitRoomPolePlainCoverTopStatement)
    (h : NoncollapsedRFLimitFinitePoleDataStatement) :
    NoncollapsedRFLimitRoomPolePlainCoverStatement :=
  noncollapsedRFLimitRoomPolePlainCover_of_cases htop
    (noncollapsedRFLimitRoomPolePlainCoverFinite_of_poleData h)

end RicciFlow.Bamler.Structure
