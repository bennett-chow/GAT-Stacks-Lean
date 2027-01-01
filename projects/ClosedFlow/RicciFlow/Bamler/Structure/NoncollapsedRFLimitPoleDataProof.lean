/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NoncollapsedRFLimitPoleDataProofRadius
import RicciFlow.Bamler.Structure.Box27NashInteriorFloor

/-! # The pole data of the room-pole bridge, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Proposition 15.26
(`Prop_cover_sublevel_tdrrm`, l.4931–4945) at the pole `x₁`, in the setting of Subsection
`subsec_setup_limit` (l.4471–4480, rows on `I_i = (-T_i, 0]`), with `Lem_tdrrm`
(l.4741–4748) for the rows truncated at `T = t(x₁)`.

`noncollapsedRFLimitPoleData_of_children` proves `NoncollapsedRFLimitPoleDataStatement`
(`NoncollapsedRFLimitRoomPoleData.lean`) over two children.

* `NoncollapsedRFLimitTruncTdrrmStatement`: `Lem_tdrrm` (a) for the rows truncated at a limit
  time `T`, along a further subsequence of any `κ`.
* `NoncollapsedRFLimitPoleTruncationStatement`: given row points `(x_i, T)` converging to `x₁`
  within `𝔉 ∘ ψ` and a truncated radius `R₀` along `ψ`, there are the truncated limit `𝒳_{≤ T}`
  with its point `x₁`, a correspondence `ℭ` of it with the truncated rows, and an embedding
  `ι : 𝒳_{≤ T} → 𝒳` such that the pole kernels converge within `ℭ`, `R₀ ∘ ι` is the limit of the
  truncated radii within `ℭ`, and `ι` preserves times and parabolic neighbourhoods.

Proved here, with no further children:

* the choice `ψ = κ ∘ (· + N) ∘ φ`: exact-time row points `(x_i, T) → x₁`
  (`exists_pointConvergesWithin_of_full_times`, eventually at time `T`), then the truncated
  re-selection `φ`;
* the rows `D i = (-T_{ψ i}, 0) ∩ (-∞, T]` with their Ricci flows and heat kernels
  (`NoncollapsedRFLimitPoleDataProofRadius.lean`);
* the entropy anchor and the Nash floor at scale `τ = T - a'`, `a'` a limit time before `T`
  (Lane A's `eventually_interior_nashFloor` along `ψ`);
* every compact `[a, b]` of the truncated limit times lies in `D i` eventually (`T_i → T_∞`);
* the last field, from `truncRadius_le_of_rad`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff NNReal ENNReal Topology

namespace RicciFlow.Bamler.Structure

open NoncollapsedRFLimit

/-! ## The children -/

/-- **Child: `Lem_tdrrm` (a) for the rows truncated at `T`.** Along every strict `κ` and at
every limit time `T`, there are a further strict subsequence `φ` and `R₀ : 𝒳_{<0} → [0, ∞]`
such that, for every family converging within `𝔉 ∘ (κ ∘ φ)` to a point before `T`, the radii
of the rows truncated at `T` converge to `R₀` of the limit point.

*Source.* Bamler III, `Lem_tdrrm` (a) (l.4741–4748), proof l.4770–4860, in the setting of
`subsec_setup_limit` (l.4471–4480), where the rows live on `I_i = (-T_i, 0]` and `r_Rm` is the
radius truncated at the final time `0`; here the final time is `T`.

*Why true.* This is the source's own setting with `0` replaced by `T`. The proof of the proved
`noncollapsedRFLimitTdrrm` applies verbatim to the truncated rows: the radii are `1`-Lipschitz
in space with `|∂_t r²|` bounded (l.4752–4753; the window `[t - r², t + r²] ∩ (-T_i, T]` does
not depend on the point), a positive `liminf` puts the limit in `ℛ*`
(`Cl_rrm_RRstar_conv` (a)), at points of `ℛ*` any two converging families have the same limit
(`Cl_rrm_RRstar_conv` (b)), and a diagonal over a countable dense set gives `φ`. Only points
before `T` are tested; their row times are eventually `< T`, so no junk values enter. -/
def NoncollapsedRFLimitTruncTdrrmStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (κ : ℕ → ℕ), StrictMono κ → ∀ T : ℝ, T ∈ L.limit.times →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ R₀ : L.flow.SpaceTime → ℝ≥0∞,
      L.IsTruncSubseqRadius (κ ∘ φ) T R₀

/-- **Child: the truncation at a converging pole sequence.** Let `ψ` be strict, and let row
points `(x_i, T)` at the exact time `T = t(x₁)` converge to `x₁` within `𝔉 ∘ ψ`. Let `R₀` be a
truncated radius along `ψ` (`IsTruncSubseqRadius`). Over the rows `D i = (-T_{ψ i}, 0) ∩ (-∞, T]`
with poles `x_i` there are a flow `𝒳'` over `(-T_∞, 0) ∩ (-∞, T]` with a point `x'` at `T`, a
correspondence `ℭ` of `𝒳'` with the truncated rows, and a map `ι : 𝒳' → 𝒳` such that:
`𝒳'` is `H_n`-concentrated; `ν_{x';t}` has full support at every `t`; the pole kernels converge
to `ν_{x'}` within `ℭ` on every compact `[a, b]`; for every family converging within `ℭ` to a
point before `T`, the truncated radii converge to `R₀ ∘ ι`; `ι` preserves times, sends `x'` to
`x₁`, pulls back parabolic neighbourhoods, and is onto `{t < T}`.

*Source.* Bamler III, `subsec_setup_limit` (l.4471–4480), `Prop_cover_sublevel_tdrrm`
(l.4931–4945), `Thm_more_general_F_limit` (l.666–671); Bamler II, Section 6.8 and
Definition 6.22 (the pair of the past of a point).

*Why true.* `𝒳'` is the pointed past pair of `x₁` (`MetricFlow.pointedPastPair`: the support
flow over `t < T` with the kernels `ν_{x₁;·}`) with the singleton slice `{x₁}` added at `T`
(`PairSingletonTerminalExtension.lean`), `x'` that point, and `ι` the inclusion. The slices of
`𝒳` are the supports of the kernels (`MetricFlowPair.kernel_support_eq_univ`), so `ι` is onto
`{t < T}`; it preserves `W₁` of kernels (`supportFlow_wassersteinOnePrimal_kernel`), hence
parabolic neighbourhoods. `H_n`-concentration and full support pass to the support flow and the
singleton terminal slice. `ℭ` is `𝔉 ∘ ψ` restricted to the times `≤ T`, with the slices of `𝒳'`
embedded through `ι`, and the point added at `T` (`Correspondence.insertPoint`). The pole
kernels converge because `(x_i, T) → x₁`; the single time `T` is null. A family converging
within `ℭ` to `z` before `T` converges within `𝔉 ∘ ψ` to `ι z`: the kernels of a truncated row
are those of the row, and the embeddings and `W₁` distances are the same. So `R₀` applies. -/
def NoncollapsedRFLimitPoleTruncationStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (x₁ : L.flow.SpaceTime) (ψ : ℕ → ℕ), StrictMono ψ →
    ∀ (X : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit (o.map ψ)).flow.SpaceTime),
    X none = x₁ →
    (L.C.reindex (Option.map ψ)).PointConvergesWithin (fun o => (X o).time)
      (fun o => (X o).point) ∅ →
    ∀ (hdom : ∀ i, (x₁.time : ℝ) ∈ limitTimes (L.toSmoothSeq.T (ψ i))),
    (∀ i, ((X (some i)).time : ℝ) = x₁.time) →
    ∀ R₀ : L.flow.SpaceTime → ℝ≥0∞, L.IsTruncSubseqRadius ψ x₁.time R₀ →
      let D : ℕ → RealTimeInterval := fun i => L.truncInterval (ψ i) x₁.time (hdom i)
      let S : ∀ i, SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
          (M := L.toSmoothSeq.M (ψ i)) (D i) :=
        fun i => L.truncSolution (ψ i) x₁.time (hdom i)
      let F : ∀ i, MetricFlow.{0} (D i).carrier := fun i =>
        metricFlowOfRicciFlowOn (truncInterval_ordConnected (hdom i))
          (truncSolution_isRicciFlowOn (hdom i)) (truncSolution_isKernel (hdom i))
      let μ : ∀ i, (F i).ConjugateHeatFlow := fun i =>
        (F i).conjugateHeatKernelOfGreatest (truncInterval_isGreatest (hdom i))
          (X (some i)).point.val
      ∃ (Finf : MetricFlow.{0} (L.limit.times ∩ Iic (x₁.time : ℝ)))
        (pinf : Finf.Slice ⟨x₁.time, (L.isGreatest_pastTimes x₁).1⟩),
      let ν := Finf.conjugateHeatKernelOfGreatest (L.isGreatest_pastTimes x₁) pinf
      let domains : Option ℕ → Set ℝ :=
        fun o => o.elim (L.limit.times ∩ Iic (x₁.time : ℝ)) (fun i => (D i).carrier)
      let full : ∀ o, MetricFlow.{0} (domains o) := fun o => match o with
        | none => Finf | some i => F i
      ∃ (C : Correspondence.{0, 0} full (L.limit.times ∩ Iic (x₁.time : ℝ)))
        (ι : Finf.SpaceTime → L.flow.SpaceTime),
        Finf.IsHConcentrated (bamlerHn n) ∧
        (∀ t, (ν.probability t : Measure (Finf.Slice t)).support = univ) ∧
        (∀ a b : ℝ, Icc a b ⊆ L.limit.times ∩ Iic (x₁.time : ℝ) →
          Tendsto (fun i => (C.restrictTime (inter_subset_left :
            (L.limit.times ∩ Iic (x₁.time : ℝ)) ∩ Icc a b ⊆
              L.limit.times ∩ Iic (x₁.time : ℝ))).fDistanceWithin
            (some i) none (μ i) ν ∅) atTop (𝓝 0)) ∧
        (∀ z : Finf.SpaceTime, (z.time : ℝ) < x₁.time →
          ∀ (t : ∀ i, (D i).carrier) (x : ∀ i, L.toSmoothSeq.M (ψ i)),
            C.PointConvergesWithin
              (fun o => match o with | none => z.time | some i => t i)
              (fun o => match o with | none => z.point | some i => x i) ∅ →
            Tendsto (fun i => curvatureRadius (S i) (x i) (t i)) atTop (𝓝 (R₀ (ι z)))) ∧
        (∀ w, ((ι w).time : ℝ) = w.time) ∧
        ι ⟨⟨x₁.time, (L.isGreatest_pastTimes x₁).1⟩, pinf⟩ = x₁ ∧
        (∀ (w : Finf.SpaceTime) (A Tm Tp : ℝ≥0)
          (hb : (w.time : ℝ) - Tm ∈ L.limit.times ∩ Iic (x₁.time : ℝ))
          (hb' : ((ι w).time : ℝ) - Tm ∈ L.limit.times),
          ι ⁻¹' L.flow.parabolicNeighborhood (ι w) A Tm Tp hb' =
            Finf.parabolicNeighborhood w A Tm Tp hb) ∧
        (∀ z : L.flow.SpaceTime, (z.time : ℝ) < x₁.time → ∃ w, ι w = z)

/-! ## The pole data over the children -/

/-- **The pole data over the two children.** Pick row points `(x_m, t_m) → x₁` within `𝔉`
with `t_m = T` for `m ≥ N`; re-select along `κ (· + N)` for the truncated radius (`φ`); set
`ψ = κ (φ · + N)`. The truncation child gives `𝒳'`, `ℭ` and `ι`, and `R = R₀ ∘ ι`. The anchor
`a' < T` is a limit time; `T_i → T_∞` puts it, and every compact window, in `D i` eventually;
Lane A's interior Nash floor gives `Y`. The last field is `truncRadius_le_of_rad`. -/
theorem noncollapsedRFLimitPoleData_of_children
    (hcut : NoncollapsedRFLimitPoleTruncationStatement)
    (htr : NoncollapsedRFLimitTruncTdrrmStatement) :
    NoncollapsedRFLimitPoleDataStatement := by
  intro n _ Y₀ τ₀ Tinf L κ hκ rad hrad x₁ σ hσ
  have hS := L.toSetting (empty_subset L.J)
  obtain ⟨X₀, hX₀, hconv, htime⟩ := hS.converges.exists_pointConvergesWithin_of_full_times
    (hS.ordConnected none) (fun k => hS.fullyDefined (some k))
    (fun k => (L.pairs_nontrivial (some k)).nonempty) hS.hConcentrated x₁
  obtain ⟨N, hN⟩ := eventually_atTop.1 htime
  have hκ₁ : StrictMono (fun i => κ (i + N)) := fun _ _ h => hκ (Nat.add_lt_add_right h N)
  obtain ⟨φ, hφ, R₀, hR₀⟩ := htr L (fun i => κ (i + N)) hκ₁ x₁.time x₁.time.2
  have hφN : StrictMono (fun i => φ i + N) := fun _ _ h => Nat.add_lt_add_right (hφ h) N
  set ψ : ℕ → ℕ := fun i => κ (φ i + N) with hψdef
  have hψ : StrictMono ψ := hκ.comp hφN
  have hψN : ∀ i, N ≤ ψ i := fun i => (Nat.le_add_left N (φ i)).trans (hκ.id_le _)
  set X : ∀ o : Option ℕ, (pairFamily L.toSmoothSeq Tinf L.limit (o.map ψ)).flow.SpaceTime :=
    fun o => X₀ (o.map ψ) with hXdef
  have hXc : (L.C.reindex (Option.map ψ)).PointConvergesWithin (fun o => (X o).time)
      (fun o => (X o).point) ∅ := hconv.comp_strictMono hψ
  have hXt : ∀ i, ((X (some i)).time : ℝ) = x₁.time := fun i => hN _ (hψN i)
  have hdom : ∀ i, (x₁.time : ℝ) ∈ limitTimes (L.toSmoothSeq.T (ψ i)) := fun i => by
    rw [← hXt i]
    exact (X (some i)).time.2
  obtain ⟨Finf, pinf, C, ι, hH, hν, hdist, hRf, hιt, hιx, hιP, hιsurj⟩ :=
    hcut L x₁ ψ hψ X hX₀ hXc hdom hXt R₀ hR₀
  -- The anchor time `a' < T` and the scale `τ = T - a'`.
  have hT₁ : (x₁.time : ℝ) ∈ limitTimes Tinf := L.limit.subset x₁.time.2
  obtain ⟨a', ha', ha'T⟩ := limitTimes_leftOpen Tinf _ hT₁
  have hτ : 0 < (x₁.time : ℝ) - a' := sub_pos.2 ha'T
  have hb : ((X₀ none).time : ℝ) - ((x₁.time : ℝ) - a') ∈ L.limit.times := by
    rw [hX₀, sub_sub_cancel]
    exact L.fullyDefined ha'
  obtain ⟨Y, hY⟩ := L.eventually_interior_nashFloor X₀ hconv hτ hb
  have hev_a : ∀ᶠ k in atTop, a' ∈ limitTimes (L.toSmoothSeq.T k) := by
    filter_upwards [L.T_tendsto.eventually (lt_mem_nhds ha'.2)] with k hk
    exact ⟨ha'.1, hk⟩
  refine ⟨Y, (x₁.time : ℝ) - a', hτ, ψ, fun i => L.truncInterval (ψ i) x₁.time (hdom i),
    fun i => L.truncSolution (ψ i) x₁.time (hdom i), fun i => truncInterval_ordConnected (hdom i),
    fun i => interior_truncInterval_subset (hdom i),
    fun i => truncSolution_isRicciFlowOn (hdom i), fun i => L.K (ψ i),
    fun i => truncSolution_isKernel (hdom i), fun i => truncInterval_isGreatest (hdom i),
    fun i => (X (some i)).point.val, Finf, pinf, C, fun w => R₀ (ι w), ι, ?_, ?_, hH, hν,
    fun a b hab => ⟨?_, hdist a b hab⟩, hRf, hιt, hιx, hιP, hιsurj, ?_⟩
  · -- the anchor
    filter_upwards [hψ.tendsto_atTop.eventually hev_a] with i hi
    refine (L.mem_truncInterval_carrier (hdom i)).2 ⟨?_, ?_⟩
    · rw [sub_sub_cancel]
      exact hi
    · rw [sub_sub_cancel]
      exact ha'T.le
  · -- the Nash floor
    filter_upwards [hψ.tendsto_atTop.eventually hY] with i hi
    have h := hN (ψ i) (hψN i)
    rw [h] at hi
    exact hi
  · -- compact windows lie in the truncated rows eventually
    rcases le_or_gt a b with hle | hlt
    · have ha : a ∈ L.limit.times ∩ Iic (x₁.time : ℝ) := hab (left_mem_Icc.2 hle)
      have haT : a ∈ limitTimes Tinf := L.limit.subset ha.1
      filter_upwards [hψ.tendsto_atTop.eventually (L.T_tendsto.eventually (lt_mem_nhds haT.2))]
        with i hi
      intro y hy
      have hy' := hab hy
      exact (L.mem_truncInterval_carrier (hdom i)).2 ⟨⟨(L.limit.subset hy'.1).1,
        (ENNReal.ofReal_le_ofReal (by linarith [hy.1])).trans_lt hi⟩, hy'.2⟩
    · exact Filter.Eventually.of_forall fun i => by
        rw [Icc_eq_empty_of_lt hlt]
        exact empty_subset _
  · -- the last field
    intro w hw r hr hwr
    have hw' : ((ι w).time : ℝ) + σ ≤ x₁.time := by rw [hιt]; exact hw
    exact L.truncRadius_le_of_rad hκ hrad hφN hR₀ (ι w) hw' r hr hwr

end RicciFlow.Bamler.Structure
