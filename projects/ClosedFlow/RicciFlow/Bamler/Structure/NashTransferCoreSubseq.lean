/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashLocalGaussianProof
import RicciFlow.Bamler.Structure.NashLocalGaussianAdapterPiece
import RicciFlow.Bamler.Structure.NashLowerBoundPiece
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealization
import RicciFlow.Bamler.MetricFlow.LocalLimitW1Convergence

/-! # The primed Nash transfer core by the subsequence principle

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_NN_in_limit` (a), (c)
(l.5251, l.5256, proof l.5306–5323), with `Lem_tdrrm` (l.4741) and
`Thm_SS_dimension_bound_limit` (b) (l.4996) along the subsequence of `Lem_tdrrm`, and the
monotonicity of the pointed Nash entropy in the scale (Bamler I, Proposition 5.2).

`NashTransferCoreStatement' E` asks for one scale `r > 0` at which, eventually along the
GIVEN sequence, the window `[t_k - r², t_k]` lies in the row's domain and
`𝒩_{x_k}(r²) ≥ -ε`. The null child `NashSmallScaleNullAeStatement' E` asks for
`ν_{z;s}(𝒮*_s) = 0` with `𝒮*` the complement of `ℛ*` of the GIVEN sequence; the radius tree of
Theorem 15.28 gives nullity only for `𝒮*` of a SUBSEQUENCE (`ℛ*` only grows under passing to
subsequences, `Box210NullEvery.lean`). This file closes the core over the subsequence form.

* `NashSmallScaleNullAeSubseqStatement' E` (**child**): for every limit point `z` there is a
  subsequence `ψ` along which, for almost every earlier limit time `s`, `ν_{z;s}` gives the
  complement of `ℛ*` OF THE SUBSEQUENCE measure zero.
* `nashSmallScaleNullAeSubseq'_of_given`: the given-sequence child implies it (`ψ = id`), so
  the new child is no stronger than the old one.
* `nashTransferCore'_of_localNull`: the core's conclusion in ONE setting from the null condition
  of that setting at `z = X none`, through the proved lower bound
  (`nashSmallScaleLowerBound'_of_every nashLocalGaussianEvery'`), `exists_small_scale_of_ae`
  and the proved entropy convergence `nashTransferEntropyConvergence'`.
* `nashTransferCore'_of_subseq`: `NashTransferCoreStatement' E` over the child alone. If no `r`
  worked, a diagonal subsequence `σ` would have rows bad at the scale `1/(j+1)`; along a further
  subsequence `σ ∘ ψ` the child and `nashTransferCore'_of_localNull` give a scale `r` good
  eventually, and the scale monotonicity (`pointedNashEntropy_antitoneOn_window`) makes the rows
  good at every smaller scale, in particular at `1/(ψ i + 1) < r`, a contradiction.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology Manifold ContDiff
universe u uE
namespace RicciFlow.Bamler.Structure

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **Child: the null condition at almost every earlier time along a subsequence, primed rows**
(Bamler III `Lem_tdrrm` (a)–(c), l.4741–4752, with `Thm_SS_dimension_bound_limit` (b), l.4996,
proof l.5017, for the subsequence). In the core's setting with restriction-branch rows of
bounded pole times, for every limit point `z` there is a subsequence `ψ` such that, for almost
every earlier limit time `s < 𝔱(z)`, `ν_{z;s}(𝒮*_s(ψ)) = 0`, where `𝒮*(ψ)` is the complement of
`ℛ* = smoothSet` of the correspondence reindexed along `ψ` (`Setting.comp_strictMono`).

*Why true.* `Lem_tdrrm` gives a subsequence `ψ` and `r̃_Rm` with `r̃_Rm = 0` on `𝒮*(ψ)` ((b)).
Theorem 15.28(a), (b) bound `{r̃_Rm = 0}` by `C r^{-n-2+Δ-ε}` neighbourhoods `P*(q; r)`
(`Δ = 4`, `Cor_working_ass_holds`, l.5997, from the noncollapsing of the rows), and the pole mass
bound `Lem_nu_Pstar_bound` (l.4668) makes it `ν_{z;s}`-null at almost every `s`. Unlike
`NashSmallScaleNullAeStatement'` it does not need `𝒮*` of the given sequence, which is contained
in `{r̃_Rm = 0}` only a posteriori (`Cor_RRstar_RR`). It is implied by the given-sequence child
(`nashSmallScaleNullAeSubseq'_of_given`). -/
def NashSmallScaleNullAeSubseqStatement' : Prop :=
  ∀ {I : Option ℕ → Set ℝ} (P : ∀ o, MetricFlowPair.{u} (I o)) {A : Set ℝ}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A) (W : Set ℝ)
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial),
    ∀ (τ₀ Y₀ : ℝ), 0 < τ₀ → ∀ ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)),
    (∃ T : ℝ, ∀ k, (ρ k).top ≤ T) →
    ∀ z : (P none).flow.SpaceTime, ∃ ψ : ℕ → ℕ, ∃ hψ : StrictMono ψ,
      ∀ᵐ s : ℝ, ∀ hs : s ∈ (P none).times, ∀ hlt : s < (z.time : ℝ),
        (P none).flow.kernel ⟨s, hs⟩ z.time (show s ≤ (z.time : ℝ) from hlt.le) z.point
          {y | (⟨⟨s, hs⟩, y⟩ : (P none).flow.SpaceTime) ∉
            smoothSet (C.reindex (Option.map ψ)) W (hS.comp_strictMono hψ).ordConnected_times
              (fun o => hIn (o.map ψ)) (hS.comp_strictMono hψ).regularPartsCompatible'} = 0

variable {E}

/-- **The given-sequence null child implies the subsequence one** (with `ψ = id`, applying the
given-sequence child to the setting reindexed along `id`). -/
theorem nashSmallScaleNullAeSubseq'_of_given (h : NashSmallScaleNullAeStatement'.{u} E) :
    NashSmallScaleNullAeSubseqStatement'.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop z
  obtain ⟨T, hT⟩ := hTop
  exact ⟨id, strictMono_id, h (fun o => P (o.map id)) (C.reindex (Option.map id)) W
    (hS.comp_strictMono strictMono_id) (fun o => hIn (o.map id)) τ₀ Y₀ hτ₀
    (fun k => ρ (id k)) ⟨T, fun k => hT (id k)⟩ z⟩

/-- **The core's conclusion in one setting from the null condition of that setting.** The proved
lower bound gives `δ`; the null condition and `exists_small_scale_of_ae` give a good scale
`r < δ` with `𝒩_z(r²) ≥ -ε/2`; the proved entropy convergence at `r` passes it to the rows. -/
theorem nashTransferCore'_of_localNull
    {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A} {W : Set ℝ}
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) (hIn : ∀ o, (P o).times.Nontrivial)
    {τ₀ Y₀ : ℝ} (hτ₀ : 0 < τ₀) (ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k)))
    (hTop : ∃ T : ℝ, ∀ k, (ρ k).top ≤ T)
    (X : ∀ o, (P o).flow.SpaceTime) (hreg : X none ∈ (P none).flow.regularPart)
    (htop : ∃ s ∈ I none, ((X none).time : ℝ) < s)
    (hconv : C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W)
    (hnull : ∀ᵐ s : ℝ, ∀ hs : s ∈ (P none).times, ∀ hlt : s < ((X none).time : ℝ),
      (P none).flow.kernel ⟨s, hs⟩ (X none).time (show s ≤ ((X none).time : ℝ) from hlt.le)
        (X none).point
        {y | (⟨⟨s, hs⟩, y⟩ : (P none).flow.SpaceTime) ∉
          smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ k in atTop,
      Icc (((X (some k)).time : ℝ) - r ^ 2) (X (some k)).time ⊆ (ρ k).D ∧
      -ε ≤ pointedNashEntropy (ρ k).metric (ρ k).kernel
        (((X (some k)).time : ℝ) - r ^ 2) (X (some k)).time ((ρ k).point (X (some k))) := by
  obtain ⟨δ, hδ, hB⟩ := nashSmallScaleLowerBound'_of_every nashLocalGaussianEvery' P C W hS hIn
    τ₀ Y₀ hτ₀ ρ hTop (X none) hreg htop (ε / 2) (half_pos hε)
  have hT := hS.ordConnected_times none
  have hlow' : ∃ s ∈ (P none).times, s < ((X none).time : ℝ) := by
    obtain ⟨s, hs, hst⟩ := hS.leftOpen none _ ((P none).subset (X none).time.2)
    exact ⟨s, hS.fullyDefined none hs, hst⟩
  obtain ⟨r, hr, hrδ, hbase, hQ⟩ := exists_small_scale_of_ae hT (X none).time.2 hlow'
    (fun s hs => ∀ hlt : s < ((X none).time : ℝ),
      (P none).flow.kernel ⟨s, hs⟩ (X none).time (show s ≤ ((X none).time : ℝ) from hlt.le)
        (X none).point
        {y | (⟨⟨s, hs⟩, y⟩ : (P none).flow.SpaceTime) ∉
          smoothSet C W hS.ordConnected_times hIn hS.regularPartsCompatible'} = 0)
    (hnull.mono fun s h hs hlt _ => h hs hlt) hδ
  have h0 := hQ (sub_lt_self _ (pow_pos hr 2))
  have hN := hB r hr hrδ hbase h0
  refine ⟨r, hr, ?_⟩
  have hlim := nashTransferEntropyConvergence' E P C W hS hIn τ₀ Y₀ hτ₀ ρ hTop X r hr hbase
    hconv h0
  have hlt : -ε < limitPointedNash (P none).flow (Module.finrank ℝ E) (X none) (r ^ 2) := by
    linarith
  filter_upwards [NashSupportRow.eventually_Icc_subset hS (fun k => (ρ k).toNashSupportRow) X
    hbase hconv, hlim.eventually (lt_mem_nhds hlt)] with k hk hk2
  exact ⟨hk, hk2.le⟩

/-- **The primed Nash transfer core over the subsequence null child** (Bamler III
`Thm_NN_in_limit` (a), (c), with the subsequence principle and the scale monotonicity of the
pointed Nash entropy, Bamler I, Proposition 5.2). -/
theorem nashTransferCore'_of_subseq (hnull : NashSmallScaleNullAeSubseqStatement'.{u} E) :
    NashTransferCoreStatement'.{u} E := by
  intro I P A C W hS τ₀ Y₀ hτ₀ ρ hTop X hreg htop hconv ε hε
  have hIn : ∀ o, (P o).times.Nontrivial := fun o =>
    hS.nontrivial_times o ⟨_, (X o).time.2⟩
  obtain ⟨T, hT⟩ := hTop
  let good : ℕ → ℝ → Prop := fun k r =>
    Icc (((X (some k)).time : ℝ) - r ^ 2) (X (some k)).time ⊆ (ρ k).D ∧
      -ε ≤ pointedNashEntropy (ρ k).metric (ρ k).kernel
        (((X (some k)).time : ℝ) - r ^ 2) (X (some k)).time ((ρ k).point (X (some k)))
  -- good scales are downward closed
  have hmono : ∀ k (r r' : ℝ), 0 < r' → r' ≤ r → good k r → good k r' := by
    intro k r r' hr' hrr ⟨hIcc, hN⟩
    have hr : 0 < r := hr'.trans_le hrr
    set tk : ℝ := ((X (some k)).time : ℝ) with htk
    have hsq : r' ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hr'.le hrr 2
    refine ⟨fun y hy => hIcc ⟨by linarith [hy.1], hy.2⟩, ?_⟩
    have hanti := pointedNashEntropy_antitoneOn_window (ρ k).isRicciFlowOn (ρ k).isKernel
      (sub_lt_self tk (pow_pos hr 2)) hIcc ((ρ k).point (X (some k)))
    have hm1 : r' ^ 2 ∈ Ioc (0 : ℝ) (tk - (tk - r ^ 2)) :=
      ⟨pow_pos hr' 2, by rw [sub_sub_cancel]; exact hsq⟩
    have hm2 : r ^ 2 ∈ Ioc (0 : ℝ) (tk - (tk - r ^ 2)) :=
      ⟨pow_pos hr 2, by rw [sub_sub_cancel]⟩
    have hmono := hanti hm1 hm2 hsq
    simp only at hmono
    linarith
  -- along every subsequence, a further subsequence has a good scale
  have hsub : ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ r : ℝ, 0 < r ∧ ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᶠ i in atTop, good (σ (ψ i)) r := by
    intro σ hσ
    have hSσ := hS.comp_strictMono hσ
    obtain ⟨ψ, hψ, hnψ⟩ := hnull (fun o => P (o.map σ)) (C.reindex (Option.map σ)) W hSσ
      (fun o => hIn (o.map σ)) τ₀ Y₀ hτ₀ (fun k => ρ (σ k)) ⟨T, fun k => hT (σ k)⟩ (X none)
    obtain ⟨r, hr, hev⟩ := nashTransferCore'_of_localNull (hSσ.comp_strictMono hψ)
      (fun o => hIn ((o.map ψ).map σ)) hτ₀ (fun k => ρ (σ (ψ k)))
      ⟨T, fun k => hT (σ (ψ k))⟩ (fun o => X ((o.map ψ).map σ)) hreg htop
      ((hconv.comp_strictMono hσ).comp_strictMono hψ) hnψ hε
    exact ⟨r, hr, ψ, hψ, hev⟩
  by_contra hcon
  have hbad : ∀ j : ℕ, ∃ᶠ k in atTop, ¬ good k (1 / ((j : ℝ) + 1)) := by
    intro j
    exact Filter.not_eventually.mp fun hgood => hcon ⟨1 / ((j : ℝ) + 1), by positivity, hgood⟩
  obtain ⟨σ, hσ, hσbad⟩ := Filter.extraction_forall_of_frequently hbad
  obtain ⟨r, hr, ψ, hψ, hev⟩ := hsub σ hσ
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
  obtain ⟨i, hgood, hi⟩ := (hev.and (eventually_ge_atTop N)).exists
  have hNi : N ≤ ψ i := hi.trans (hψ.id_le i)
  have hsc : 1 / ((ψ i : ℝ) + 1) ≤ r := by
    refine le_trans ?_ hN.le
    gcongr
  exact hσbad (ψ i) (hmono _ r _ (by positivity) hsc hgood)

end RicciFlow.Bamler.Structure
