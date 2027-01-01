/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoStaticChartChildrenProof
import RicciFlow.Bamler.Structure.Thm1560SurvivalLeavesProof

/-! # Worldline completeness of the static codimension-two limit, over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`,
lines 5826–5829: "by Lemma `Lem_tdrrm` every trajectory `γ` of `∂_𝔱` with `𝔱(γ(t)) = t` is
defined on an interval of the form `(-∞, t*)` for some `t* ≤ 0` with the property that
`lim_{t ↗ t*} f_∞(t) = ∞` if `t* < 0`. This, however, would contradict the identities
(`eq_q_infty_idenitities`) ..., which implies that any such trajectory is defined over `ℝ₋`."

The frozen child `CodimTwoRegularWorldlineCompleteStatementGen E n`
(`CodimTwoStaticChartChildrenProof.lean`) is proved here
(`codimTwoRegularWorldlineComplete_of_children`) over:

* `CodimTwoWorldlineBackwardStatementGen E n` (**new child**): the first half of the sentence,
  "defined on `(-∞, t*)`": every regular point at a time `< 0` survives until every earlier time.
* `CodimTwoWorldlineForwardDeathStatementGen E n` (**new child**): the second half, read
  through Lemma 15.16(g) (`Lem_tdrrm_g`, l.4752–4760): if the worldline of `x` first fails to
  survive at `T = t* < 0`, then `K(x''; x(t)) → 0` as `t ↗ T` for every `x''` later than `T`
  (that is, `f_∞ → ∞` along the worldline, with every later base point).
* the existing `Thm1560NoEarlyDeathStatement E` (proved over `Thm1560SingularSliceNullStatement`,
  `thm1560NoEarlyDeath_of_singularSliceNull`) with its premises, the existing open nodes
  `Thm1560RicciFlatStatement E` and `Thm1560KernelIdentityStatement E`: this is the
  contradiction with `t* < 0` (here through the translation identity and the strong maximum
  principle, l.5515–5519, in place of the `q∞`-identities).

The hypothesis (B) `Thm1560RicciEnergyVanishes` of the bad rows is proved from the almost static
condition at scale `1` with `δᵢ → 0` (`codimTwo_ricciEnergyVanishes`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (backward completeness; Bamler III, l.5826–5828, from `Lem_tdrrm`).** In the
situation of `CodimTwoRegularWorldlineCompleteStatementGen`, every regular point `x` of the limit
with `𝔱(x) < 0` survives until every time `s ≤ 𝔱(x)`: the trajectory of `∂_𝔱` through `x` is
defined on an interval `(-∞, t*)`.

Why true. This is the paper's assertion "defined on an interval of the form `(-∞, t*)`",
attributed to Lemma 15.16 (`Lem_tdrrm`): by (g) every point `x' ∈ ℛ*` survives backward on
`(𝔱(x') - r̃²(x'), 𝔱(x')]`, and along a backward trajectory of the static limit the radius `r̃`
stays bounded below (`r̃ ≥ c √q∞` by the Claim `eq_tdrrm_q_bound`, with `∂_𝔱 q∞ = 0`). In the
model `ℝⁿ × ℝ₋` every worldline is complete. -/
def CodimTwoWorldlineBackwardStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ)))
      (hRC : IsBadRowSlabLimit X φ R C) (x : R.flow.regularPart),
      ((x : R.flow.SpaceTime).time : ℝ) < 0 → ∀ s : ℝ, s ≤ ((x : R.flow.SpaceTime).time : ℝ) →
        s ∈ (R.flow.regularPartSpacetime (isBadRowSlabLimit_ordConnected hRC)
          (isBadRowSlabLimit_nontrivial hRC)
          (isBadRowSlabLimit_compat hRC)).survivalTimes x

variable (E) in
/-- **Child (an early death makes the kernels vanish; Bamler III, l.5828–5829, from
`Lem_tdrrm` (g), l.4752–4760).** In the situation of
`CodimTwoRegularWorldlineCompleteStatementGen`, if a regular point `x` survives on
`[𝔱(x), T)`, `𝔱(x) < T < 0`, but not until `T`, then for every `x''` with `T < 𝔱(x'') < 0`,
`K(x''; x(t)) → 0` as `t ↗ T`.

Why true. This is the paper's "`lim_{t ↗ t*} f_∞(t) = ∞` if `t* < 0`" (from `Lem_tdrrm`), with
an arbitrary later base point in place of `x_∞`: Lemma 15.16(g) at a point `x(t)` close to `T`
gives `T* ≤ r̃²(x(t))` with `x(t)` surviving on `(t - r̃², t + T*)`; the radius `r̃` along the
worldline is bounded below (`r̃ ≥ c √q∞`, `∂_𝔱 q∞ = 0`, `∂_𝔱 y∞ = 0`), so `T* < r̃²` and
`t + T* = T` for `t` close to `T`, and the death clause of (g) gives
`sup_{B(x(t), r')(s)} K(x''; ·) → 0` as `s ↗ T`. In the model `ℝⁿ × ℝ₋` the hypotheses are never
met. -/
def CodimTwoWorldlineForwardDeathStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ)))
      (hRC : IsBadRowSlabLimit X φ R C) (x : R.flow.regularPart) (T : ℝ),
      ((x : R.flow.SpaceTime).time : ℝ) < T → T < 0 →
      Ico ((x : R.flow.SpaceTime).time : ℝ) T ⊆
        (R.flow.regularPartSpacetime (isBadRowSlabLimit_ordConnected hRC)
          (isBadRowSlabLimit_nontrivial hRC) (isBadRowSlabLimit_compat hRC)).survivalTimes x →
      T ∉ (R.flow.regularPartSpacetime (isBadRowSlabLimit_ordConnected hRC)
          (isBadRowSlabLimit_nontrivial hRC) (isBadRowSlabLimit_compat hRC)).survivalTimes x →
      ∀ x'' : R.flow.SpaceTime, T < (x''.time : ℝ) → (x''.time : ℝ) < 0 →
        (R.flow.regularPartSpacetime (isBadRowSlabLimit_ordConnected hRC)
          (isBadRowSlabLimit_nontrivial hRC) (isBadRowSlabLimit_compat hRC)).SupTendstoZero
          {x} T (fun z => R.flow.regularPartHeatKernel x'' z)

/-! ## Elementary lemmas -/

/-- **Survival times are a neighbourhood of each interior survival time**: if `x` survives until
`σ` and `I` is a neighbourhood of `σ`, so is `I'_x` (the chart through `x(σ)` has relatively
open times, all of them survival times of `x`, `times_subset_survivalTimes`). -/
theorem survivalTimes_mem_nhds_of_mem {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜]
    {𝓢 : RicciFlow.Geometry.RicciFlowSpacetime I 𝓜} {x : 𝓜} {σ : ℝ}
    (hσ : σ ∈ 𝓢.survivalTimes x) (hI : I ∈ 𝓝 σ) : 𝓢.survivalTimes x ∈ 𝓝 σ := by
  obtain ⟨φ, hφ, ⟨b, ⟨s', hs'⟩⟩, hb⟩ := 𝓢.exists_mem_range (𝓢.survivalPoint x σ)
  obtain rfl : s' = σ := (φ.time_eq_of_apply_eq hb).symm.trans (𝓢.time_survivalPoint hσ)
  have hsub := RicciFlow.Geometry.RicciFlowSpacetime.times_subset_survivalTimes hφ hs' hb.symm
  have hn : φ.times ∈ 𝓝[I] s' := φ.times_mem_nhdsWithin s' hs'
  rw [nhdsWithin_eq_nhds.2 hI] at hn
  exact mem_of_superset hn hsub

/-- **The first exit time.** If `S ∋ t` is a neighbourhood of each of its
negative points, and no `T ∈ (t, 0)` is a first exit time (`[t, T) ⊆ S`, `T ∉ S`), then `S`
contains `[t, 0)`. -/
theorem mem_of_no_first_exit {S : Set ℝ} {t s : ℝ} (ht : t ∈ S)
    (hopen : ∀ σ ∈ S, σ < 0 → S ∈ 𝓝 σ) (hts : t ≤ s) (hs0 : s < 0)
    (hexit : ∀ T, t < T → T < 0 → Ico t T ⊆ S → T ∉ S → False) : s ∈ S := by
  by_contra hsS
  set A : Set ℝ := {σ | σ ∈ Icc t s ∧ σ ∉ S}
  have hsA : s ∈ A := ⟨⟨hts, le_rfl⟩, hsS⟩
  have hne : A.Nonempty := ⟨s, hsA⟩
  have hbdd : BddBelow A := ⟨t, fun σ h => h.1.1⟩
  set T : ℝ := sInf A
  have hTs : T ≤ s := csInf_le hbdd hsA
  have htT : t ≤ T := le_csInf hne fun σ h => h.1.1
  have hIco : Ico t T ⊆ S := by
    intro σ hσ
    by_contra hσS
    have : T ≤ σ := csInf_le hbdd ⟨⟨hσ.1, by linarith [hσ.2]⟩, hσS⟩
    linarith [hσ.2]
  have hTS : T ∉ S := by
    intro hTS
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hopen T hTS (by linarith))
    obtain ⟨a, haA, haT⟩ := exists_lt_of_csInf_lt hne (show T < T + ε by linarith)
    have hTa : T ≤ a := csInf_le hbdd haA
    apply haA.2
    apply hball
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith, haT⟩
  have htT' : t < T := lt_of_le_of_ne htT fun h => hTS (h ▸ ht)
  exact hexit T htT' (by linarith) hIco hTS

/-- **Hypothesis (B) for the bad rows**: `(δᵢ, 1)`-static with `δᵢ → 0` (eventually) gives the
vanishing of the Ricci energy on every compact subinterval of `(-∞, 0)` (as in
`thm1560RicciEnergyVanishes_of_static`). -/
theorem codimTwo_ricciEnergyVanishes {n : ℕ} {Y : ℝ} {X : ℕ → CodimTwoBadRowGen.{u} E n Y}
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hst : ∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) :
    Thm1560RicciEnergyVanishes (fun i => (X i).toLimitRow) := by
  intro t₁ t₂ ht₂
  set ε : ℝ := min (-t₂) (1 / (|t₁| + 1))
  have hε0 : 0 < ε := lt_min (by linarith) (by positivity)
  have hev : ∀ᶠ i in atTop, δ i < ε := hδ.eventually (gt_mem_nhds hε0)
  have hup : Tendsto (fun i => ENNReal.ofReal (δ i)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hev, hst] with i hi hA
  have hδ0 : 0 < δ i := hA.epsilon_pos
  have hε2 : δ i ≤ -t₂ := hi.le.trans (min_le_left _ _)
  have hε1 : δ i ≤ 1 / (|t₁| + 1) := hi.le.trans (min_le_right _ _)
  have hinv : |t₁| + 1 ≤ (δ i)⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hδ0]
    simpa using hε1
  have hsub : Icc ((X i).T + t₁) ((X i).T + t₂) ⊆
      Icc (splittingStart (X i).T (δ i) 1) (splittingEnd (X i).T (δ i) 1) := by
    apply Icc_subset_Icc
    · simp only [splittingStart, one_pow, mul_one]
      have := neg_abs_le t₁
      linarith
    · simp only [splittingEnd, one_pow, mul_one]
      linarith
  have hE := hA.ricci_energy
  simp only [staticRicciEnergy, one_pow, ENNReal.ofReal_one, one_mul] at hE
  exact (lintegral_mono_set hsub).trans hE

/-! ## The glue -/

/-- **Forward survival** over the early-death child and `Thm1560NoEarlyDeathStatement`: a first
exit time `T < 0` would make every later kernel vanish along the worldline, which
`Thm1560NoEarlyDeathStatement` excludes. -/
theorem codimTwoWorldline_forward {n : ℕ}
    (hRic : Thm1560RicciFlatStatement.{u} E) (hK : Thm1560KernelIdentityStatement.{u} E)
    (hND : Thm1560NoEarlyDeathStatement.{u} E)
    (hF : CodimTwoWorldlineForwardDeathStatementGen.{u} E n)
    [NeZero (Module.finrank ℝ E)] (hE : Module.finrank ℝ E = n) (Y : ℝ)
    (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ)
    (htol : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) (hδ : Tendsto δ atTop (𝓝 0))
    (hsplit : ∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i))
    (hst : ∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p)
    (hss : ∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
        (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ)))
    (hRC : IsBadRowSlabLimit X φ R C) (x : R.flow.regularPart)
    (s : ℝ) (hxs : ((x : R.flow.SpaceTime).time : ℝ) ≤ s) (hs : s < 0) :
    s ∈ (R.flow.regularPartSpacetime (isBadRowSlabLimit_ordConnected hRC)
      (isBadRowSlabLimit_nontrivial hRC) (isBadRowSlabLimit_compat hRC)).survivalTimes x := by
  set 𝓢 := R.flow.regularPartSpacetime (isBadRowSlabLimit_ordConnected hRC)
    (isBadRowSlabLimit_nontrivial hRC) (isBadRowSlabLimit_compat hRC)
  have hZ := isLimitRowSlabLimit_of_isBadRowSlabLimit hRC
  have hB := codimTwo_ricciEnergyVanishes (X := X) hδ hst
  have ht : ((x : R.flow.SpaceTime).time : ℝ) ∈ 𝓢.survivalTimes x := by
    have h0 := 𝓢.time_mem_survivalTimes x
    rwa [regularPartSpacetime_time] at h0
  refine mem_of_no_first_exit ht
    (fun σ hσ hσ0 => survivalTimes_mem_nhds_of_mem hσ
      (by rw [hRC.2.1]; exact Iic_mem_nhds hσ0)) hxs hs ?_
  intro T hxT hT0 hIco hTS
  exact hND hRic hK Y (fun i => (X i).toLimitRow) htol hB φ R C hZ
    (isBadRowSlabLimit_ordConnected hRC) (isBadRowSlabLimit_nontrivial hRC)
    (isBadRowSlabLimit_compat hRC) x T hxT hT0 hIco
    (hF hE Y X y δ htol hδ hsplit hst hss φ R C hRC x T hxT hT0 hIco hTS)

/-- **Worldline completeness (`CodimTwoRegularWorldlineCompleteStatementGen`), over the two new
children and the existing Theorem 15.60 nodes** `Thm1560RicciFlatStatement`,
`Thm1560KernelIdentityStatement`, `Thm1560NoEarlyDeathStatement`. -/
theorem codimTwoRegularWorldlineComplete_of_children {n : ℕ}
    (hRic : Thm1560RicciFlatStatement.{u} E) (hK : Thm1560KernelIdentityStatement.{u} E)
    (hND : Thm1560NoEarlyDeathStatement.{u} E)
    (hBack : CodimTwoWorldlineBackwardStatementGen.{u} E n)
    (hF : CodimTwoWorldlineForwardDeathStatementGen.{u} E n) :
    CodimTwoRegularWorldlineCompleteStatementGen.{u} E n := by
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC x hx0 s hs
  rcases le_total s ((x : R.flow.SpaceTime).time : ℝ) with hle | hle
  · exact hBack hE Y X y δ htol hδ hsplit hst hss φ R C hRC x hx0 s hle
  · exact codimTwoWorldline_forward hRic hK hND hF hE Y X y δ htol hδ hsplit hst hss φ R C hRC
      x s hle hs

/-- **Worldline completeness over the nullity of the singular slices** (the existing
`thm1560NoEarlyDeath_of_singularSliceNull`) in place of `Thm1560NoEarlyDeathStatement`. -/
theorem codimTwoRegularWorldlineComplete_of_singularSliceNull {n : ℕ}
    (hRic : Thm1560RicciFlatStatement.{u} E) (hK : Thm1560KernelIdentityStatement.{u} E)
    (hnull : Thm1560SingularSliceNullStatement.{u} E)
    (hBack : CodimTwoWorldlineBackwardStatementGen.{u} E n)
    (hF : CodimTwoWorldlineForwardDeathStatementGen.{u} E n) :
    CodimTwoRegularWorldlineCompleteStatementGen.{u} E n :=
  codimTwoRegularWorldlineComplete_of_children hRic hK
    (thm1560NoEarlyDeath_of_singularSliceNull hnull) hBack hF

/-- **The static chart child** over the two new children and the existing nodes. -/
theorem codimTwoRegularPointStaticChart_of_worldlineChildren {n : ℕ}
    (hRic : Thm1560RicciFlatStatement.{u} E) (hK : Thm1560KernelIdentityStatement.{u} E)
    (hnull : Thm1560SingularSliceNullStatement.{u} E)
    (hBack : CodimTwoWorldlineBackwardStatementGen.{u} E n)
    (hF : CodimTwoWorldlineForwardDeathStatementGen.{u} E n) :
    CodimTwoRegularPointStaticChartStatementGen.{u} E n :=
  codimTwoRegularPointStaticChart_of_worldlineComplete
    (codimTwoRegularWorldlineComplete_of_singularSliceNull hRic hK hnull hBack hF)

end RicciFlow.Bamler.Structure
