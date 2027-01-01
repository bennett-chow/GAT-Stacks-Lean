/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueCenterConsistencyChartChangeOneSide

/-! # The chart change at a uniform scale

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21), gluing of the chartwise maps; Hamilton 1995, §4.

`lrgccChartChange` proves child 3 of `LimitRowGlueCenterConsistency.lean`,
`LrgccChartChangeStatement E`.

*Proof.* The statement is local in the matched pair `p ∈ Q`, so by compactness it suffices to
treat the pairs near one `p₀ = ((σ₀, z₀), (σ₀, w₀))` (`lrgccChg_localize`). There,
`lrgccChartChange_oneSide`, applied in both directions, gives the chart transitions `θ`, `θ'`
and, for large `k` and times `s` near `σ₀`, the maps `χ = θ ∘ lrgcRead τ^{α₂α}_k (s, ·)` and
`χ' = θ' ∘ lrgcRead τ^{αα₂}_k (s, ·)` with `Ψ₁ = Ψ₂ ∘ χ`, `Ψ₂ = Ψ₁ ∘ χ'` and `Ψ₁`, `Ψ₂` injective
near `z₀`, `w₀` (`Ψ` the slice reads). On `U' = {z ∈ U₀ : χ z ∈ V₀, χ' (χ z) ∈ U₀}` and its mirror
`V'` the two maps are mutually inverse by injectivity (`lrgccChg_inverse`). Continuity of `θ`,
`θ'` at `z₀`, `w₀` and the uniform closeness of the reads to the identity put a ball of fixed
radius into `U'` and `V'`; uniform continuity of `θ`, `θ'` near `z₀`, `w₀` and `θ p.1.2 = p.2.2`
(the matching and injectivity of the charts) give `ε` from `δ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Manifold
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-! ## Two generic lemmas -/

/-- A finite family of positive numbers has a positive lower bound. -/
private theorem lrgccChg_exists_pos_le {ι : Type*} (t : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ t, 0 < f i) : ∃ r : ℝ, 0 < r ∧ ∀ i ∈ t, r ≤ f i := by
  rcases t.eq_empty_or_nonempty with rfl | ht
  · exact ⟨1, one_pos, by simp⟩
  · exact ⟨t.inf' ht f, (Finset.lt_inf'_iff ht).2 hf, fun i hi => Finset.inf'_le f hi⟩

/-- **Localization by compactness.** A property `P k p r ε δ`, monotone in `r` and `ε`, which holds
near every point of a compact `Q` at a scale `r` and with `ε` depending on `δ`, holds on all of
`Q` at a uniform scale. -/
private theorem lrgccChg_localize {X : Type*} [TopologicalSpace X] {Q : Set X}
    (hQ : IsCompact Q) (P : ℕ → X → ℝ → ℝ → ℝ → Prop)
    (hmono : ∀ k p r ε δ r' ε', r' ≤ r → ε' ≤ ε → P k p r ε δ → P k p r' ε' δ)
    (hloc : ∀ p₀ ∈ Q, ∃ N ∈ 𝓝 p₀, ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ k in atTop, ∀ p ∈ Q, p ∈ N → P k p r ε δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k in atTop, ∀ p ∈ Q,
      P k p r ε δ := by
  choose N hN r hr hε using hloc
  obtain ⟨t, ht⟩ := hQ.elim_nhds_subcover' N hN
  obtain ⟨r₀, hr₀, hr₀t⟩ := lrgccChg_exists_pos_le t (fun x => r x x.2) fun x _ => hr x x.2
  refine ⟨r₀, hr₀, fun δ hδ => ?_⟩
  choose ε hεpos hev using fun x : Q => hε x x.2 δ hδ
  obtain ⟨ε₀, hε₀, hε₀t⟩ := lrgccChg_exists_pos_le t ε fun x _ => hεpos x
  refine ⟨ε₀, hε₀, ?_⟩
  filter_upwards [(Filter.eventually_all_finset t).2 fun x _ => hev x] with k hk p hp
  obtain ⟨x, hxt, hpx⟩ := mem_iUnion₂.1 (ht hp)
  exact hmono k p _ _ δ _ _ (hr₀t x hxt) (hε₀t x hxt) (hk x hxt p hp hpx)

/-- **Mutual inverses from injectivity.** If `Ψ₁ = Ψ₂ ∘ χ` on `U₀`, `Ψ₂ = Ψ₁ ∘ χ'` on `V₀`, with
`Ψ₁`, `Ψ₂` injective there and `χ`, `χ'` continuous, then on the open sets
`U' = {z ∈ U₀ : χ z ∈ V₀, χ' (χ z) ∈ U₀}` and `V' = {w ∈ V₀ : χ' w ∈ U₀, χ (χ' w) ∈ V₀}` the
maps `χ`, `χ'` are mutually inverse bijections. -/
private theorem lrgccChg_inverse {X X₂ N : Type*} [TopologicalSpace X] [TopologicalSpace X₂]
    {Ψ₁ : X → N} {Ψ₂ : X₂ → N} {χ : X → X₂} {χ' : X₂ → X} {U₀ : Set X} {V₀ : Set X₂}
    (hU₀ : IsOpen U₀) (hV₀ : IsOpen V₀) (hχ : ContinuousOn χ U₀) (hχ' : ContinuousOn χ' V₀)
    (h₁ : ∀ z ∈ U₀, Ψ₁ z = Ψ₂ (χ z)) (h₂ : ∀ w ∈ V₀, Ψ₂ w = Ψ₁ (χ' w))
    (hi₁ : ∀ z ∈ U₀, ∀ z' ∈ U₀, Ψ₁ z = Ψ₁ z' → z = z')
    (hi₂ : ∀ w ∈ V₀, ∀ w' ∈ V₀, Ψ₂ w = Ψ₂ w' → w = w') :
    ∃ (U' : Set X) (V' : Set X₂), IsOpen U' ∧ IsOpen V' ∧ U' ⊆ U₀ ∧ V' ⊆ V₀ ∧
      MapsTo χ U' V' ∧ MapsTo χ' V' U' ∧ (∀ z ∈ U', χ' (χ z) = z) ∧
      (∀ w ∈ V', χ (χ' w) = w) ∧
      (∀ z ∈ U₀, χ z ∈ V₀ → χ' (χ z) ∈ U₀ → z ∈ U') ∧
      (∀ w ∈ V₀, χ' w ∈ U₀ → χ (χ' w) ∈ V₀ → w ∈ V') := by
  have hinv₁ : ∀ z ∈ U₀, χ z ∈ V₀ → χ' (χ z) ∈ U₀ → χ' (χ z) = z := fun z hz hz₁ hz₂ =>
    hi₁ _ hz₂ _ hz ((h₂ _ hz₁).symm.trans (h₁ _ hz).symm)
  have hinv₂ : ∀ w ∈ V₀, χ' w ∈ U₀ → χ (χ' w) ∈ V₀ → χ (χ' w) = w := fun w hw hw₁ hw₂ =>
    hi₂ _ hw₂ _ hw ((h₁ _ hw₁).symm.trans (h₂ _ hw).symm)
  refine ⟨U₀ ∩ χ ⁻¹' (V₀ ∩ χ' ⁻¹' U₀), V₀ ∩ χ' ⁻¹' (U₀ ∩ χ ⁻¹' V₀),
    hχ.isOpen_inter_preimage hU₀ (hχ'.isOpen_inter_preimage hV₀ hU₀),
    hχ'.isOpen_inter_preimage hV₀ (hχ.isOpen_inter_preimage hU₀ hV₀),
    inter_subset_left, inter_subset_left, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro z ⟨hz, hz₁, hz₂⟩
    have he := hinv₁ z hz hz₁ hz₂
    refine ⟨hz₁, hz₂, ?_⟩
    rw [mem_preimage, he]
    exact hz₁
  · rintro w ⟨hw, hw₁, hw₂⟩
    have he := hinv₂ w hw hw₁ hw₂
    refine ⟨hw₁, hw₂, ?_⟩
    rw [mem_preimage, he]
    exact hw₁
  · rintro z ⟨hz, hz₁, hz₂⟩
    exact hinv₁ z hz hz₁ hz₂
  · rintro w ⟨hw, hw₁, hw₂⟩
    exact hinv₂ w hw hw₁ hw₂
  · exact fun z hz hz₁ hz₂ => ⟨hz, hz₁, hz₂⟩
  · exact fun w hw hw₁ hw₂ => ⟨hw, hw₁, hw₂⟩

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Main

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
    {κ : ℕ → ℕ}

/-- The conclusion of `LrgccChartChangeStatement` at one index `k` and one matched pair `p`, at
scale `r` and with `ε` for `δ`. -/
private def lrgccChgConcl (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    (α : A.ι) (c : R.flow.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) (α₂ : A.ι)
    (c₂ : R.flow.RegularChart)
    (c₂' : OpenPartialHomeomorph c₂.Carrier (EuclideanSpace ℝ (Fin c₂.dim))) (k : ℕ)
    (p : (ℝ × EuclideanSpace ℝ (Fin c.dim)) × (ℝ × EuclideanSpace ℝ (Fin c₂.dim)))
    (r ε δ : ℝ) : Prop :=
  ∀ (h₁ : p.1.1 ∈ c.times) (h₂ : p.1.1 ∈ c₂.times),
  ∃ (U' : Set (EuclideanSpace ℝ (Fin c.dim)))
    (V' : Set (EuclideanSpace ℝ (Fin c₂.dim)))
    (χ : EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c₂.dim))
    (χ' : EuclideanSpace ℝ (Fin c₂.dim) → EuclideanSpace ℝ (Fin c.dim)),
    IsOpen U' ∧ IsOpen V' ∧ Metric.ball p.1.2 r ⊆ U' ∧ Metric.ball p.2.2 r ⊆ V' ∧
    ContDiffOn ℝ 1 χ U' ∧ ContDiffOn ℝ 1 χ' V' ∧ MapsTo χ U' V' ∧ MapsTo χ' V' U' ∧
    (∀ z ∈ U', χ' (χ z) = z) ∧ (∀ w ∈ V', χ (χ' w) = w) ∧
    MapsTo χ (Metric.ball p.1.2 ε) (Metric.ball p.2.2 δ) ∧
    MapsTo χ' (Metric.ball p.2.2 ε) (Metric.ball p.1.2 δ) ∧
    (∀ z ∈ U', MDifferentiableAt (𝓡 c.dim) 𝓘(ℝ, E)
      (lrstSliceRead (A.map α k) c c' p.1.1 h₁) z) ∧
    (∀ w ∈ V', MDifferentiableAt (𝓡 c₂.dim) 𝓘(ℝ, E)
      (lrstSliceRead (A.map α₂ k) c₂ c₂' p.1.1 h₂) w) ∧
    (∀ z ∈ U', lrstSliceRead (A.map α k) c c' p.1.1 h₁ z =
      lrstSliceRead (A.map α₂ k) c₂ c₂' p.1.1 h₂ (χ z)) ∧
    ∀ w ∈ V', ∀ w' ∈ V', lrstSliceRead (A.map α₂ k) c₂ c₂' p.1.1 h₂ w =
      lrstSliceRead (A.map α₂ k) c₂ c₂' p.1.1 h₂ w' → w = w'

/-- The conclusion is monotone in the scale `r` and in `ε`. -/
private theorem lrgccChgConcl_mono (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    (α : A.ι) (c : R.flow.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) (α₂ : A.ι)
    (c₂ : R.flow.RegularChart)
    (c₂' : OpenPartialHomeomorph c₂.Carrier (EuclideanSpace ℝ (Fin c₂.dim))) (k : ℕ)
    (p : (ℝ × EuclideanSpace ℝ (Fin c.dim)) × (ℝ × EuclideanSpace ℝ (Fin c₂.dim)))
    {r ε δ r' ε' : ℝ} (hr : r' ≤ r) (hε : ε' ≤ ε)
    (h : lrgccChgConcl A α c c' α₂ c₂ c₂' k p r ε δ) :
    lrgccChgConcl A α c c' α₂ c₂ c₂' k p r' ε' δ := by
  intro h₁ h₂
  obtain ⟨U', V', χ, χ', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h h₁ h₂
  exact ⟨U', V', χ, χ', h1, h2, (Metric.ball_subset_ball hr).trans h3,
    (Metric.ball_subset_ball hr).trans h4, h5, h6, h7, h8, h9, h10,
    h11.mono_left (Metric.ball_subset_ball hε), h12.mono_left (Metric.ball_subset_ball hε), h13⟩

/-- **The chart change near one matched pair.** Near every `p₀ ∈ Q` the conclusion of
`LrgccChartChangeStatement` holds at a fixed scale, with `ε` depending on `δ`. -/
private theorem lrgccChg_local (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    (T : LimitRowGlueTransition A) (hTI : R.flow.TransitionsTimeIndependent)
    (α : A.ι) (c : R.flow.RegularChart)
    {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))}
    (hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier) (α₂ : A.ι)
    (c₂ : R.flow.RegularChart)
    {c₂' : OpenPartialHomeomorph c₂.Carrier (EuclideanSpace ℝ (Fin c₂.dim))}
    (hc₂' : c₂' ∈ atlas (EuclideanSpace ℝ (Fin c₂.dim)) c₂.Carrier)
    {Q : Set ((ℝ × EuclideanSpace ℝ (Fin c.dim)) × (ℝ × EuclideanSpace ℝ (Fin c₂.dim)))}
    (hmatch : ∀ p ∈ Q, p.1 ∈ lrstChartRegion₀ c c' (A.dom α) ∧
      p.2 ∈ lrstChartRegion₀ c₂ c₂' (A.dom α₂) ∧
      ∀ (h₁ : p.1.1 ∈ c.times) (h₂ : p.2.1 ∈ c₂.times),
        c.toSpaceTime (c'.symm p.1.2, ⟨p.1.1, h₁⟩) =
          c₂.toSpaceTime (c₂'.symm p.2.2, ⟨p.2.1, h₂⟩))
    (p₀ : (ℝ × EuclideanSpace ℝ (Fin c.dim)) × (ℝ × EuclideanSpace ℝ (Fin c₂.dim)))
    (hp₀ : p₀ ∈ Q) :
    ∃ N ∈ 𝓝 p₀, ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ k in atTop, ∀ p ∈ Q, p ∈ N → lrgccChgConcl A α c c' α₂ c₂ c₂' k p r ε δ := by
  have htime : ∀ p ∈ Q, p.2.1 = p.1.1 := fun p hp =>
    (congrArg (fun x : R.flow.SpaceTime => (x.time : ℝ)) ((hmatch p hp).2.2
      (interior_subset (hmatch p hp).1.1) (interior_subset (hmatch p hp).2.1.1))).symm
  obtain ⟨⟨σ₀, z₀⟩, ⟨σ₀', w₀⟩⟩ := p₀
  have hσσ : σ₀' = σ₀ := htime _ hp₀
  subst σ₀'
  have hr₁ : (σ₀, z₀) ∈ lrstChartRegion₀ c c' (A.dom α) := (hmatch _ hp₀).1
  have hr₂ : (σ₀, w₀) ∈ lrstChartRegion₀ c₂ c₂' (A.dom α₂) := (hmatch _ hp₀).2.1
  have hm : c.toSpaceTime (c'.symm z₀, ⟨σ₀, interior_subset hr₁.1⟩) =
      c₂.toSpaceTime (c₂'.symm w₀, ⟨σ₀, interior_subset hr₂.1⟩) :=
    (hmatch _ hp₀).2.2 _ _
  have hreg₁ : (σ₀, z₀) ∈ lrstChartRegion₀ c c' (A.dom α₂ ∩ A.dom α) := by
    refine ⟨hr₁.1, hr₁.2.1, fun h => ⟨?_, hr₁.2.2 h⟩⟩
    have e : c.toSpaceTime (c'.symm z₀, ⟨σ₀, h⟩) =
        c₂.toSpaceTime (c₂'.symm w₀, ⟨σ₀, interior_subset hr₂.1⟩) := hm
    rw [e]
    exact hr₂.2.2 _
  have hreg₂ : (σ₀, w₀) ∈ lrstChartRegion₀ c₂ c₂' (A.dom α ∩ A.dom α₂) := by
    refine ⟨hr₂.1, hr₂.2.1, fun h => ⟨?_, hr₂.2.2 h⟩⟩
    have e : c₂.toSpaceTime (c₂'.symm w₀, ⟨σ₀, h⟩) =
        c.toSpaceTime (c'.symm z₀, ⟨σ₀, interior_subset hr₁.1⟩) := hm.symm
    rw [e]
    exact hr₁.2.2 _
  obtain ⟨ρ₁, hρ₁, θ, hθ0, hθc, hθid, hθk⟩ :=
    lrgccChartChange_oneSide A T hTI α c hc' α₂ c₂ hc₂' hreg₁ hr₂.1 hr₂.2.1 hm
  obtain ⟨ρ₂, hρ₂, θ', hθ'0, hθ'c, hθ'id, hθ'k⟩ :=
    lrgccChartChange_oneSide A T hTI α₂ c₂ hc₂' α c hc' hreg₂ hr₁.1 hr₁.2.1 hm.symm
  set ρ := min ρ₁ ρ₂ with hρdef
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  have hρ₁' : ρ ≤ ρ₁ := min_le_left _ _
  have hρ₂' : ρ ≤ ρ₂ := min_le_right _ _
  have hθa := Metric.continuousAt_iff.1
    (hθc.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ₁)))
  have hθ'a := Metric.continuousAt_iff.1
    (hθ'c.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ₂)))
  rw [hθ0] at hθa
  rw [hθ'0] at hθ'a
  -- step A: `θ (B(z₀, a)) ⊆ B(w₀, ρ)` and `θ' (B(w₀, a)) ⊆ B(z₀, ρ)`
  obtain ⟨a₁, ha₁, hA₁⟩ := hθa ρ hρ
  obtain ⟨a₂, ha₂, hA₂⟩ := hθ'a ρ hρ
  set a := min (min a₁ a₂) (ρ / 2) with hadef
  have ha : 0 < a := lt_min (lt_min ha₁ ha₂) (half_pos hρ)
  have haρ : a ≤ ρ / 2 := min_le_right _ _
  have hA : ∀ z, dist z z₀ < a → dist (θ z) w₀ < ρ := fun z hz =>
    hA₁ (hz.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hA' : ∀ w, dist w w₀ < a → dist (θ' w) z₀ < ρ := fun w hw =>
    hA₂ (hw.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  -- step B: `θ (B(z₀, e)) ⊆ B(w₀, a / 2)` and `θ' (B(w₀, e)) ⊆ B(z₀, a / 2)`
  obtain ⟨e₁, he₁, hB₁⟩ := hθa (a / 2) (half_pos ha)
  obtain ⟨e₂, he₂, hB₂⟩ := hθ'a (a / 2) (half_pos ha)
  set e := min (min e₁ e₂) a with hedef
  have he : 0 < e := lt_min (lt_min he₁ he₂) ha
  have hea : e ≤ a := min_le_right _ _
  have hB : ∀ z, dist z z₀ < e → dist (θ z) w₀ < a / 2 := fun z hz =>
    hB₁ (hz.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hB' : ∀ w, dist w w₀ < e → dist (θ' w) z₀ < a / 2 := fun w hw =>
    hB₂ (hw.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  -- the neighbourhood of `p₀`
  set N : Set ((ℝ × EuclideanSpace ℝ (Fin c.dim)) × (ℝ × EuclideanSpace ℝ (Fin c₂.dim))) :=
    {p | p.1.2 ∈ Metric.ball z₀ (e / 4) ∧ p.2.2 ∈ Metric.ball w₀ (e / 4) ∧
      p.1.1 ∈ Metric.ball σ₀ ρ} with hNdef
  have hN : N ∈ 𝓝 ((σ₀, z₀), (σ₀, w₀)) := by
    have e1 := ((continuous_snd.comp continuous_fst).tendsto ((σ₀, z₀), (σ₀, w₀))).eventually
      (Metric.ball_mem_nhds z₀ (by positivity : (0 : ℝ) < e / 4))
    have e2 := ((continuous_snd.comp continuous_snd).tendsto ((σ₀, z₀), (σ₀, w₀))).eventually
      (Metric.ball_mem_nhds w₀ (by positivity : (0 : ℝ) < e / 4))
    have e3 := ((continuous_fst.comp continuous_fst).tendsto ((σ₀, z₀), (σ₀, w₀))).eventually
      (Metric.ball_mem_nhds σ₀ hρ)
    filter_upwards [e1, e2, e3] with p h1 h2 h3
    exact ⟨h1, h2, h3⟩
  refine ⟨N, hN, e / 4, by positivity, fun δ hδ => ?_⟩
  -- uniform continuity of `θ`, `θ'` near `z₀`, `w₀`
  have hcb : Metric.closedBall z₀ e ⊆ Metric.ball z₀ ρ₁ :=
    Metric.closedBall_subset_ball (by linarith)
  have hcb' : Metric.closedBall w₀ e ⊆ Metric.ball w₀ ρ₂ :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨d₁, hd₁, hU₁⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall z₀ e).uniformContinuousOn_of_continuous (hθc.mono hcb)) δ hδ
  obtain ⟨d₂, hd₂, hU₂⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall w₀ e).uniformContinuousOn_of_continuous (hθ'c.mono hcb')) δ hδ
  set ε := min (min d₁ d₂ / 2) (e / 4) with hεdef
  have hε : 0 < ε := lt_min (half_pos (lt_min hd₁ hd₂)) (by positivity)
  have hεe : ε ≤ e / 4 := min_le_right _ _
  have hεd₁ : ε + ε ≤ d₁ := by
    have := min_le_left (min d₁ d₂ / 2) (e / 4)
    have := min_le_left d₁ d₂
    linarith
  have hεd₂ : ε + ε ≤ d₂ := by
    have := min_le_left (min d₁ d₂ / 2) (e / 4)
    have := min_le_right d₁ d₂
    linarith
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hθk ε hε, hθ'k ε hε] with k hk₁ hk₂
  rintro ⟨⟨s, zp⟩, ⟨s', wp⟩⟩ hpQ ⟨hzp, hwp, hsp⟩
  have hss : s' = s := htime _ hpQ
  subst s'
  intro h₁ h₂
  obtain ⟨hp₁, hp₂, hpm⟩ := hmatch _ hpQ
  have hpm' : c.toSpaceTime (c'.symm zp, ⟨s, h₁⟩) = c₂.toSpaceTime (c₂'.symm wp, ⟨s, h₂⟩) :=
    hpm h₁ h₂
  have hzp' : dist zp z₀ < e / 4 := hzp
  have hwp' : dist wp w₀ < e / 4 := hwp
  have hs : |s - σ₀| < ρ := by
    have h := Metric.mem_ball.1 hsp
    rwa [Real.dist_eq] at h
  have hs₁ : |s - σ₀| < ρ₁ := hs.trans_le hρ₁'
  have hs₂ : |s - σ₀| < ρ₂ := hs.trans_le hρ₂'
  -- `θ zp = wp` and `θ' wp = zp`
  have hθp : θ zp = wp := by
    have hz : zp ∈ Metric.ball z₀ ρ₁ := Metric.mem_ball.2 (by linarith)
    obtain ⟨-, hθt, he⟩ := hθid zp hz s h₁ h₂ hs₁
    have hy := congrArg Prod.fst (c₂.injective_toSpaceTime (he.symm.trans hpm'))
    have hwpt : wp ∈ c₂'.target := hp₂.2.1
    rw [← c₂'.right_inv hθt, ← c₂'.right_inv hwpt]
    exact congrArg c₂' hy
  have hθ'p : θ' wp = zp := by
    have hw : wp ∈ Metric.ball w₀ ρ₂ := Metric.mem_ball.2 (by linarith)
    obtain ⟨-, hθt, he⟩ := hθ'id wp hw s h₂ h₁ hs₂
    have hy := congrArg Prod.fst (c.injective_toSpaceTime (he.symm.trans hpm'.symm))
    have hzpt : zp ∈ c'.target := hp₁.2.1
    rw [← c'.right_inv hθt, ← c'.right_inv hzpt]
    exact congrArg c' hy
  set χ : EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c₂.dim) :=
    fun y => θ (lrgcRead ((T.trans α₂ α).map k) c c' (s, y)) with hχdef
  set χ' : EuclideanSpace ℝ (Fin c₂.dim) → EuclideanSpace ℝ (Fin c.dim) :=
    fun y => θ' (lrgcRead ((T.trans α α₂).map k) c₂ c₂' (s, y)) with hχ'def
  have F₁ := hk₁ s h₁ h₂ hs₁
  have F₂ := hk₂ s h₂ h₁ hs₂
  have hU₀ : Metric.ball z₀ ρ ⊆ Metric.ball z₀ ρ₁ := Metric.ball_subset_ball hρ₁'
  have hV₀ : Metric.ball w₀ ρ ⊆ Metric.ball w₀ ρ₂ := Metric.ball_subset_ball hρ₂'
  obtain ⟨U', V', hU'o, hV'o, hU'sub, hV'sub, hmap, hmap', hinv, hinv', hmemU, hmemV⟩ :=
    lrgccChg_inverse (Ψ₁ := lrstSliceRead (A.map α k) c c' s h₁)
      (Ψ₂ := lrstSliceRead (A.map α₂ k) c₂ c₂' s h₂) (χ := χ) (χ' := χ')
      Metric.isOpen_ball Metric.isOpen_ball
      (fun z hz => (F₁ z (hU₀ hz)).2.1.continuousAt.continuousWithinAt)
      (fun w hw => (F₂ w (hV₀ hw)).2.1.continuousAt.continuousWithinAt)
      (fun z hz => (F₁ z (hU₀ hz)).2.2.1) (fun w hw => (F₂ w (hV₀ hw)).2.2.1)
      (fun z hz z' hz' h => (F₁ z (hU₀ hz)).2.2.2.2 z' (hU₀ hz') h)
      (fun w hw w' hw' h => (F₂ w (hV₀ hw)).2.2.2.2 w' (hV₀ hw') h)
  -- closeness of the reads, in a usable form
  have hT₁ : ∀ y ∈ Metric.ball z₀ ρ₁,
      dist (lrgcRead ((T.trans α₂ α).map k) c c' (s, y)) y < ε := fun y hy => (F₁ y hy).1
  have hT₂ : ∀ y ∈ Metric.ball w₀ ρ₂,
      dist (lrgcRead ((T.trans α α₂).map k) c₂ c₂' (s, y)) y < ε := fun y hy => (F₂ y hy).1
  refine ⟨U', V', χ, χ', hU'o, hV'o, ?_, ?_, fun z hz => ?_, fun w hw => ?_, hmap, hmap', hinv,
    hinv', ?_, ?_, fun z hz => (F₁ z (hU₀ (hU'sub hz))).2.2.2.1,
    fun w hw => (F₂ w (hV₀ (hV'sub hw))).2.2.2.1, fun z hz => (F₁ z (hU₀ (hU'sub hz))).2.2.1,
    fun w hw w' hw' h => (F₂ w (hV₀ (hV'sub hw))).2.2.2.2 w' (hV₀ (hV'sub hw')) h⟩
  · intro y hy
    have hy' : dist y zp < e / 4 := hy
    have hyz : dist y z₀ < e / 2 := by
      have := dist_triangle y zp z₀
      linarith
    have hyU : y ∈ Metric.ball z₀ ρ := Metric.mem_ball.2 (by linarith)
    have h1 := hT₁ y (hU₀ hyU)
    have hTz : dist (lrgcRead ((T.trans α₂ α).map k) c c' (s, y)) z₀ < e := by
      have := dist_triangle (lrgcRead ((T.trans α₂ α).map k) c c' (s, y)) y z₀
      linarith
    have hχy : dist (χ y) w₀ < a / 2 := hB _ hTz
    have hχyV : χ y ∈ Metric.ball w₀ ρ := Metric.mem_ball.2 (by linarith)
    have h2 := hT₂ (χ y) (hV₀ hχyV)
    have hT'z : dist (lrgcRead ((T.trans α α₂).map k) c₂ c₂' (s, χ y)) w₀ < a := by
      have := dist_triangle (lrgcRead ((T.trans α α₂).map k) c₂ c₂' (s, χ y)) (χ y) w₀
      linarith
    exact hmemU y hyU hχyV (Metric.mem_ball.2 (hA' _ hT'z))
  · intro y hy
    have hy' : dist y wp < e / 4 := hy
    have hyz : dist y w₀ < e / 2 := by
      have := dist_triangle y wp w₀
      linarith
    have hyV : y ∈ Metric.ball w₀ ρ := Metric.mem_ball.2 (by linarith)
    have h1 := hT₂ y (hV₀ hyV)
    have hTz : dist (lrgcRead ((T.trans α α₂).map k) c₂ c₂' (s, y)) w₀ < e := by
      have := dist_triangle (lrgcRead ((T.trans α α₂).map k) c₂ c₂' (s, y)) y w₀
      linarith
    have hχy : dist (χ' y) z₀ < a / 2 := hB' _ hTz
    have hχyU : χ' y ∈ Metric.ball z₀ ρ := Metric.mem_ball.2 (by linarith)
    have h2 := hT₁ (χ' y) (hU₀ hχyU)
    have hT'z : dist (lrgcRead ((T.trans α₂ α).map k) c c' (s, χ' y)) z₀ < a := by
      have := dist_triangle (lrgcRead ((T.trans α₂ α).map k) c c' (s, χ' y)) (χ' y) z₀
      linarith
    exact hmemV y hyV hχyU (Metric.mem_ball.2 (hA _ hT'z))
  · exact (F₁ z (hU₀ (hU'sub hz))).2.1.contDiffWithinAt
  · exact (F₂ w (hV₀ (hV'sub hw))).2.1.contDiffWithinAt
  · intro y hy
    have hy' : dist y zp < ε := hy
    have hyz : dist y z₀ < e / 2 := by
      have := dist_triangle y zp z₀
      linarith
    have h1 := hT₁ y (Metric.mem_ball.2 (by linarith))
    have hTm : lrgcRead ((T.trans α₂ α).map k) c c' (s, y) ∈ Metric.closedBall z₀ e := by
      have := dist_triangle (lrgcRead ((T.trans α₂ α).map k) c c' (s, y)) y z₀
      exact Metric.mem_closedBall.2 (by linarith)
    have hd : dist (lrgcRead ((T.trans α₂ α).map k) c c' (s, y)) zp < d₁ := by
      have := dist_triangle (lrgcRead ((T.trans α₂ α).map k) c c' (s, y)) y zp
      linarith
    have := hU₁ _ hTm zp (Metric.mem_closedBall.2 (by linarith)) hd
    rw [hθp] at this
    exact Metric.mem_ball.2 this
  · intro y hy
    have hy' : dist y wp < ε := hy
    have hyz : dist y w₀ < e / 2 := by
      have := dist_triangle y wp w₀
      linarith
    have h1 := hT₂ y (Metric.mem_ball.2 (by linarith))
    have hTm : lrgcRead ((T.trans α α₂).map k) c₂ c₂' (s, y) ∈ Metric.closedBall w₀ e := by
      have := dist_triangle (lrgcRead ((T.trans α α₂).map k) c₂ c₂' (s, y)) y w₀
      exact Metric.mem_closedBall.2 (by linarith)
    have hd : dist (lrgcRead ((T.trans α α₂).map k) c₂ c₂' (s, y)) wp < d₂ := by
      have := dist_triangle (lrgcRead ((T.trans α α₂).map k) c₂ c₂' (s, y)) y wp
      linarith
    have := hU₂ _ hTm wp (Metric.mem_closedBall.2 (by linarith)) hd
    rw [hθ'p] at this
    exact Metric.mem_ball.2 this

end Main

/-- **Child 3 of the chart consistency (the chart change at a uniform scale).** For two charts
and a compact set of matched coordinate pairs there is a scale `r > 0` such that for every `δ > 0`
there is `ε > 0` with, for large `k` and every pair, a `C¹` chart change `χ` with inverse `χ'`
between neighbourhoods of the `r`-balls, `ε`-to-`δ` continuous at the pair, with
`ψ^α_k ∘ c ∘ c'⁻¹ = ψ^{α₂}_k ∘ c₂ ∘ c₂'⁻¹ ∘ χ`, differentiable slice reads, and
`ψ^{α₂}_k ∘ c₂ ∘ c₂'⁻¹` injective. -/
theorem lrgccChartChange : LrgccChartChangeStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A T α c c' hc' α₂ c₂ c₂' hc₂' Q hQ
    hmatch
  have hTI : R.flow.TransitionsTimeIndependent :=
    (hZ.2.2.2.1 (Iic 0) Subset.rfl).concentrated.transitionsTimeIndependent
  exact lrgccChg_localize hQ (lrgccChgConcl A α c c' α₂ c₂ c₂')
    (fun k p r ε δ r' ε' hr hε h => lrgccChgConcl_mono A α c c' α₂ c₂ c₂' k p hr hε h)
    (lrgccChg_local A T hTI α c hc' α₂ c₂ hc₂' hmatch)

end RicciFlow.Bamler.Structure
