/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowTransplantDisplacementPrimeSplit
import RicciFlow.Bamler.Structure.Thm1560RowTransplantDisplacementPrimeField

/-! # Theorem 15.60, (F3′): the uniform displacement of the slices of one local chart

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`),
TeX lines 5470–5479 (`Ψ_{k,s₀}⁻¹ ∘ Ψ_{k,h} → id`).

The child (D) `Thm1560LocalChartsDisplacementStatement` of
`Thm1560RowTransplantDisplacementPrimeSplit`, from the worldline steps
`LimitRowLocalChartsAlong.worldlineStep`:

* `thm1560_worldline_chain`: a chain of worldline steps, at the finitely many centres
  `(t₀ + i ε/8, z₀)` of a coordinate segment, moves a point from time `s` to any time `s'` of the
  window with spatial displacement at most `j d`, `j` the number of steps;
* `thm1560LocalChartsDisplacement_local`: about one point `q₀` of `K`, in the chart at `q₀`;
* `thm1560LocalChartsDisplacement`: (D), by a finite subcover of `K`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A chain of worldline steps.** If at each centre `(t₀ + i ε/8, z₀)` of the window `[t₀, t₁]`
every point of the closed `ε/4`-ball moves by any time `|σ| ≤ ε/4` to a point of the same
`Ψ`-value with spatial displacement `≤ d`, then `j` steps move `(s, z)`, `dist z z₀ + j d ≤ ε/8`,
to any window time `s'` with `|s' - s| ≤ j ε/8`, with spatial displacement `≤ j d`. -/
theorem thm1560_worldline_chain {X N : Type*} [PseudoMetricSpace X] (Ψ : ℝ × X → N)
    {t₀ t₁ ε d : ℝ} (hε : 0 < ε) (hd : 0 ≤ d) (z₀ : X)
    (hstep : ∀ i : ℕ, (i : ℝ) * (ε / 8) ≤ t₁ - t₀ →
      ∀ q ∈ Metric.closedBall ((t₀ + i * (ε / 8), z₀) : ℝ × X) (ε / 4), ∀ σ : ℝ, |σ| ≤ ε / 4 →
        ∃ z' : X, dist z' q.2 ≤ d ∧ Ψ (q.1 + σ, z') = Ψ q) :
    ∀ j : ℕ, ∀ s ∈ Icc t₀ t₁, ∀ s' ∈ Icc t₀ t₁, |s' - s| ≤ j * (ε / 8) →
      ∀ z : X, dist z z₀ + j * d ≤ ε / 8 → ∃ z' : X, dist z' z ≤ j * d ∧ Ψ (s', z') = Ψ (s, z) := by
  have hε8 : 0 < ε / 8 := by positivity
  -- one step
  have step : ∀ s ∈ Icc t₀ t₁, ∀ z : X, dist z z₀ ≤ ε / 8 → ∀ s'' : ℝ, |s'' - s| ≤ ε / 8 →
      ∃ z₁ : X, dist z₁ z ≤ d ∧ Ψ (s'', z₁) = Ψ (s, z) := by
    intro s hs z hz s'' hs''
    set i := ⌊(s - t₀) / (ε / 8)⌋₊ with hi
    have h0 : 0 ≤ (s - t₀) / (ε / 8) := div_nonneg (by linarith [hs.1]) hε8.le
    have hfl : (i : ℝ) * (ε / 8) ≤ s - t₀ := (le_div_iff₀ hε8).1 (Nat.floor_le h0)
    have hlt : s - t₀ < ((i : ℝ) + 1) * (ε / 8) := (div_lt_iff₀ hε8).1 (Nat.lt_floor_add_one _)
    have hq : ((s, z) : ℝ × X) ∈ Metric.closedBall ((t₀ + i * (ε / 8), z₀) : ℝ × X) (ε / 4) := by
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq]
      refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
    obtain ⟨z₁, hz₁, hΨ⟩ := hstep i (by linarith [hs.2]) (s, z) hq (s'' - s) (by linarith)
    refine ⟨z₁, hz₁, ?_⟩
    rw [← hΨ, add_sub_cancel]
  intro j
  induction j with
  | zero =>
    intro s _ s' _ hss' z _
    have : s' = s := by
      have h0 : s' - s = 0 := by simpa using hss'
      linarith
    exact ⟨z, by simp, by rw [this]⟩
  | succ j ih =>
    intro s hs s' hs' hss' z hz
    push_cast at hss' hz
    have hjd : 0 ≤ (j : ℝ) * d := by positivity
    have hz8 : dist z z₀ ≤ ε / 8 := by linarith
    obtain ⟨h1, h2⟩ := abs_le.1 hss'
    by_cases hc : |s' - s| ≤ ε / 8
    · obtain ⟨z', hz', hΨ⟩ := step s hs z hz8 s' hc
      refine ⟨z', ?_, hΨ⟩
      push_cast
      linarith
    · have hc' : ε / 8 < |s' - s| := not_le.1 hc
      have key : ∀ s'' ∈ Icc t₀ t₁, |s'' - s| ≤ ε / 8 → |s' - s''| ≤ j * (ε / 8) →
          ∃ z' : X, dist z' z ≤ ((j + 1 : ℕ) : ℝ) * d ∧ Ψ (s', z') = Ψ (s, z) := by
        intro s'' hs''w hs'' hs's''
        obtain ⟨z₁, hz₁, hΨ₁⟩ := step s hs z hz8 s'' hs''
        have hz₁' : dist z₁ z₀ + j * d ≤ ε / 8 := by
          linarith [dist_triangle z₁ z z₀]
        obtain ⟨z', hz', hΨ'⟩ := ih s'' hs''w s' hs' hs's'' z₁ hz₁'
        refine ⟨z', ?_, hΨ'.trans hΨ₁⟩
        push_cast
        linarith [dist_triangle z' z₁ z]
      rcases lt_or_ge s s' with hlt | hge
      · rw [abs_of_pos (sub_pos.2 hlt)] at hc'
        refine key (s + ε / 8) ⟨by linarith [hs.1], by linarith [hs'.2]⟩ ?_ ?_
        · rw [add_sub_cancel_left, abs_of_pos hε8]
        · exact abs_le.2 ⟨by linarith, by linarith⟩
      · rw [abs_of_nonpos (by linarith)] at hc'
        refine key (s - ε / 8) ⟨by linarith [hs'.1], by linarith [hs.2]⟩ ?_ ?_
        · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε8]
        · exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The displacement about one point, in its chart.** In the situation of (D) with
`c.dim = dim E`: for `q₀ ∈ K` and an open `N ∋ q₀` there is an open `N' ∋ q₀`,
`N' ⊆ N`, such that for large `k`, every `q ∈ N'` and window times `t, t'` have some `q' ∈ N`
with `Ψ_{k,t'}(q') = Ψ_{k,t}(q)`. -/
theorem thm1560LocalChartsDisplacement_local [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
    {κ : ℕ → ℕ} (A : LimitRowLocalChartsAlong Z φ R C M a hI hIn hcompat hR κ) (α : A.ι)
    (c : R.flow.RegularChart) {K : Set c.Carrier} {t₀ t₁ : ℝ}
    (hd : c.dim = Module.finrank ℝ E) (hint : ∀ t ∈ Icc t₀ t₁, t ∈ interior c.times)
    (hdom : ∀ t ∈ Icc t₀ t₁, ∀ ht : t ∈ c.times, ∀ q ∈ K, c.toSpaceTime (q, ⟨t, ht⟩) ∈ A.dom α)
    {q₀ : c.Carrier} (hq₀ : q₀ ∈ K) {N : Set c.Carrier} (hN : IsOpen N) (hq₀N : q₀ ∈ N) :
    ∃ N' : Set c.Carrier, IsOpen N' ∧ q₀ ∈ N' ∧ N' ⊆ N ∧ ∀ᶠ k in atTop,
      ∀ t ∈ Icc t₀ t₁, ∀ t' ∈ Icc t₀ t₁, ∀ q ∈ N', ∃ q' ∈ N,
        thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c t' q' =
          thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c t q := by
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) q₀ with hc'def
  have hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ q₀
  have hq₀s : q₀ ∈ c'.source := mem_chart_source _ q₀
  set z₀ := c' q₀ with hz₀def
  have hz₀t : z₀ ∈ c'.target := c'.map_source hq₀s
  have hz₀q : c'.symm z₀ = q₀ := c'.left_inv hq₀s
  set seg : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) := (fun s => (s, z₀)) '' Icc t₀ t₁ with hseg
  have hsegc : IsCompact seg := isCompact_Icc.image (by fun_prop)
  have hO : IsOpen (lrstChartRegion₀ c c' (A.dom α)) :=
    isOpen_lrstChartRegion₀ c c' (A.dom_open α)
  have hsegs : seg ⊆ lrstChartRegion₀ c c' (A.dom α) := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨hint s hs, hz₀t, fun h => ?_⟩
    dsimp only
    rw [hz₀q]
    exact hdom s hs h q₀ hq₀
  obtain ⟨r₁, hr₁, hthick⟩ := hsegc.exists_thickening_subset_open hO hsegs
  have hN' : IsOpen (c'.target ∩ c'.symm ⁻¹' N) := c'.isOpen_inter_preimage_symm hN
  obtain ⟨r₂, hr₂, hball₂⟩ :=
    Metric.isOpen_iff.1 hN' z₀ ⟨hz₀t, by rw [mem_preimage, hz₀q]; exact hq₀N⟩
  set ε := min (r₁ / 2) r₂ with hεdef
  have hε : 0 < ε := lt_min (by positivity) hr₂
  have hε1 : ε ≤ r₁ / 2 := min_le_left _ _
  have hε2 : ε ≤ r₂ := min_le_right _ _
  have hε8 : 0 < ε / 8 := by positivity
  set n := ⌊(t₁ - t₀) / (ε / 8)⌋₊ with hn
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  set δ : ℝ := 3 / (16 * ((n : ℝ) + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  have hδ2 : δ ≤ 1 / 2 := by
    rw [hδdef, div_le_iff₀ (by positivity)]
    linarith
  have hnδ : ((n : ℝ) + 1) * (δ * (ε / 3)) = ε / 16 := by
    rw [hδdef]
    field_simp
  have hball : ∀ i : ℕ, (i : ℝ) * (ε / 8) ≤ t₁ - t₀ →
      Metric.ball ((t₀ + i * (ε / 8), z₀) : ℝ × EuclideanSpace ℝ (Fin c.dim)) (2 * ε) ⊆
        lrstChartRegion₀ c c' (A.dom α) := by
    intro i hi
    have hi0 : (0 : ℝ) ≤ i * (ε / 8) := by positivity
    have hmem : ((t₀ + i * (ε / 8), z₀) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈ seg :=
      ⟨t₀ + i * (ε / 8), ⟨by linarith, by linarith⟩, rfl⟩
    exact (Metric.ball_subset_ball (by linarith)).trans
      ((Metric.ball_subset_thickening hmem r₁).trans hthick)
  have hev : ∀ᶠ k in atTop, ∀ i ∈ Finset.range (n + 1), (i : ℝ) * (ε / 8) ≤ t₁ - t₀ →
      ∀ q ∈ Metric.closedBall ((t₀ + i * (ε / 8), z₀) : ℝ × EuclideanSpace ℝ (Fin c.dim))
        (ε / 4), ∀ σ : ℝ, |σ| ≤ ε / 4 →
        ∃ z' : EuclideanSpace ℝ (Fin c.dim), dist z' q.2 ≤ δ * (ε / 3) ∧
          lrstRead (A.map α k) (Z (φ (κ k))).p c c' (q.1 + σ, z') =
            lrstRead (A.map α k) (Z (φ (κ k))).p c c' q := by
    rw [Filter.eventually_all_finset]
    intro i _
    by_cases hi : (i : ℝ) * (ε / 8) ≤ t₁ - t₀
    · filter_upwards [A.worldlineStep α c hc' _ hε (hball i hi) hd hδ hδ2] with k hk _ q hq σ hσ
      obtain ⟨z', -, -, h3, h4⟩ := hk q hq σ hσ
      exact ⟨z', h3, h4⟩
    · exact Eventually.of_forall fun _ h => absurd h hi
  refine ⟨c'.source ∩ c' ⁻¹' Metric.ball z₀ (ε / 16),
    c'.isOpen_inter_preimage Metric.isOpen_ball,
    ⟨hq₀s, Metric.mem_ball_self (by positivity)⟩, ?_, ?_⟩
  · intro q hq
    have h := (hball₂ (Metric.ball_subset_ball (by linarith) hq.2)).2
    rw [mem_preimage, c'.left_inv hq.1] at h
    exact h
  · filter_upwards [hev] with k hk t ht t' ht' q hq
    have hchain := thm1560_worldline_chain (lrstRead (A.map α k) (Z (φ (κ k))).p c c')
      (t₀ := t₀) (t₁ := t₁) hε (d := δ * (ε / 3)) (by positivity) z₀ fun i hi =>
        hk i (Finset.mem_range.2 (Nat.lt_succ_of_le
          (Nat.le_floor ((le_div_iff₀ hε8).2 hi)))) hi
    have hlt : t₁ - t₀ < ((n : ℝ) + 1) * (ε / 8) :=
      (div_lt_iff₀ hε8).1 (Nat.lt_floor_add_one _)
    have hq2 : dist (c' q) z₀ < ε / 16 := hq.2
    obtain ⟨z', hz', hΨ⟩ := hchain (n + 1) t ht t' ht'
      (by push_cast; exact abs_le.2 ⟨by linarith [ht.2, ht'.1], by linarith [ht.1, ht'.2]⟩)
      (c' q) (by push_cast; linarith)
    push_cast at hz'
    have hz'0 : dist z' z₀ < r₂ := by linarith [dist_triangle z' (c' q) z₀]
    refine ⟨c'.symm z', (hball₂ hz'0).2, ?_⟩
    rw [lrstRead_eq_thm1560RowSliceMap, lrstRead_eq_thm1560RowSliceMap] at hΨ
    dsimp only at hΨ
    rw [c'.left_inv hq.1] at hΨ
    exact hΨ

/-- **(D): the uniform displacement of the slices of one local chart**, by a finite subcover of
`K` by the neighbourhoods of `thm1560LocalChartsDisplacement_local`. -/
theorem thm1560LocalChartsDisplacement : Thm1560LocalChartsDisplacementStatement.{u} E := by
  intro _ Y Z φ R C M a hI hIn hcompat hR κ A α c K t₀ t₁ hK hd hint hdom O hO hdiag
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact Eventually.of_forall fun _ _ _ _ _ q hq => absurd hq (notMem_empty q)
  have hloc : ∀ q ∈ K, ∃ N' : Set c.Carrier, IsOpen N' ∧ q ∈ N' ∧ ∀ᶠ k in atTop,
      ∀ t ∈ Icc t₀ t₁, ∀ t' ∈ Icc t₀ t₁, ∀ q₁ ∈ N', ∃ q' : c.Carrier, (q₁, q') ∈ O ∧
        thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c t' q' =
          thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c t q₁ := by
    intro q hq
    obtain ⟨u, v, hu, hv, hqu, hqv, huv⟩ := isOpen_prod_iff.1 hO q q (hdiag q hq)
    obtain ⟨N', hN'o, hqN', hN'N, hev⟩ := thm1560LocalChartsDisplacement_local A α c
      (hd hKne) hint hdom hq (hu.inter hv) ⟨hqu, hqv⟩
    refine ⟨N', hN'o, hqN', ?_⟩
    filter_upwards [hev] with k hk t ht t' ht' q₁ hq₁
    obtain ⟨q', hq'N, hm⟩ := hk t ht t' ht' q₁ hq₁
    exact ⟨q', huv ⟨(hN'N hq₁).1, hq'N.2⟩, hm⟩
  choose N' hN'o hqN' hev using hloc
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover' N' fun q hq => (hN'o q hq).mem_nhds (hqN' q hq)
  have hall := (Filter.eventually_all_finset s).2 fun i _ => hev i.1 i.2
  filter_upwards [hall] with k hk t ht t' ht' q hq
  obtain ⟨i, hi, hqi⟩ := mem_iUnion₂.1 (hs hq)
  exact hk i hi t ht t' ht' q hqi

end RicciFlow.Bamler.Structure
