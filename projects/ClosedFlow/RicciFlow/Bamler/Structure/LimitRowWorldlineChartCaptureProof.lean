/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowCylinderImageCaptureChildren
import RicciFlow.Bamler.Structure.LimitRowImageWorldlineStaticProof

/-! # Child 9a-1b: the static images of a compact chart set are images at every nearby time

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31(a),(b),
journal 9.21: `ψ_k^* ∂_t → ∂_t`).

`limitRowWorldlineChartCapture` proves the frozen `LimitRowWorldlineChartCaptureStatement`
(`LimitRowCylinderImageCaptureChildren.lean`).

*Proof.* No Grönwall step and no ball capture are needed: as in Lane A's
`limitRowImageWorldlineStatic`, the image of a chart point is exactly a chart point at every
nearby time. Read `ψ_k` through `c` and a chart `c'` of its carrier at `q`, `z₀ = c' q`:
`Ψ_k(σ, z) = ψ_k c(c'⁻¹ z, σ)`. The segment `[t₁, t₂] × {z₀}` lies in the open chart region of
`ℛ*`, hence so does its `4ε`-thickening; finitely many balls `B(w, ε / 4)` cover the segment. For
large `k` the proved chart field (`limitRowGlueWorldlineChartField`) gives on each `B̄(w, ε)` a
Lipschitz field `X_k` with `|X_k| ≤ δ` and `dΨ_k(1, X_k) = 0`; its integral curves
(`iws_worldline_of_small_field`) move `z` by at most `δ ε / 3` in time `|σ| ≤ ε / 4`, in either
time direction, and keep `Ψ_k` constant. Iterating `N ≈ 4 (t₂ - t₁) / ε` steps from `(t₀, c' q')`
towards any `s ∈ [t₁, t₂]` (`wcc_iterate`), for `q'` in the neighbourhood
`c'⁻¹ B(z₀, ε / 8)` of `q`, gives `z_s ∈ B̄(z₀, ε / 2)` with `Ψ_k(s, z_s) = ψ_k c(q', t₀)`. So
`L_q = c(c'⁻¹ B̄(z₀, ε / 2) × [t₁, t₂])` works near `q`; finitely many cover `K₀`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **Iterating bounded worldline steps in both time directions.** If from every point
`(s₁, z₁)` with `s₁ ∈ [t₁, t₂]` and `z₁` within `B` of `z₀` a step of time `|σ| ≤ ρ` reaches a
point at most `D'` away with the same value of `Ψ`, then from `(t₀, z)` with
`d(z, z₀) + N D' < B` every `s ∈ [t₁, t₂]` with `|s - t₀| ≤ n ρ`, `n ≤ N`, is reached within
`n D'` of `z`. -/
theorem wcc_iterate {F X : Type*} [PseudoMetricSpace F] {Ψ : ℝ × F → X}
    {t₀ t₁ t₂ ρ D' B : ℝ} {z₀ z : F} {N : ℕ} (hD' : 0 ≤ D')
    (hstep : ∀ s₁ ∈ Icc t₁ t₂, ∀ z₁ : F, dist z₁ z₀ < B → ∀ σ : ℝ, |σ| ≤ ρ →
      ∃ z' : F, dist z' z₁ ≤ D' ∧ Ψ (s₁ + σ, z') = Ψ (s₁, z₁))
    (ht₀ : t₀ ∈ Icc t₁ t₂) (hz : dist z z₀ + N * D' < B) :
    ∀ n : ℕ, n ≤ N → ∀ s ∈ Icc t₁ t₂, |s - t₀| ≤ n * ρ →
      ∃ z' : F, dist z' z ≤ n * D' ∧ Ψ (s, z') = Ψ (t₀, z) := by
  intro n
  induction n with
  | zero =>
    intro _ s _ hst
    have h0 : |s - t₀| ≤ 0 := by simpa using hst
    have hst' : s = t₀ := by
      have := abs_nonpos_iff.1 h0
      linarith
    exact ⟨z, by simp, by rw [hst']⟩
  | succ n ih =>
    intro hn s hs hst
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast at hst
    have hρ : 0 ≤ ρ := by
      by_contra h
      rw [not_le] at h
      have h1 : ((n : ℝ) + 1) * ρ < 0 := mul_neg_of_pos_of_neg (by linarith) h
      linarith [abs_nonneg (s - t₀)]
    have hnρ : 0 ≤ (n : ℝ) * ρ := mul_nonneg hn0 hρ
    have hst2 := abs_le.1 hst
    set s₁ := max (min (s + ρ) t₀) (s - ρ) with hs₁
    have key : s₁ ∈ Icc t₁ t₂ ∧ |s - s₁| ≤ ρ ∧ |s₁ - t₀| ≤ n * ρ := by
      rw [abs_le, abs_le]
      rcases min_cases (s + ρ) t₀ with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
        rcases max_cases (min (s + ρ) t₀) (s - ρ) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        linarith [hs.1, hs.2, ht₀.1, ht₀.2, hst2.1, hst2.2]
    obtain ⟨hs₁m, hσ, hs₁t⟩ := key
    obtain ⟨z₁, hz₁, hΨ₁⟩ := ih (by omega) s₁ hs₁m hs₁t
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
    have hnD : (n : ℝ) * D' ≤ N * D' := mul_le_mul_of_nonneg_right hnN hD'
    have hz₁B : dist z₁ z₀ < B := by linarith [dist_triangle z₁ z z₀]
    obtain ⟨z', hz', hΨ'⟩ := hstep s₁ hs₁m z₁ hz₁B (s - s₁) hσ
    refine ⟨z', ?_, ?_⟩
    · calc dist z' z ≤ dist z' z₁ + dist z₁ z := dist_triangle _ _ _
        _ ≤ D' + n * D' := add_le_add hz' hz₁
        _ = ((n + 1 : ℕ) : ℝ) * D' := by push_cast; ring
    · rw [show s₁ + (s - s₁) = s by ring] at hΨ'
      rw [hΨ', hΨ₁]

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))}
  {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}

/-- The glued maps `D` along the whole sequence are the maps of a gluing core along `id` (a copy
of the private `iws_exists_core` of `LimitRowImageWorldlineStaticProof.lean`). -/
private theorem wcc_exists_core (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hZ : IsLimitRowSlabLimit Z φ R C) (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id) :
    ∃ G : LimitRowGlueMapsCore Z φ R C M a hI hIn hcompat hZ.2.1 id, G.map = D.map := by
  have hSo : IsOpen (limitRowStar Z φ R C M a hI hIn hcompat) :=
    isOpen_limitRowStar hZ.2.1 hS hI hIn hcompat
  exact ⟨{ domain := D.domain
           map := D.map
           domain_open := D.domain_open
           domain_mono := D.domain_mono
           domain_subset := D.domain_subset
           exhausts := D.exhausts
           injOn := D.injOn
           slice_smooth := D.slice_smooth
           slice_metric := D.slice_metric
           joint_smooth := D.joint_smooth
           joint_metric := D.joint_metric
           time_vector := D.time_vector
           density_joint := fun c c' hc' =>
            (D.density_joint c c' hc').congr (isOpen_lrstChartRegion₀ c c' hSo)
              (fun _ _ _ => rfl) fun q hq => by
                have hq1 : q.1 ∈ c.times := interior_subset hq.1
                simp only [lrstChartFun, hq1, ↓reduceDIte]
                exact (limitRowAlongWholeTestsDensityEq (E := E) _ Z hlim φ R C hZ a M hlt hS
                  hI hIn hcompat id strictMono_id D _ (hq.2.2 hq1)).symm
           kernel_pairs := D.kernel_pairs }, rfl⟩

/-- **Capture near one chart point.** Every point `q` of the chart carrier has an open
neighbourhood `O` and a compact set `L` of chart points at times in `[t₁, t₂]` such that
eventually, for `q' ∈ O` and `s ∈ [t₁, t₂]`, `ψ_k c(q', t₀)` is `ψ_k` of a point of `L` at time
`s` (see the module docstring). -/
theorem wcc_local (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    (hZ : IsLimitRowSlabLimit Z φ R C) (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    (G : LimitRowGlueMapsCore Z φ R C M a hI hIn hcompat hZ.2.1 id) (c : R.flow.RegularChart)
    {t₀ t₁ t₂ : ℝ} (ht₀ : t₀ ∈ c.times) (ht₀I : t₀ ∈ Icc t₁ t₂)
    (hint : Icc t₁ t₂ ⊆ interior c.times)
    (hstar : ∀ (q' : c.Carrier) (s : ℝ) (hs : s ∈ c.times), s ∈ Icc t₁ t₂ →
      c.toSpaceTime (q', ⟨s, hs⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat)
    (q : c.Carrier) :
    ∃ O : Set c.Carrier, IsOpen O ∧ q ∈ O ∧ ∃ L : Set R.flow.SpaceTime, IsCompact L ∧
      (∀ y ∈ L, ∃ (q' : c.Carrier) (s : ℝ) (hs : s ∈ c.times), s ∈ Icc t₁ t₂ ∧
        y = c.toSpaceTime (q', ⟨s, hs⟩)) ∧
      ∀ᶠ k in atTop, ∀ q' ∈ O, ∀ s ∈ Icc t₁ t₂, ∃ y' ∈ L, (y'.time : ℝ) = s ∧
        G.map k y' = G.map k (c.toSpaceTime (q', ⟨t₀, ht₀⟩)) := by
  classical
  set Star := limitRowStar Z φ R C M a hI hIn hcompat with hStar
  have hSo : IsOpen Star := isOpen_limitRowStar hZ.2.1 hS hI hIn hcompat
  -- the chart of the carrier at `q`
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) q with hc'def
  have hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ q
  set z₀ : EuclideanSpace ℝ (Fin c.dim) := c' q with hz₀def
  have hz₀ : c'.symm z₀ = q := c'.left_inv (mem_chart_source _ q)
  have hz₀t : z₀ ∈ c'.target := c'.map_source (mem_chart_source _ q)
  -- the coordinate segment and a thickening inside the chart region of `ℛ*`
  set Kseg : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) := Icc t₁ t₂ ×ˢ {z₀} with hKseg
  have hKsegc : IsCompact Kseg := isCompact_Icc.prod isCompact_singleton
  have hKsegW : Kseg ⊆ lrstChartRegion₀ c c' Star := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    have hz' : z = z₀ := hz
    rw [hz']
    refine ⟨hint hs, hz₀t, fun h => ?_⟩
    rw [hz₀]
    exact hstar q s h hs
  obtain ⟨δ₀, hδ₀, hthick⟩ :=
    hKsegc.exists_thickening_subset_open (isOpen_lrstChartRegion₀ c c' hSo) hKsegW
  set ε : ℝ := δ₀ / 4 with hεdef
  have hε : 0 < ε := by positivity
  have hballK : ∀ w ∈ Kseg, Metric.ball w (2 * ε) ⊆ lrstChartRegion₀ c c' Star :=
    fun w hw => (Metric.ball_subset_thickening hw _).trans
      ((Metric.thickening_mono (by linarith) _).trans hthick)
  have hsegK : ∀ s ∈ Icc t₁ t₂, ((s, z₀) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈ Kseg :=
    fun s hs => ⟨hs, mem_singleton _⟩
  -- the compact set `L`
  set Kb : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) :=
    Icc t₁ t₂ ×ˢ Metric.closedBall z₀ (ε / 2) with hKb
  have hKbc : IsCompact Kb := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKbs : Kb ⊆ lrstChartRegion₀ c c' Star := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    refine hballK _ (hsegK s hs) ?_
    rw [Metric.mem_ball, Prod.dist_eq, dist_self]
    exact max_lt (by linarith) (lt_of_le_of_lt (Metric.mem_closedBall.1 hy) (by linarith))
  set d₀ : R.flow.SpaceTime := c.toSpaceTime (q, ⟨t₀, ht₀⟩) with hd₀
  set L := lrstRead (fun y : R.flow.SpaceTime => y) d₀ c c' '' Kb with hLdef
  have hrc : ContinuousOn (lrstRead (fun y : R.flow.SpaceTime => y) d₀ c c') Kb :=
    (continuousOn_lrstRead_id c c' d₀).mono fun p hp =>
      ⟨interior_subset (hKbs hp).1, (hKbs hp).2.1⟩
  have hLc : IsCompact L := hKbc.image_of_continuousOn hrc
  have hLchart : ∀ y ∈ L, ∃ (q' : c.Carrier) (s : ℝ) (hs : s ∈ c.times), s ∈ Icc t₁ t₂ ∧
      y = c.toSpaceTime (q', ⟨s, hs⟩) := by
    rintro _ ⟨p, hp, rfl⟩
    have h := interior_subset (hint hp.1)
    exact ⟨c'.symm p.2, p.1, h, hp.1, iws_read _ _ c c' h p.2⟩
  -- finitely many centres, the number of steps and the field size
  obtain ⟨T, hTK, hcover⟩ := hKsegc.elim_nhds_subcover (fun w => Metric.ball w (ε / 4))
    (fun w _ => Metric.ball_mem_nhds w (by positivity))
  obtain ⟨N, hN⟩ := exists_nat_ge ((t₂ - t₁) / (ε / 4))
  have hN' : t₂ - t₁ ≤ N * (ε / 4) := (div_le_iff₀ (by positivity)).1 hN
  have hN0 : (0 : ℝ) < N + 1 := by positivity
  set δ' : ℝ := 1 / (4 * ((N : ℝ) + 1)) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  have hδ'1 : δ' ≤ 1 / 2 := by
    rw [hδ', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hNδ : (N : ℝ) * δ' ≤ 1 / 4 := by
    rw [hδ', mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  set D' : ℝ := δ' * (ε / 3) with hD'
  have hD'0 : 0 ≤ D' := by positivity
  have hND' : (N : ℝ) * D' ≤ ε / 12 := by
    calc (N : ℝ) * D' = (N * δ') * (ε / 3) := by rw [hD']; ring
      _ ≤ 1 / 4 * (ε / 3) := by gcongr
      _ = ε / 12 := by ring
  -- the eventual fields on the finitely many balls
  have hballT : ∀ w ∈ T, Metric.ball w (2 * ε) ⊆ lrstChartRegion₀ c c' Star :=
    fun w hw => hballK w (hTK w hw)
  have hFev := (Filter.eventually_all_finset T).2 fun w hw =>
    limitRowGlueWorldlineChartField (E := E) Y Z htol φ R C hZ a M hlt hS hI hIn hcompat id
      strictMono_id G c c' hc' w ε hε (hballT w hw) δ' hδ'0
  refine ⟨c'.source ∩ c' ⁻¹' Metric.ball z₀ (ε / 8),
    c'.continuousOn.isOpen_inter_preimage c'.open_source Metric.isOpen_ball,
    ⟨mem_chart_source _ q, Metric.mem_ball_self (by positivity)⟩, L, hLc, hLchart, ?_⟩
  filter_upwards [hFev] with k hkF
  set Ψ := lrstRead (G.map k) (Z (φ (id k))).p c c' with hΨ
  have hstep : ∀ s₁ ∈ Icc t₁ t₂, ∀ z₁ : EuclideanSpace ℝ (Fin c.dim), dist z₁ z₀ < ε / 4 →
      ∀ σ : ℝ, |σ| ≤ ε / 4 → ∃ z', dist z' z₁ ≤ D' ∧ Ψ (s₁ + σ, z') = Ψ (s₁, z₁) := by
    intro s₁ hs₁ z₁ hz₁ σ hσ
    obtain ⟨w, hwT, hw⟩ := mem_iUnion₂.1 (hcover (hsegK s₁ hs₁))
    have hq' : ((s₁, z₁) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈ Metric.ball w (ε / 2) := by
      rw [Metric.mem_ball]
      have h1 : dist ((s₁, z₁) : ℝ × EuclideanSpace ℝ (Fin c.dim)) (s₁, z₀) = dist z₁ z₀ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      have h2 : dist ((s₁, z₀) : ℝ × EuclideanSpace ℝ (Fin c.dim)) w < ε / 4 := hw
      linarith [dist_triangle ((s₁, z₁) : ℝ × EuclideanSpace ℝ (Fin c.dim)) (s₁, z₀) w]
    obtain ⟨X, K, hXL, hX⟩ := hkF w hwT
    obtain ⟨z', -, hz', hΨ'⟩ := iws_worldline_of_small_field hε hδ'0.le hδ'1 hXL hX hq' hσ
    exact ⟨z', hz', hΨ'⟩
  intro q' hq' s hs
  have hzz : dist (c' q') z₀ < ε / 8 := hq'.2
  have hzB : dist (c' q') z₀ + N * D' < ε / 4 := by linarith
  have hts : |s - t₀| ≤ N * (ε / 4) := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2, ht₀I.1, ht₀I.2]
  obtain ⟨z', hz'd, hz'Ψ⟩ := wcc_iterate hD'0 hstep ht₀I hzB N le_rfl s hs hts
  have hsc : s ∈ c.times := interior_subset (hint hs)
  have hz'b : dist z' z₀ ≤ ε / 2 := by linarith [dist_triangle z' (c' q') z₀]
  refine ⟨c.toSpaceTime (c'.symm z', ⟨s, hsc⟩),
    ⟨(s, z'), ⟨hs, Metric.mem_closedBall.2 hz'b⟩, iws_read _ _ c c' hsc z'⟩, rfl, ?_⟩
  rw [hΨ, iws_read _ _ c c' hsc, iws_read _ _ c c' ht₀] at hz'Ψ
  rw [hz'Ψ, c'.left_inv hq'.1]

omit [NeZero (Module.finrank ℝ E)] in
/-- **Child 9a-1b: the static images of a compact chart set are images at every nearby time**
(the frozen `LimitRowWorldlineChartCaptureStatement`): `wcc_local` at each point of `K₀`, and a
finite union of the compact sets `L` (see the module docstring). -/
theorem limitRowWorldlineChartCapture : LimitRowWorldlineChartCaptureStatement.{u} E := by
  intro _ Y Z htol φ R C hZ a M hlt hS hI hIn hcompat D c t₀ t₁ t₂ ht₀ ht₀I hint hstar K₀ hK₀
  obtain ⟨G, hG⟩ := wcc_exists_core htol hZ hlt hS D
  refine hK₀.induction_on
    (p := fun S => ∃ L : Set R.flow.SpaceTime, IsCompact L ∧
      (∀ y ∈ L, ∃ (q' : c.Carrier) (s : ℝ) (hs : s ∈ c.times), s ∈ Icc t₁ t₂ ∧
        y = c.toSpaceTime (q', ⟨s, hs⟩)) ∧
      ∀ᶠ k in atTop, ∀ q' ∈ S, ∀ s ∈ Icc t₁ t₂, ∃ y' ∈ L, (y'.time : ℝ) = s ∧
        D.map k y' = D.map k (c.toSpaceTime (q', ⟨t₀, ht₀⟩)))
    ⟨∅, isCompact_empty, fun _ h => h.elim, Eventually.of_forall fun _ _ h => h.elim⟩
    (fun s t hst ⟨L, hL, hLc, hev⟩ => ⟨L, hL, hLc, hev.mono fun _ h q hq => h q (hst hq)⟩)
    (fun s t ⟨L, hL, hLc, hev⟩ ⟨L', hL', hLc', hev'⟩ => ⟨L ∪ L', hL.union hL', ?_, ?_⟩)
    (fun z _ => ?_)
  · rintro y (hy | hy)
    · exact hLc y hy
    · exact hLc' y hy
  · filter_upwards [hev, hev'] with k h1 h2
    rintro q (hq | hq) s hs
    · obtain ⟨y', hy', hy't, hy'm⟩ := h1 q hq s hs
      exact ⟨y', Or.inl hy', hy't, hy'm⟩
    · obtain ⟨y', hy', hy't, hy'm⟩ := h2 q hq s hs
      exact ⟨y', Or.inr hy', hy't, hy'm⟩
  · obtain ⟨O, hO, hzO, L, hL, hLc, hev⟩ :=
      wcc_local htol hZ hlt hS G c ht₀ ht₀I hint hstar z
    rw [hG] at hev
    exact ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hzO), L, hL, hLc, hev⟩

end RicciFlow.Bamler.Structure
