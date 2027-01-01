/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredRowKernelLocalShiftProof
import RicciFlow.Bamler.Structure.LimitRowImageWorldlineStaticProof
import RicciFlow.Bamler.Structure.CodimTwoSlicePreimagePointCaptureProof
import RicciFlow.Bamler.Structure.CentredBaseRowSlabIdentificationProof
import RicciFlow.Bamler.Structure.LimitRowAlongWholeTestsDensityEqProof

/-! # Child (α2b-i): the glued maps are locally uniformly continuous into the rows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex` line 7129 (`Lem_conv_P_star`); Bamler II,
arXiv:2008.09298v2, Theorem 9.31(b), (c) (`Thm_smooth_convergence`: `ψ_k^* g_k → g^∞`,
`ψ_k^* ∂_t → ∂_t`).

`centredRowMapLocalDistance` proves the frozen `CentredRowMapLocalDistanceStatement`
(`CentredRowKernelLocalShiftProof.lean`), with no children, through the generic
`limitRowMapLocalDistance` for glued maps of a window along the whole sequence.

*Proof.* Let `x ∈ ℛ*`. Take a regular chart `c`, an atlas chart `c'` of its carrier and
coordinates `w = (t(x), q₀)` of `x` (`LimitRowSpacetimeMapsAlong'.exists_chart_ball`). The chart
region of `ℛ*` is open, so it contains `B(w, 2ε₀)`. Read the maps as `Ψ_k(σ, z) = ψ_k c(c'⁻¹ z, σ)`.

* By `joint_metric` at order `0` the pulled back row metrics are bounded by `Λ` on
  `B̄(w, ε₀)` for large `k`, so a coordinate segment `[z_a, z_b]` at a time `s` has image of
  `g_k(T_k + s)`-length `≤ √Λ |z_b - z_a|` (`riemannianEDistOf_le_of_pullbackMetric_segment`).
* By the proved chart field (`limitRowGlueWorldlineChartField`, from `time_vector` and
  `joint_metric`) there is for large `k` a field `X_k` on `B̄(w, ε₀)` with `|X_k| ≤ δ'` and
  `dΨ_k(1, X_k) = 0`; its integral curves (`iws_worldline_of_small_field`) give, for `p` near `w`
  and a time `s` with `|s - p.1| ≤ ε₀ / 4`, a point `z'` with `|z' - p.2| ≤ δ' ε₀ / 3` and
  `Ψ_k(s, z') = Ψ_k(p)`, forwards or backwards in time.

Let `U` be the chart box `{c(y, τ) : |c' y - q₀| < η, |τ - t(x)| < η}`. For `x' = c(y, τ) ∈ U`,
`Ψ_k(τ, c' y) = Ψ_k(t(x), z₁)` and `Ψ_k(t(x), q₀) = Ψ_k(τ, z₂)` with `z₁, z₂` within `η` of
`c' y`, `q₀`. Hence both distances `d_{T_k + t(x)}` and `d_{T_k + τ}` of `ψ_k x`, `ψ_k x'` are
same-time distances of chart points `2η` apart, so at most `2 √Λ η ≤ ε`. No metric comparison
between different times is needed: the image of a chart point is exactly a chart point at every
nearby time.

No `hCharts`, Prop 17.3, Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, Nash-transfer,
`NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity, `prop161_frontier`,
`cor162_canonical_frontier`, all-`φ` or all-`Δ` binder, `CentredPastRadiusFloor`,
`WindowCurvatureBound`, `Enlarged*` or `CurvatureDecay` input is a binder of any statement here.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The glued maps `D` along the whole sequence are the maps of a gluing core along `id` (as in
`LimitRowImageWorldlineStaticProof.lean`). -/
private theorem crmd_exists_core [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {a : ℝ} {M : ℕ}
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}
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

/-- **The glued maps are locally uniformly continuous into the rows** (generic form of
(α2b-i)). For glued maps `D` of a window along the whole sequence, `x ∈ ℛ*` and `ε > 0`, there
is a neighbourhood `U` of `x` such that eventually, for all `x' ∈ U` and both
`τ ∈ {t(x), t(x')}`, `d_{g_k(T_k + τ)}(ψ_k x, ψ_k x') ≤ ε`. See the module docstring. -/
theorem limitRowMapLocalDistance [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (htol : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {a : ℝ} {M : ℕ}
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id)
    {x : R.flow.SpaceTime} (hx : x ∈ limitRowStar Z φ R C M a hI hIn hcompat)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 x, ∀ᶠ k in atTop, ∀ x' ∈ U, ∀ τ : ℝ, (τ = (x.time : ℝ) ∨ τ = (x'.time : ℝ)) →
      riemannianEDistOf ((Z (φ k)).S.base.metric ((Z (φ k)).T + τ))
        (D.map k x) (D.map k x') ≤ ENNReal.ofReal ε := by
  classical
  set Star := limitRowStar Z φ R C M a hI hIn hcompat with hStar
  have hR : R.times = Iic 0 := hZ.2.1
  have hSo : IsOpen Star := isOpen_limitRowStar hR hS hI hIn hcompat
  obtain ⟨G, hG⟩ := crmd_exists_core htol hZ hlt hS D
  obtain ⟨hxw, -⟩ := id hx
  -- a chart at `x`
  obtain ⟨c, c', hs, hc', hint, -, q₀, ρ, hρ, hball, -, hq₀⟩ :=
    D.exists_chart_ball hR hx rfl hxw.2
  have hq₀t : q₀ ∈ c'.target := hball (Metric.mem_ball_self hρ)
  set t₀ : ℝ := (x.time : ℝ) with ht₀
  set w : ℝ × EuclideanSpace ℝ (Fin c.dim) := (t₀, q₀) with hw
  have hwR : w ∈ lrstChartRegion₀ c c' Star := by
    exact ⟨hint, hq₀t, fun _ => (congrArg (· ∈ Star) hq₀).mpr hx⟩
  obtain ⟨r₁, hr₁, hr₁b⟩ :=
    Metric.isOpen_iff.1 (isOpen_lrstChartRegion₀ c c' hSo) w hwR
  set ε₀ : ℝ := r₁ / 2 with hε₀def
  have hε₀ : 0 < ε₀ := by positivity
  have hball2 : Metric.ball w (2 * ε₀) ⊆ lrstChartRegion₀ c c' Star := by
    have h2 : 2 * ε₀ = r₁ := by rw [hε₀def]; ring
    rw [h2]
    exact hr₁b
  -- the compact coordinate ball `K_b = B̄(w, ε₀)`
  set Kb : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) := Metric.closedBall w ε₀ with hKb
  have hKbc : IsCompact Kb := isCompact_closedBall w _
  have hKbs : Kb ⊆ lrstChartRegion₀ c c' Star :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball2
  have hmemt : ∀ s : ℝ, |s - w.1| < 2 * ε₀ → s ∈ c.times := by
    intro s hs'
    have hb : (s, w.2) ∈ Metric.ball w (2 * ε₀) := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hs' (by linarith)
    exact interior_subset (hball2 hb).1
  set lo : ℝ := w.1 - 7 * ε₀ / 4 with hlo
  set hi : ℝ := w.1 + 7 * ε₀ / 4 with hhi
  have hlot : lo ∈ c.times := hmemt _ (by rw [abs_lt]; constructor <;> linarith)
  have hhit : hi ∈ c.times := hmemt _ (by rw [abs_lt]; constructor <;> linarith)
  have hslab : Icc lo hi ⊆ c.times := c.ordConnected_times.out hlot hhit
  have hlohi : lo < hi := by linarith
  have hSol := c.isRicciFlowOn.isSolutionOn_closed hlohi hslab
  have hcs : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  have hP : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      pullbackMetricCoefficients (c.metric q.1) c'.symm q.2) (Ioo lo hi ×ˢ c'.target) :=
    ChartScalar.contDiffOn_joint_pullbackMetricCoefficients hSol.smoothMetric isOpen_Ioo
      (fun t ht => ht) c'.open_target hcs
  have hKbP : Kb ⊆ Ioo lo hi ×ˢ c'.target := by
    intro q hq
    have h1 : |q.1 - w.1| ≤ ε₀ := by
      have h2 := Metric.mem_closedBall.1 hq
      rw [Prod.dist_eq] at h2
      rw [← Real.dist_eq]
      exact (le_max_left _ _).trans h2
    rw [abs_le] at h1
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, (hKbs hq).2.1⟩
  -- a bound for the limit chart metrics on `K_b`
  obtain ⟨Λ₀, hΛ₀⟩ := hKbc.exists_bound_of_continuousOn (hP.continuousOn.mono hKbP)
  have hwK : w ∈ Kb := Metric.mem_closedBall_self hε₀.le
  have hΛ₀0 : 0 ≤ Λ₀ := (norm_nonneg _).trans (hΛ₀ _ hwK)
  have hlim1 : ∀ p ∈ Kb, ∀ u : EuclideanSpace ℝ (Fin c.dim), ‖u‖ ≤ 1 →
      pullbackMetricCoefficients (c.metric p.1) c'.symm p.2 u u ≤ Λ₀ := by
    intro p hp u hu
    set P := pullbackMetricCoefficients (c.metric p.1) c'.symm p.2 with hPdef
    have h1 : ‖P u u‖ ≤ ‖P‖ * ‖u‖ * ‖u‖ := P.le_opNorm₂ u u
    have h3 : 0 ≤ ‖P‖ := norm_nonneg _
    have h4 : 0 ≤ ‖u‖ := norm_nonneg _
    have h6 : ‖u‖ * ‖u‖ ≤ 1 := by nlinarith
    have h5 : ‖P‖ * ‖u‖ * ‖u‖ ≤ ‖P‖ := by
      rw [mul_assoc]
      exact mul_le_of_le_one_right h3 h6
    have h7 : ‖P u u‖ ≤ Λ₀ := h1.trans (h5.trans (hΛ₀ p hp))
    rw [Real.norm_eq_abs] at h7
    exact (le_abs_self _).trans h7
  -- `C⁰` convergence of the pulled back row metrics on `K_b × B̄ × B̄`
  set S4 : Set (ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim)) :=
    (fun p : (ℝ × EuclideanSpace ℝ (Fin c.dim)) ×
        (EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim)) =>
      (p.1.1, p.1.2, p.2.1, p.2.2)) ''
      (Kb ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1)) with hS4
  have hS4c : IsCompact S4 :=
    (hKbc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).image
      (by fun_prop)
  have hS4s : S4 ⊆ lrstChartRegion c c' Star := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(hKbs hp.1).1, (hKbs hp.1).2.1, (hKbs hp.1).2.2⟩
  obtain ⟨k₀, hk₀⟩ := D.joint_metric c c' hc' S4 hS4c hS4s 0 1 one_pos
  set Λ : ℝ := Λ₀ + 1 with hΛ
  have hΛ0 : 0 ≤ Λ := by linarith
  have hupper : ∀ k, k₀ ≤ k → ∀ p ∈ Kb, ∀ hp : p.1 ∈ c.times,
      ∀ v : EuclideanSpace ℝ (Fin c.dim), pullbackMetricCoefficients
        ((Z (φ k)).S.base.metric ((Z (φ k)).T + p.1))
        (lrstSliceRead (D.map k) c c' p.1 hp) p.2 v v ≤ Λ * ‖v‖ ^ 2 := by
    intro k hk p hp hp1 v
    refine RicciFlow.Analysis.Manifold.bilin_apply_self_le_of_unit _ (fun u hu => ?_) v
    have hu1 : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1 :=
      mem_closedBall_zero_iff.2 hu
    have hm : ((p.1, p.2, u, u) : ℝ × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim)) ∈ S4 :=
      ⟨((p.1, p.2), (u, u)), ⟨hp, hu1, hu1⟩, rfl⟩
    have hb := hk₀ k hk 0 le_rfl _ hm
    simp only [CheegerGromovCompactness.mapDerivNorm, norm_iteratedFDeriv_zero,
      Real.norm_eq_abs] at hb
    have hb' : |pullbackMetricCoefficients ((Z (φ k)).S.base.metric ((Z (φ k)).T + p.1))
        (lrstSliceRead (D.map k) c c' p.1 hp1) p.2 u u -
        pullbackMetricCoefficients (c.metric p.1) c'.symm p.2 u u| ≤ 1 := by
      convert hb using 3
      · simp only [lrstRowMetricCoord, hp1, ↓reduceDIte]
        rfl
      · rfl
    linarith [(abs_le.1 hb').2, hlim1 p hp u hu]
  -- the compact chart image of `K_b`
  set Lr := lrstRead (fun y : R.flow.SpaceTime => y) x c c' '' Kb with hLrdef
  have hrc : ContinuousOn (lrstRead (fun y : R.flow.SpaceTime => y) x c c') Kb :=
    (continuousOn_lrstRead_id c c' x).mono fun p hp =>
      ⟨interior_subset (hKbs hp).1, (hKbs hp).2.1⟩
  have hLrc : IsCompact Lr := hKbc.image_of_continuousOn hrc
  have hLrs : Lr ⊆ Star := by
    rintro _ ⟨p, hp, rfl⟩
    exact ((mem_lrstChartRegion₀_iff c c' x _ p).1 (hKbs hp)).2.2
  have hLr : ∀ p ∈ Kb, ∀ h : p.1 ∈ c.times, c.toSpaceTime (c'.symm p.2, ⟨p.1, h⟩) ∈ Lr :=
    fun p hp h => ⟨p, hp, by simp only [lrstRead, h, ↓reduceDIte, lrstSliceRead]⟩
  -- the sizes
  set L : ℝ := Real.sqrt Λ + 1 with hL
  have hL0 : 0 < L := by positivity
  set η : ℝ := min (ε₀ / 4) (ε / (2 * L)) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηε₀ : η ≤ ε₀ / 4 := min_le_left _ _
  have hηε : Real.sqrt Λ * (2 * η) ≤ ε := by
    have h1 : η ≤ ε / (2 * L) := min_le_right _ _
    have h2 : Real.sqrt Λ ≤ L := by linarith
    calc Real.sqrt Λ * (2 * η) ≤ L * (2 * (ε / (2 * L))) := by gcongr
      _ = ε := by field_simp
  set δ' : ℝ := min (1 / 2) (3 * η / ε₀) with hδ'def
  have hδ' : 0 < δ' := lt_min (by norm_num) (by positivity)
  have hδ'η : δ' * (ε₀ / 3) ≤ η := by
    have h1 : δ' ≤ 3 * η / ε₀ := min_le_right _ _
    calc δ' * (ε₀ / 3) ≤ 3 * η / ε₀ * (ε₀ / 3) := by gcongr
      _ = η := by field_simp
  -- the neighbourhood: a chart box around `x`
  set U : Set R.flow.SpaceTime := c.toSpaceTime ''
    ((c'.source ∩ c' ⁻¹' Metric.ball q₀ η) ×ˢ {τ : c.times | |(τ : ℝ) - t₀| < η}) with hU
  have hUo : IsOpen U :=
    c.isOpenEmbedding_toSpaceTime.isOpenMap _
      ((c'.isOpen_inter_preimage Metric.isOpen_ball).prod
        (isOpen_lt ((continuous_subtype_val.sub continuous_const).abs) continuous_const))
  have hxU : x ∈ U := by
    refine ⟨(c'.symm q₀, ⟨t₀, hs⟩), ⟨⟨c'.map_target hq₀t, ?_⟩, ?_⟩, hq₀⟩
    · rw [mem_preimage, c'.right_inv hq₀t]
      exact Metric.mem_ball_self hη
    · change |t₀ - t₀| < η
      rw [sub_self, abs_zero]
      exact hη
  refine ⟨U, hUo.mem_nhds hxU, ?_⟩
  filter_upwards [limitRowGlueWorldlineChartField (E := E) Y Z htol φ R C hZ a M hlt hS hI
    hIn hcompat id strictMono_id G c c' hc' w ε₀ hε₀ hball2 δ' hδ',
    eventually_ge_atTop k₀, D.exhausts Lr hLrc hLrs] with k hkF hk0 hkdom
  obtain ⟨Xf, Kf, hXL, hX⟩ := hkF
  set Ψ := lrstRead (G.map k) (Z (φ k)).p c c' with hΨ
  -- the worldline step, forwards or backwards in time
  have hstep : ∀ p : ℝ × EuclideanSpace ℝ (Fin c.dim), p ∈ Metric.ball w (ε₀ / 2) →
      ∀ s : ℝ, |s - p.1| ≤ ε₀ / 4 → ∃ z', dist z' p.2 ≤ η ∧ Ψ (s, z') = Ψ p := by
    intro p hp s hsp
    obtain ⟨z', -, hz', hΨz⟩ := iws_worldline_of_small_field hε₀ hδ'.le (min_le_left _ _) hXL
      hX hp hsp
    have e : p.1 + (s - p.1) = s := by ring
    rw [e] at hΨz
    exact ⟨z', hz'.trans hδ'η, hΨz⟩
  -- the same-time distance of two chart points
  have hsp : ∀ (s : ℝ) (hs' : s ∈ c.times), |s - t₀| ≤ ε₀ →
      ∀ za zb : EuclideanSpace ℝ (Fin c.dim), dist za q₀ ≤ 2 * η → dist zb q₀ ≤ 2 * η →
      riemannianEDistOf ((Z (φ k)).S.base.metric ((Z (φ k)).T + s)) (Ψ (s, za)) (Ψ (s, zb)) ≤
        ENNReal.ofReal (Real.sqrt Λ * ‖zb - za‖) := by
    intro s hs' hst za zb hza hzb
    rw [hΨ, iws_read _ _ c c' hs', iws_read _ _ c c' hs', hG]
    have hsub : Metric.closedBall q₀ (2 * η) ⊆ Metric.ball q₀ ε₀ :=
      Metric.closedBall_subset_ball (by linarith)
    have hsegB : segment ℝ za zb ⊆ Metric.closedBall q₀ (2 * η) :=
      (convex_closedBall q₀ _).segment_subset (Metric.mem_closedBall.2 hza)
        (Metric.mem_closedBall.2 hzb)
    have hzK : ∀ z ∈ Metric.ball q₀ ε₀, ((s, z) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈ Kb := by
      intro z hz
      rw [hKb, Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq]
      exact max_le hst (Metric.mem_ball.1 hz).le
    have hfs : ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ (lrstSliceRead (D.map k) c c' s hs')
        (Metric.ball q₀ ε₀) :=
      (D.slice_smooth c k s hs').comp (hcs.mono fun z hz => (hKbs (hzK z hz)).2.1)
        fun z hz => hkdom (hLr _ (hzK z hz) hs')
    exact RicciFlow.Analysis.Manifold.riemannianEDistOf_le_of_pullbackMetric_segment
      ((Z (φ k)).S.base.metric ((Z (φ k)).T + s)) (f := lrstSliceRead (D.map k) c c' s hs')
      Metric.isOpen_ball (hfs.of_le (by exact_mod_cast le_top)) (hsegB.trans hsub) hΛ0
      (fun y hy => hupper k hk0 (s, y) (hzK y (hsub (hsegB hy))) hs' (zb - za))
  have hfin : ∀ za zb : EuclideanSpace ℝ (Fin c.dim), dist zb za ≤ 2 * η →
      ENNReal.ofReal (Real.sqrt Λ * ‖zb - za‖) ≤ ENNReal.ofReal ε := by
    intro za zb hd
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)).trans
      hηε)
    rw [← dist_eq_norm]
    exact hd
  have hmapx : D.map k x = Ψ w := by
    change D.map k x = lrstRead (G.map k) (Z (φ k)).p c c' (t₀, q₀)
    rw [iws_read _ _ c c' hs, hG, hq₀]
  rintro _ ⟨⟨y, τ⟩, ⟨⟨hy, hyb⟩, hτ⟩, rfl⟩ τ' hτor
  have hyb' : dist (c' y) q₀ < η := hyb
  have hτη : |(τ : ℝ) - t₀| < η := hτ
  rw [abs_lt] at hτη
  have hmapx' : D.map k (c.toSpaceTime (y, τ)) = Ψ ((τ : ℝ), c' y) := by
    rw [hΨ, iws_read _ _ c c' τ.2, hG, c'.left_inv hy]
  have hτw : (((τ : ℝ), c' y) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈ Metric.ball w (ε₀ / 2) := by
    rw [Metric.mem_ball, Prod.dist_eq]
    refine max_lt ?_ ?_
    · change dist (τ : ℝ) t₀ < ε₀ / 2
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    · change dist (c' y) q₀ < ε₀ / 2
      linarith
  have hwτ : w ∈ Metric.ball w (ε₀ / 2) := Metric.mem_ball_self (by positivity)
  rcases hτor with rfl | rfl
  · -- at the time `t(x)`
    obtain ⟨z₁, hz₁, hΨ₁⟩ := hstep _ hτw t₀ (by
      change |t₀ - (τ : ℝ)| ≤ ε₀ / 4
      rw [abs_le]; constructor <;> linarith)
    rw [hmapx, hmapx', ← hΨ₁]
    have hz₁' : dist z₁ (c' y) ≤ η := hz₁
    have hd1 : dist z₁ q₀ ≤ 2 * η := by
      linarith [dist_triangle z₁ (c' y) q₀]
    refine (hsp t₀ hs (by rw [sub_self, abs_zero]; exact hε₀.le) q₀ z₁
      (by rw [dist_self]; linarith) hd1).trans (hfin _ _ hd1)
  · -- at the time `t(x')`
    obtain ⟨z₂, hz₂, hΨ₂⟩ := hstep w hwτ τ (by
      change |(τ : ℝ) - t₀| ≤ ε₀ / 4
      rw [abs_le]; constructor <;> linarith)
    rw [hmapx, hmapx', ← hΨ₂]
    have hz₂' : dist z₂ q₀ ≤ η := hz₂
    have hd2 : dist (c' y) z₂ ≤ 2 * η := by
      linarith [dist_triangle (c' y) q₀ z₂, dist_comm z₂ q₀]
    refine (hsp τ τ.2 (by rw [abs_le]; constructor <;> linarith) z₂ (c' y)
      (by linarith) (by linarith)).trans (hfin _ _ hd2)

/-- **(α2b-i), proved: `CentredRowMapLocalDistanceStatement`.** The limit rows of
`CentredPastRows` have tolerances `→ 0` and translated slab starts `-(1/2 + δᵢ⁻¹) < -1`, so
`limitRowMapLocalDistance` applies to the window at `-1`. -/
theorem centredRowMapLocalDistance : CentredRowMapLocalDistanceStatement.{u} E := by
  intro _ _ A X e y w T₀ L z p B δ D h Y hent φ R C hlim M hSet hI hIn hcompat Dg x hx ε hε
  have hlt : ∀ k, (h.limitRow Y hent (φ (k + M))).shiftStart < -1 := fun k => by
    rw [h.limitRow_shiftStart_eq Y hent]
    linarith [h.inv_ge (φ (k + M))]
  exact limitRowMapLocalDistance (h.limitRow_tolerance_tendsto Y hent) hlim hlt hSet
    Dg.toLimitRowSpacetimeMapsAlong' hx hε

end RicciFlow.Bamler.Structure
