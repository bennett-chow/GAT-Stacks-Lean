/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatWindowLocalGeometryPrime
import RicciFlow.Bamler.Structure.ForwardFlatChartsProof
import RicciFlow.Bamler.Structure.ChartsScalarVanishProof
import RicciFlow.Bamler.Structure.Thm1560RicciEnergyFloorsProof
import RicciFlow.Bamler.Structure.CentredPastChartBallT2
import RicciFlow.Analysis.Manifold.PullbackSegmentDistance

/-! # The local geometry of flatly converging charts on regular rows, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_splitting_map_HE_control_beyond`
(TeX line 6454), the step "the `C²` convergence gives `|Ric| ≤ 1`" of the chart-window
children. Proof of `CentredFlatWindowLocalGeometryStatement'`.

* `FlatWindowConverges.uniform_slice`: with the rows regular on `[Tᵢ - 1, Tᵢ + 1]`, joint
  convergence on `[a, b] ⊆ (-1, 1)` bounds the spatial derivatives of every slice, uniformly
  in the time (the proof of `FlatWindowConverges.slice`, whose threshold does not depend on
  the slice).
* `ricNormJet_svJ0`: `|Ric|²` vanishes at the flat jet.
* `centredFlatWindowLocalGeometry'`: the segment bound (`√2 |x| ≤ 2 |x|`), the ball capture
  `RicciFlow.Geometry.chartBallCapture'` (lower bound `½`, radius `1`, `1/4 < √½`) and the
  continuity of `ricNormJet` at the flat jet, fed with the `C²` defects of the slices
  (`norm_jet2_coefficientGram_sub_le`), as in `chartsScalarVanish`.

No `hCharts`, Prop 17.3, Cor 17.2, Nash-transfer or `WorkingAssumptionStatement` input is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis DifferentialGeometry.Geometry
open DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Bamler.Structure.ChartScalar
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- `|Ric|²` vanishes at the constant identity jet. -/
theorem ricNormJet_svJ0 (n : ℕ) :
    ricNormJet (EuclideanSpace ℝ (Fin n)) (svJ0 n) = 0 := by
  unfold ricNormJet
  simp [svJ0, jetRicci, jetRiemann, DifferentialGeometry.Analysis.jetChristoffel,
    jetChristoffelDeriv]

/-- The Euclidean inner product of two standard basis vectors. -/
theorem inner_single_one_single_one {n : ℕ} (a b : Fin n) :
    inner ℝ (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single b (1 : ℝ)) =
      if a = b then (1 : ℝ) else 0 := by
  rw [EuclideanSpace.inner_single_left, PiLp.single_apply]
  by_cases hab : a = b <;> simp [hab]

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The chart defect is the flat defect read on standard basis vectors. -/
theorem chartDefect_eq_inner {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (ψ : E4 → M)
    (q : Fin 4 × Fin 4) :
    chartDefect g ψ q = fun z => g.inner (ψ z)
      (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E) ψ z (EuclideanSpace.single q.1 1))
      (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E) ψ z (EuclideanSpace.single q.2 1)) -
        inner ℝ (EuclideanSpace.single q.1 (1 : ℝ)) (EuclideanSpace.single q.2 (1 : ℝ)) := by
  funext z
  rw [inner_single_one_single_one]
  rfl

section Uniform
variable {X : ℕ → ClosedUnitRicciSource.{u} E} {T : ℕ → ℝ} {p : ∀ i, (X i).data.M}
  {U : ℕ → Set E4} {χ : ∀ i, E4 → (X i).data.M}

/-- **Uniform slices of joint convergence.** With the rows regular on `[Tᵢ - 1, Tᵢ + 1]`,
joint flat convergence on `[a, b] ⊆ (-1, 1)` bounds the spatial derivatives of the slice
defects at every time of `[Tᵢ + a, Tᵢ + b]`, with one threshold for all times. -/
theorem FlatWindowConverges.uniform_slice
    (hreg : ∀ i, Icc (T i - 1) (T i + 1) ⊆ (X i).domain.regular)
    (hch : CentredChartsRegular X p U χ) {a b : ℝ} (h : FlatWindowConverges X T χ a b)
    (ha : -1 < a) (hb : b < 1) {K : Set E4} (hK : IsCompact K) (m : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ i in atTop, K ⊆ U i ∧ ∀ t ∈ Icc (T i + a) (T i + b), ∀ x ∈ K, ∀ v w : E4,
      ‖v‖ ≤ 1 → ‖w‖ ≤ 1 →
      ‖iteratedFDeriv ℝ m (fun z => ((X i).data.S.base.metric t).inner (χ i z)
          (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E) (χ i) z v)
          (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E) (χ i) z w) - inner ℝ v w) x‖ ≤ ε := by
  obtain ⟨k0, hk0⟩ := h K hK m ε hε
  filter_upwards [eventually_ge_atTop k0, hch.2.1 K hK] with i hi hKU
  refine ⟨hKU, fun t ht x hx v w hv hw => ?_⟩
  obtain ⟨σ, hσ, rfl⟩ : ∃ σ ∈ Icc a b, t = T i + σ :=
    ⟨t - T i, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩
  have hmem : ((σ, x, v, w) : ℝ × E4 × E4 × E4) ∈ Ioo (-1 : ℝ) 1 ×ˢ (U i ×ˢ univ) :=
    ⟨⟨by linarith [hσ.1], by linarith [hσ.2]⟩, hKU hx, mem_univ _⟩
  have hs := RicciFlow.Analysis.Calculus.norm_iteratedFDeriv_slice_le
    (isOpen_Ioo.prod ((hch.1 i).1.prod isOpen_univ)) (flatDefect_contDiffOn hreg hch i)
    σ v w x hmem m
  refine hs.trans ?_
  exact hk0 i hi m le_rfl (σ, x, v, w)
    ⟨hσ, hx, mem_closedBall_zero_iff.2 hv, mem_closedBall_zero_iff.2 hw⟩

end Uniform


/-! ## One row -/

section Row
variable (X : ClosedUnitRicciSource.{u} E) {χ : E4 → X.data.M} {U : Set E4}

/-- **Distance to the chart image, along the segment.** If `χ 0 = p` and `χ^* g(t) ≤ 2 δ` on
`B̄(0, ρ) ⊆ U`, then `d_t(p, χ x) ≤ 2 |x|` for `|x| ≤ ρ`. -/
theorem ClosedUnitRicciSource.edist_chart_le (hU : IsOpen U)
    (hχ : ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ, E) ∞ χ U) {p : X.data.M} (hp : χ 0 = p) {t ρ : ℝ}
    (hKU : Metric.closedBall (0 : E4) ρ ⊆ U)
    (hup : ∀ z ∈ Metric.closedBall (0 : E4) ρ, ∀ v : E4,
      pullbackMetricCoefficients (X.data.S.base.metric t) χ z v v ≤ 2 * ‖v‖ ^ 2)
    {x : E4} (hx : x ∈ Metric.closedBall (0 : E4) ρ) :
    riemannianEDistOf (X.data.S.base.metric t) p (χ x) ≤ ENNReal.ofReal (2 * ‖x‖) := by
  have hρ : 0 ≤ ρ := (norm_nonneg x).trans (mem_closedBall_zero_iff.mp hx)
  have hsegK : segment ℝ (0 : E4) x ⊆ Metric.closedBall (0 : E4) ρ :=
    (convex_closedBall (0 : E4) ρ).segment_subset (Metric.mem_closedBall_self hρ) hx
  have hd := RicciFlow.Analysis.Manifold.riemannianEDistOf_le_of_pullbackMetric_segment
    (X.data.S.base.metric t) hU (hχ.of_le (by norm_num)) (hsegK.trans hKU) (Λ := 2)
    (by norm_num) fun z hz => hup z (hsegK hz) _
  rw [hp, sub_zero] at hd
  refine hd.trans (ENNReal.ofReal_le_ofReal ?_)
  have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  exact mul_le_mul_of_nonneg_right hs2 (norm_nonneg x)

/-- **`|Ric| ≤ 1` at a chart point with small `C²` defects.** -/
theorem ClosedUnitRicciSource.sqrt_normSq_ricci_chart_le_one (hU : IsOpen U)
    (hχ : ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ, E) ∞ χ U) (hV : Module.finrank ℝ E4 = Module.finrank ℝ E)
    {W : Set E4} (hW : IsOpen W) (hWU : W ⊆ U) {s : ℝ}
    (hinj : ∀ z ∈ W, Function.Injective (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E) χ z)) {w : E4} (hw : w ∈ W)
    {τ δ : ℝ} (hτ : 0 ≤ τ) (hτδ : ‖(coefficientGramCLM E4).comp (svAssemble 4)‖ * τ < δ)
    (hδ : ∀ J : MatJet E4 (Module.finrank ℝ E4), dist J (svJ0 4) ≤ δ →
      |ricNormJet E4 J - ricNormJet E4 (svJ0 4)| < 1)
    (hb : ∀ r : ℕ, r ≤ 2 → ∀ q,
      ‖iteratedFDeriv ℝ r (chartDefect (X.data.S.base.metric s) χ q) w‖ ≤ τ) :
    Real.sqrt (normSq0S (X.data.S.base.metric s) (χ w) 2 (X.data.S.ricciAt s (χ w))) ≤ 1 := by
  have hR := normSq_ricci_eq_ricNormJet (X.data.S.base.metric s) hW (hχ.mono hWU) hinj hV hw
  have hJ := norm_jet2_coefficientGram_sub_le (X.data.S.base.metric s) hU hχ (hWU hw) hτ hb
  have hd := hδ (jet2 (coefficientGram (pullbackMetricCoefficients
    (X.data.S.base.metric s) χ)) w) (by rw [dist_eq_norm]; linarith)
  rw [ricNormJet_svJ0, sub_zero] at hd
  simp only [SolutionOn.ricciAt, SolutionFamily.ricciAt]
  rw [hR]
  calc Real.sqrt _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (abs_lt.mp hd).2.le
    _ = 1 := Real.sqrt_one

end Row

/-- The constants of the proof: a radius `δ` of continuity of `ricNormJet` at the flat jet
(oscillation `< 1`), and defect sizes `τ₀` (injectivity, `C⁰` comparison) and `τ₂` (jets). -/
theorem exists_localGeometry_constants : ∃ δ τ0 τ2 : ℝ, 0 < τ0 ∧ τ0 ≤ 1 / 2 ∧
    ‖svAssemble 4‖ * τ0 ≤ 1 / 2 ∧ 0 < τ2 ∧
    ‖(coefficientGramCLM E4).comp (svAssemble 4)‖ * τ2 < δ ∧
    ∀ J : MatJet E4 (Module.finrank ℝ E4), dist J (svJ0 4) ≤ δ →
      |ricNormJet E4 J - ricNormJet E4 (svJ0 4)| < 1 := by
  obtain ⟨δ, hδ, hcont⟩ := exists_ricNormJet_close (V := E4) (S := {svJ0 4})
    isCompact_singleton (fun J hJ => by rw [mem_singleton_iff.mp hJ]; exact svJ0_det 4)
    one_pos
  have hΦ := norm_nonneg (svAssemble 4)
  have hΨ := norm_nonneg ((coefficientGramCLM E4).comp (svAssemble 4))
  obtain ⟨τ1, hτ1, hΦτ⟩ : ∃ τ : ℝ, 0 < τ ∧ ‖svAssemble 4‖ * τ ≤ 1 / 2 := by
    refine ⟨1 / (2 * (‖svAssemble 4‖ + 1)), by positivity, ?_⟩
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨τ2, hτ2, hΨτ⟩ : ∃ τ : ℝ, 0 < τ ∧
      ‖(coefficientGramCLM E4).comp (svAssemble 4)‖ * τ < δ := by
    refine ⟨δ / (2 * (‖(coefficientGramCLM E4).comp (svAssemble 4)‖ + 1)), by positivity, ?_⟩
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg hΨ hδ.le]
  exact ⟨δ, min τ1 (1 / 2), τ2, lt_min hτ1 (by norm_num), min_le_right _ _,
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hΦ).trans hΦτ, hτ2, hΨτ,
    fun J hJ => (hcont _ (mem_singleton _) J hJ).2⟩

/-- **The local geometry of flatly converging charts on regular rows**, proved. -/
theorem centredFlatWindowLocalGeometry' : CentredFlatWindowLocalGeometryStatement'.{u} E := by
  intro hdim X T p U χ hreg hch hflat ρ
  have hV : Module.finrank ℝ E4 = Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, hdim]
  obtain ⟨δ, τ0, τ2, hτ0p, hτ0h, hΦτ0, hτ2, hΨτ, hcont⟩ := exists_localGeometry_constants
  have hK : IsCompact (Metric.closedBall (0 : E4) (ρ + 2)) := isCompact_closedBall _ _
  have ha : (-1 : ℝ) < -1 / 8 := by norm_num
  have hb : (1 / 8 : ℝ) < 1 := by norm_num
  filter_upwards [hflat.uniform_slice hreg hch ha hb hK 0 hτ0p,
    hflat.uniform_slice hreg hch ha hb hK 0 hτ2,
    hflat.uniform_slice hreg hch ha hb hK 1 hτ2,
    hflat.uniform_slice hreg hch ha hb hK 2 hτ2] with i h0' h0 h1 h2 x hx
  obtain ⟨hKU, h0'⟩ := h0'
  have hxρ : ‖x‖ ≤ ρ := mem_closedBall_zero_iff.mp hx
  have hwin : ∀ t ∈ Icc (T i - 1 / 8) (T i + 1 / 8), t ∈ Icc (T i + -1 / 8) (T i + 1 / 8) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the `C⁰` comparison with the Euclidean metric
  have hC0 : ∀ t ∈ Icc (T i - 1 / 8) (T i + 1 / 8), ∀ z ∈ Metric.closedBall (0 : E4) (ρ + 2),
      ∀ u : E4, ‖u‖ ≤ 1 →
        |pullbackMetricCoefficients ((X i).data.S.base.metric t) (χ i) z u u - ‖u‖ ^ 2| ≤
          1 / 2 := by
    intro t ht z hz u hu
    have h := h0' t (hwin t ht) z hz u u hu hu
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, real_inner_self_eq_norm_sq] at h
    rw [pullbackMetricCoefficients_apply]
    exact h.trans hτ0h
  have hlow : ∀ t ∈ Icc (T i - 1 / 8) (T i + 1 / 8), ∀ z ∈ Metric.closedBall (0 : E4) (ρ + 2),
      ∀ v : E4,
        1 / 2 * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients ((X i).data.S.base.metric t) (χ i) z v v := by
    intro t ht z hz v
    refine le_bilin_of_unit _ (fun u hu => ?_) v
    have h := (abs_le.mp (hC0 t ht z hz u hu.le)).1
    rw [hu] at h
    linarith
  have hup : ∀ t ∈ Icc (T i - 1 / 8) (T i + 1 / 8), ∀ z ∈ Metric.closedBall (0 : E4) (ρ + 2),
      ∀ v : E4,
        pullbackMetricCoefficients ((X i).data.S.base.metric t) (χ i) z v v ≤ 2 * ‖v‖ ^ 2 := by
    intro t ht z hz v
    refine RicciFlow.Analysis.Manifold.bilin_apply_self_le_of_unit _ (fun u hu => ?_) v
    have h := (abs_le.mp (hC0 t ht z hz u hu)).2
    have hu2 : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg u) hu
    linarith
  -- injectivity of the differentials on `B(0, ρ + 2)`
  have hinj : ∀ t ∈ Icc (T i - 1 / 8) (T i + 1 / 8), ∀ z ∈ Metric.ball (0 : E4) (ρ + 2),
      Function.Injective (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E) (χ i) z) := by
    intro t ht z hz
    refine injective_mfderiv_of_chartDefect ((X i).data.S.base.metric t) (χ i) hτ0p.le hΦτ0
      fun q => ?_
    have h := h0' t (hwin t ht) z (Metric.ball_subset_closedBall hz)
      (EuclideanSpace.single q.1 1) (EuclideanSpace.single q.2 1) (by simp) (by simp)
    rw [norm_iteratedFDeriv_zero] at h
    rw [chartDefect_eq_inner]
    exact h
  have hK0 : Metric.closedBall (0 : E4) ρ ⊆ Metric.closedBall (0 : E4) (ρ + 2) :=
    Metric.closedBall_subset_closedBall (by linarith)
  refine ⟨?_, fun τ hτ s hs y hy => ?_⟩
  · -- the segment from `0` to `x`
    have hT : T i ∈ Icc (T i - 1 / 8) (T i + 1 / 8) := ⟨by linarith, by linarith⟩
    exact (X i).edist_chart_le (hch.1 i).1 (hch.2.2 i).1 (hch.1 i).2.2 (hK0.trans hKU)
      (fun z hz v => hup (T i) hT z (hK0 hz) v) hx
  · -- the ball capture at time `τ`
    have hball1 : Metric.closedBall x 1 ⊆ Metric.closedBall (0 : E4) (ρ + 2) := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      have := Metric.mem_closedBall.mp hz
      rw [dist_eq_norm] at this
      linarith [norm_le_insert' z x]
    have hq : (1 / 4 : ℝ) ≤ Real.sqrt (1 / 2) * 1 := by
      rw [mul_one]
      exact Real.le_sqrt_of_sq_le (by norm_num)
    obtain ⟨w, hw, rfl⟩ := RicciFlow.Geometry.chartBallCapture'.{u} E 4 (X i).data.M
      ((X i).data.S.base.metric τ) (χ i) (U i) x 1 (1 / 2) hdim.symm (hch.1 i).1
      (hch.2.2 i).1 (by norm_num) (hball1.trans hKU)
      (fun z hz v => hlow τ hτ z (hball1 hz) v) y (hy.trans_le (ENNReal.ofReal_le_ofReal hq))
    -- the Ricci bound at `χ w`, time `s`
    have hwK : w ∈ Metric.closedBall (0 : E4) (ρ + 2) := hball1 hw
    have hwB : w ∈ Metric.ball (0 : E4) (ρ + 2) := by
      rw [Metric.mem_ball, dist_zero_right]
      have := Metric.mem_closedBall.mp hw
      rw [dist_eq_norm] at this
      linarith [norm_le_insert' w x]
    refine (X i).sqrt_normSq_ricci_chart_le_one (hch.1 i).1 (hch.2.2 i).1 hV Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans hKU) (hinj s hs) hwB hτ2.le hΨτ
      hcont fun r hr q => ?_
    rw [chartDefect_eq_inner]
    interval_cases r
    · exact h0.2 s (hwin s hs) w hwK _ _ (by simp) (by simp)
    · exact h1.2 s (hwin s hs) w hwK _ _ (by simp) (by simp)
    · exact h2.2 s (hwin s hs) w hwK _ _ (by simp) (by simp)

end RicciFlow.Bamler.Structure
