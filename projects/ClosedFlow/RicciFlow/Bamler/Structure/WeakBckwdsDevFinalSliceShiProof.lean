/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevFinalSliceSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevFinalWindowShiSliceCapture

/-! # Child (B2-Shi) of the final-time convergence, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7293–7295; Shi, J. Differential Geom. 30 (1989); Chow–Lu–Ni, Theorem 14.16. This file
proves `WeakBckwdsDevFinalSliceShiStatement` (`WeakBckwdsDevFinalSliceSplit.lean`).

* `SplitConeLimitGen.eventually_closedBall_subset_image` (slice capture): for a compact `K`
  inside an open `S` of the limit there is `R > 0` such that eventually the time-`tᵢ` closed
  balls of radius `R` about `chartⱼ(w)`, `w ∈ K`, lie in `chartⱼ(S)`. This is the argument of
  `weakBckwdsDevFinalWindowSliceCapture` with the sector replaced by `S` and `closure V` by
  `K`: finitely many coordinate balls, the lower bound of the limit coefficients, the order-`0`
  slice convergence and `chartBallCapture'`.
* `weakBckwdsDevFinalSliceShi`: with `S = V`, `SlabSmall` at `η = 1` gives `|Rm| ≤ 1 < 2` on
  the time-`tᵢ` ball of radius `R` about `chartⱼ(w)` over `[tᵢ, Tᵢ]`; `closedRowBallForward`
  keeps the time-`σ` balls of radius `ρ = R / (2 e^{4n²})` inside it for `σ ∈ [tᵢ, Tᵢ]`; and
  `localInteriorShi` on `[s - θ, s]`, `s ∈ [tᵢ + θ, Tᵢ]`, inside the regular window
  `(tᵢ - e, Tᵢ + e)`, gives `|∇^p Rm|(chartⱼ(w), s) ≤ localInteriorShiConst n p 2 ρ θ`.

The drift hypothesis is not needed: the forward ball control comes from `|Rm| ≤ 2`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle RicciFlow.Geometry.Flow.LocalInteriorShi
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Slice capture by the chart images of an open set -/

/-- **Slice capture.** For a compact `K` inside an open `S` of the limit there is `R > 0` such
that eventually every time-`tᵢ` closed ball of radius `R` about `chartⱼ(w)`, `w ∈ K`, lies in
`chartⱼ(S)`. See the module docstring. -/
theorem SplitConeLimitGen.eventually_closedBall_subset_image {n k m : ℕ}
    (hdim : Module.finrank ℝ E = n) (hn : 0 < n) {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} (L : SplitConeLimitGen n k m X y t)
    {ξ : ℕ → ℕ} (hξ : StrictMono ξ) {S K : Set L.Limit} (hS : IsOpen S) (hK : IsCompact K)
    (hKS : K ⊆ S) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ j in atTop, ∀ w ∈ K,
      riemannianClosedBallOf
          ((X (L.subsequence (ξ j))).data.S.base.metric (t (L.subsequence (ξ j))))
          (L.chart (ξ j) w) R ⊆ L.chart (ξ j) '' S := by
  classical
  set c : L.Limit → OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin n)) :=
    fun x => chartAt (EuclideanSpace ℝ (Fin n)) x with hc
  have hca : ∀ x, c x ∈ atlas (EuclideanSpace ℝ (Fin n)) L.Limit := fun x => chart_mem_atlas _ x
  have hcs : ∀ x, ContMDiffOn (𝓡 n) (𝓡 n) ∞ (c x).symm (c x).target := fun x =>
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (hca x))
  -- coordinate balls
  have hloc : ∀ x, ∃ r : ℝ, 0 < r ∧ Metric.closedBall (c x x) (4 * r) ⊆ (c x).target ∧
      (x ∈ S → (c x).symm '' Metric.closedBall (c x x) (4 * r) ⊆ S) := by
    intro x
    have hmem : c x x ∈ (c x).target := (c x).map_source (mem_chart_source _ x)
    by_cases hxS : x ∈ S
    · have hWo : IsOpen ((c x).target ∩ (c x).symm ⁻¹' S) := (c x).isOpen_inter_preimage_symm hS
      have hW : c x x ∈ (c x).target ∩ (c x).symm ⁻¹' S :=
        ⟨hmem, by simpa only [mem_preimage, (c x).left_inv (mem_chart_source _ x)] using hxS⟩
      obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.mp hWo _ hW
      have hB : Metric.closedBall (c x x) (4 * (ε / 8)) ⊆ (c x).target ∩ (c x).symm ⁻¹' S :=
        (Metric.closedBall_subset_ball (by linarith)).trans hεW
      exact ⟨ε / 8, by positivity, fun z hz => (hB hz).1,
        fun _ => by rintro _ ⟨z, hz, rfl⟩; exact (hB hz).2⟩
    · obtain ⟨ε, hε, hεt⟩ := Metric.isOpen_iff.mp (c x).open_target _ hmem
      exact ⟨ε / 8, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hεt,
        fun h => absurd h hxS⟩
  choose r hr hrt hrS using hloc
  have hsubt : ∀ x {a : ℝ}, a ≤ 4 * r x → Metric.closedBall (c x x) a ⊆ (c x).target :=
    fun x a ha => (Metric.closedBall_subset_closedBall ha).trans (hrt x)
  have hcomp : ∀ x {a : ℝ}, a ≤ 4 * r x →
      IsCompact ((c x).symm '' Metric.closedBall (c x x) a) := fun x a ha =>
    (isCompact_closedBall _ _).image_of_continuousOn ((hcs x).continuousOn.mono (hsubt x ha))
  let O : L.Limit → Set L.Limit := fun x =>
    (c x).source ∩ (c x) ⁻¹' Metric.ball (c x x) (r x)
  have hOn : ∀ x ∈ K, O x ∈ 𝓝 x := fun x _ =>
    ((c x).isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
      ⟨mem_chart_source _ x, Metric.mem_ball_self (hr x)⟩
  obtain ⟨T, hTK, hcov⟩ := hK.elim_nhds_subcover O hOn
  -- the convergence and the lower bounds
  choose ηx hηx hconvx using fun x => L.metric_converges (c x) (hca x) _
    (hsubt x (a := 2 * r x) (by linarith [hr x])) (isCompact_closedBall _ _)
  choose μx hμx hμle using fun x => exists_pullback_coeff_lower_gen L.metric (hca x)
    (R := 2 * r x) (by linarith [hr x]) (hsubt x (by linarith [hr x])) hn
  have hpos : ∀ x, 0 < Real.sqrt (μx x / 2) * r x := fun x => by
    have := Real.sqrt_pos.2 (half_pos (hμx x))
    have := hr x
    positivity
  obtain ⟨ρ, hρ, hρle⟩ := exists_pos_le_of_finset T
    (fun x => Real.sqrt (μx x / 2) * r x / 2) fun x _ => by linarith [hpos x]
  refine ⟨ρ, hρ, ?_⟩
  have hξt : Tendsto ξ atTop atTop := hξ.tendsto_atTop
  have hev : ∀ x ∈ T, ∀ᶠ j in atTop,
      (c x).symm '' Metric.closedBall (c x x) (3 * r x) ⊆ L.domain (ξ j) ∧
      ∀ z ∈ Metric.closedBall (c x x) (2 * r x), ∀ v, μx x / 2 * ‖v‖ ^ 2 ≤
        pullbackMetricCoefficients
          ((X (L.subsequence (ξ j))).data.S.base.metric (t (L.subsequence (ξ j))))
          (L.chart (ξ j) ∘ (c x).symm) z v v := by
    intro x _
    obtain ⟨k0, hk0⟩ := hconvx x 0 (μx x / 2) (half_pos (hμx x))
    filter_upwards [hξt.eventually (L.exhausts _ (hcomp x (a := 3 * r x) (by linarith [hr x]))),
      hξt.eventually (eventually_ge_atTop k0)] with j hjD hjk
    refine ⟨hjD, fun z hz => le_bilin_of_unit _ fun u hu => ?_⟩
    have hmem : ((0, z, u, u) : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n)) ∈ Icc (-ηx x) (ηx x) ×ˢ (Metric.closedBall (c x x) (2 * r x) ×ˢ
          (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) :=
      ⟨⟨by linarith [hηx x], (hηx x).le⟩, hz, by simp [hu], by simp [hu]⟩
    have h0 := hk0 (ξ j) hjk 0 le_rfl _ hmem
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    have h4 := (abs_le.mp h0).1
    have hR : rowMetricCoord (X (L.subsequence (ξ j))).data.S.base.metric
        (t (L.subsequence (ξ j))) (L.chart (ξ j)) (c x) (0, z, u, u) =
        pullbackMetricCoefficients
          ((X (L.subsequence (ξ j))).data.S.base.metric (t (L.subsequence (ξ j))))
          (L.chart (ξ j) ∘ (c x).symm) z u u := by
      change ((X (L.subsequence (ξ j))).data.S.base.metric (t (L.subsequence (ξ j)) + 0)).inner
        _ _ _ = _
      rw [add_zero]
      rfl
    have hL : limitMetricCoord L.metric (c x) (0, z, u, u) =
        pullbackMetricCoefficients L.metric (c x).symm z u u := rfl
    rw [hR, hL] at h4
    have h3 := hμle x z hz u hu
    linarith
  filter_upwards [(Filter.eventually_all_finset T).2 hev] with j hj
  intro w hw p hp
  obtain ⟨x, hxT, hwO⟩ := mem_iUnion₂.1 (hcov hw)
  have hxS : x ∈ S := hKS (hTK x hxT)
  obtain ⟨hjD, hjL⟩ := hj x hxT
  set zw := c x w with hzw
  have hzb : dist zw (c x x) < r x := hwO.2
  have hΦ : ContMDiffOn (𝓡 n) 𝓘(ℝ, E) ∞ (L.chart (ξ j) ∘ (c x).symm)
      (Metric.ball (c x x) (3 * r x)) :=
    (L.chart_smooth (ξ j)).comp ((hcs x).mono (Metric.ball_subset_closedBall.trans
      (hsubt x (by linarith [hr x])))) fun z hz =>
        hjD ⟨z, Metric.ball_subset_closedBall hz, rfl⟩
  have hb3 : Metric.closedBall zw (r x) ⊆ Metric.ball (c x x) (3 * r x) := by
    intro z hz
    rw [Metric.mem_ball]
    linarith [dist_triangle z zw (c x x), Metric.mem_closedBall.1 hz, hr x]
  have hb2 : Metric.closedBall zw (r x) ⊆ Metric.closedBall (c x x) (2 * r x) := by
    intro z hz
    rw [Metric.mem_closedBall]
    linarith [dist_triangle z zw (c x x), Metric.mem_closedBall.1 hz]
  have hzx : (L.chart (ξ j) ∘ (c x).symm) zw = L.chart (ξ j) w := by
    simp only [Function.comp_apply, hzw, (c x).left_inv hwO.1]
  have hlt : riemannianEDistOf (I := 𝓘(ℝ, E))
      ((X (L.subsequence (ξ j))).data.S.base.metric (t (L.subsequence (ξ j))))
      ((L.chart (ξ j) ∘ (c x).symm) zw) p < ENNReal.ofReal (Real.sqrt (μx x / 2) * r x) := by
    rw [hzx]
    refine lt_of_le_of_lt hp ((ENNReal.ofReal_lt_ofReal_iff (hpos x)).2 ?_)
    linarith [hρle x hxT, hpos x]
  obtain ⟨z, hz, hzp⟩ := RicciFlow.Geometry.chartBallCapture'.{u} E n
    (X (L.subsequence (ξ j))).data.M
    ((X (L.subsequence (ξ j))).data.S.base.metric (t (L.subsequence (ξ j))))
    (L.chart (ξ j) ∘ (c x).symm) (Metric.ball (c x x) (3 * r x)) zw (r x) (μx x / 2)
    hdim.symm Metric.isOpen_ball hΦ (half_pos (hμx x)) hb3 (fun z hz => hjL z (hb2 hz)) p hlt
  have hz4 : z ∈ Metric.closedBall (c x x) (4 * r x) :=
    Metric.closedBall_subset_closedBall (by linarith [hr x]) (hb2 hz)
  exact ⟨(c x).symm z, hrS x hxS ⟨z, hz4, rfl⟩, hzp⟩

/-! ## The proof -/

/-- **Child (B2-Shi), proved.** See the module docstring. -/
theorem weakBckwdsDevFinalSliceShi : WeakBckwdsDevFinalSliceShiStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L ξ hξ V hVo hcl hslab hdrift K hKV hK θ hθ p
  have hn0 : 0 < n := by omega
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨R, hR, hcap⟩ := L.eventually_closedBall_subset_image hdim hn0 hξ hVo hK hKV
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ,
      ρ = R / (2 * Real.exp (2 * (Module.finrank ℝ E : ℝ) ^ 2 * 2)) := ⟨_, rfl⟩
  have hρ : 0 < ρ := hρdef ▸ by positivity
  refine ⟨localInteriorShiConst (Module.finrank ℝ E) p 2 ρ θ, ?_⟩
  have hσ : Tendsto (fun j => L.subsequence (ξ j)) atTop atTop :=
    (L.strictMono.comp hξ).tendsto_atTop
  have hslabreg : ∀ᶠ j in atTop, Icc (t (L.subsequence (ξ j)))
      (X (L.subsequence (ξ j))).time ⊆ (X (L.subsequence (ξ j))).domain.regular :=
    (hσ.eventually (hrows.eventually_slice ht)).mono fun j hj =>
      (Icc_subset_Icc_left hj.1).trans (hrows.regular _)
  filter_upwards [hcap, hslab 1 one_pos, hslabreg] with j hcapj hsj hregj w hw s hs
  have hT1 : 1 ≤ (X (L.subsequence (ξ j))).time - t (L.subsequence (ξ j)) :=
    (ht (L.subsequence (ξ j))).1
  have hT2 : (X (L.subsequence (ξ j))).time - t (L.subsequence (ξ j)) ≤ 2 :=
    (ht (L.subsequence (ξ j))).2
  -- `|Rm| ≤ 2` on the slice ball over the slab
  have hcurv : ∀ q ∈ riemannianClosedBallOf
      ((X (L.subsequence (ξ j))).data.S.base.metric (t (L.subsequence (ξ j))))
      (L.chart (ξ j) w) R, ∀ r ∈ Icc (t (L.subsequence (ξ j))) (X (L.subsequence (ξ j))).time,
      weakBckwdsDevRmNorm (X (L.subsequence (ξ j))) r q ≤ 2 := by
    intro q hq r hr
    obtain ⟨w', hw', rfl⟩ := hcapj w hw hq
    have h1 : weakBckwdsDevRmNorm (X (L.subsequence (ξ j))) r (L.chart (ξ j) w') ≤ 1 :=
      (hsj w' (subset_closure hw')).2 r hr
    linarith
  -- the forward ball control
  have hball := closedRowBallForward (by norm_num : (0 : ℝ) < 2) hR (X (L.subsequence (ξ j)))
    (t (L.subsequence (ξ j))) (X (L.subsequence (ξ j))).time (by linarith) (by linarith) hregj
    (L.chart (ξ j) w) hcurv
  -- a regular window around the slab
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.isOpen_iff.1 (X (L.subsequence (ξ j))).domain.regular_isOpen
    (t (L.subsequence (ξ j))) (hregj ⟨le_rfl, by linarith⟩)
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.isOpen_iff.1 (X (L.subsequence (ξ j))).domain.regular_isOpen
    (X (L.subsequence (ξ j))).time (hregj ⟨by linarith, le_rfl⟩)
  obtain ⟨e, hedef⟩ : ∃ e : ℝ, e = min δ₁ δ₂ / 2 := ⟨_, rfl⟩
  have he0 : 0 < e := hedef ▸ by positivity
  have he1 : e < δ₁ := by have := min_le_left δ₁ δ₂; linarith
  have he2 : e < δ₂ := by have := min_le_right δ₁ δ₂; linarith
  have hIcc : Icc (t (L.subsequence (ξ j)) - e) ((X (L.subsequence (ξ j))).time + e) ⊆
      (X (L.subsequence (ξ j))).domain.regular := by
    intro r' hr'
    rcases lt_or_ge r' (t (L.subsequence (ξ j))) with h1 | h1
    · exact hb₁ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr'.1])
    rcases le_or_gt r' (X (L.subsequence (ξ j))).time with h2 | h2
    · exact hregj ⟨h1, h2⟩
    · exact hb₂ (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hr'.2])
  have hcn : ∀ (r' : ℝ) (q : (X (L.subsequence (ξ j))).data.M),
      weakBckwdsDevRmNorm (X (L.subsequence (ξ j))) r' q =
        RicciFlow.Pseudolocality.curvatureNorm
          ((X (L.subsequence (ξ j))).data.S.base.metric r') q := by
    intro r' q
    simp only [weakBckwdsDevRmNorm, RicciFlow.Pseudolocality.curvatureNorm,
      SolutionFamily.rm04, metricRm04_apply]
  -- Shi on `[s - θ, s]`
  refine localInteriorShi 𝓘(ℝ, E) (X (L.subsequence (ξ j))).data.M
    (X (L.subsequence (ξ j))).data.S (X (L.subsequence (ξ j))).data.isSolution
    (a := t (L.subsequence (ξ j)) - e) (b := (X (L.subsequence (ξ j))).time + e) (t₀ := s)
    (T := θ) (by norm_num : (0 : ℝ) < 2) hρ hθ (by linarith [hs.1]) (by linarith [hs.2])
    (hIcc.trans (X (L.subsequence (ξ j))).domain.regular_subset)
    (fun q hq => hIcc (Ioo_subset_Icc_self hq)) (L.chart (ξ j) w) ?_ ?_ p s
    ⟨by linarith, le_rfl⟩ (L.chart (ξ j) w) ?_
  · exact (isClosed_le (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist _ _)
      continuous_const).isCompact
  · intro r' hr' q hq
    rw [← hcn]
    have hq' : q ∈ riemannianClosedBallOf
        ((X (L.subsequence (ξ j))).data.S.base.metric (s - θ)) (L.chart (ξ j) w)
        (R / (2 * Real.exp (2 * (Module.finrank ℝ E : ℝ) ^ 2 * 2))) := by
      rw [← hρdef]
      exact hq
    exact hcurv q (hball (s - θ) ⟨by linarith [hs.1], by linarith [hs.2]⟩ hq') r'
      ⟨by linarith [hs.1, hr'.1], by linarith [hs.2, hr'.2]⟩
  · rw [riemannianEDistOf_self]
    exact zero_le

end RicciFlow.Bamler.Structure
