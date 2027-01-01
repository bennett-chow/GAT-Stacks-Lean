/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreA2C1Proof
import RicciFlow.Bamler.Structure.ChartCoresAssembly
import RicciFlow.Bamler.Structure.ConeLimitRadialWindowBounds
import RicciFlow.Bamler.Structure.CentredForwardShiLeavesProof
import RicciFlow.Bamler.Structure.SplittingLinearActionHeat

/-! # The jet bounds of the centred coordinates (A2a and C1a)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7124–7129 and 7147; `Lem_splitting_map_HE_control_beyond`, line 6454). The two
jet-bound children of `CentredFlatCoreA2C1Proof.lean` are closed here.

* The **smoothness** clauses are proved outright: the coordinates are smooth on the band
  (`[zᵢ - δᵢ⁻¹, zᵢ + 1] ⊇ [zᵢ - 100, zᵢ + 1]`) and the charts are smooth on `U i`, which
  eventually contains every compact set.
* The **bounds** come from the proved parabolic interior chart core
  `parabolicInteriorChartBound` (Euclidean interior estimates after pulling back by the
  charts), fed with:
  - the chart metric family on a window, eventually uniformly smooth on
    `(-η, η) × B(0, ρ) × ℝ⁴ × ℝ⁴` and uniformly elliptic, directly from
    `FlatWindowConverges` on `[-1/8, 1/8]` (bilinear rescaling of the unit balls, as in
    `SplitStaticLimit.chartMetric_window`; no Shi estimate is needed since the window
    convergence is joint in time) — `flatWindow_chartMetric_window`, proved;
  - the heat equation of the centred coordinates (a pole shift and a constant matrix);
  - the local `L²` bound of the coordinates on chart images, the one analytic child
    `CentredChartImageL2BoundStatement` (`Lem_splitting_map_HE_control_beyond`).

The interior estimate core is symmetric in time, so the top slice `zᵢ - 1/16` of the past
window is not interior to `[-1/8, -1/16]`. A2a therefore uses the existing sibling node
`ForwardFlatChartsStatement` (pseudolocality, TeX line 7147; child B of
`CentredFlatCoreSplitProof.lean`), which extends the flat convergence to `[-1/8, 1/8]` for
the same charts; the slice is then the centre of the window `(-3/32, -1/32)`.

No all-`Δ`, `hCharts`, Prop 17.3, Cor 17.2, Nash-transfer or kernel-continuity input is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open RicciFlow.Analysis.Heat.ParabolicInterior
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-! ## Generic glue -/

section Heat
variable {E' H M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A pole shift and a constant matrix preserve smoothness and the heat equation on `J`. -/
theorem centredLinearAction_smooth_heat (g : ℝ → SmoothRiemannianMetric I M)
    (J : Set ℝ) {k : ℕ} (y : Fin k → ℝ → M → ℝ) (B : Matrix (Fin k) (Fin k) ℝ) (t₀ : ℝ)
    (q : M)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i)) (J ×ˢ univ))
    (hheat : ∀ i t, t ∈ J → ∀ x,
      HasDerivWithinAt (fun s => y i s x) (sliceLaplacian g t (y i t) x) J t) :
    (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (splittingLinearAction B (poleShiftedCoordinates y t₀ q) i))
      (J ×ˢ univ)) ∧
    (∀ i t, t ∈ J → ∀ x,
      HasDerivWithinAt (fun s => splittingLinearAction B (poleShiftedCoordinates y t₀ q) i s x)
        (sliceLaplacian g t (splittingLinearAction B (poleShiftedCoordinates y t₀ q) i t) x)
        J t) := by
  apply splittingLinearAction_smooth_heatWithin g J k _ B
  · intro i
    exact (hy i).sub contMDiffOn_const
  · intro i t ht x
    have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ (y i t) :=
      (hy i).comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun z => ⟨ht, mem_univ z⟩)
    have h := (hheat i t ht x).sub_const (y i t₀ q)
    apply h.congr_deriv
    exact (DifferentialGeometry.Geometry.Operator.laplacian_sub_const _ (g t) (y i t₀ q)
      (fun _ => hs.mdifferentiableAt (by simp)) x).symm

end Heat

/-- The band of a `(δ, 1)`-splitting map with `δ ≤ 1/100` starts at least `100` before `T`. -/
theorem splittingStart_le_sub_hundred {T δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1 / 100) :
    splittingStart T δ 1 ≤ T - 100 := by
  have h : 100 ≤ δ⁻¹ := by
    rw [← one_div, le_div_iff₀ h0]
    linarith
  simp only [splittingStart, one_pow, mul_one]
  linarith

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The chart metric family at the base time `S + c` is the row metric coordinate at the base
time `S`, translated by `c` in time. -/
theorem chartMetricFamily_eq_rowMetricCoord_shift (X : ClosedUnitRicciSource.{u} E)
    (S c : ℝ) (χ : E4 → X.data.M) (q : ℝ × E4 × E4 × E4) :
    chartMetricFamily X.data.S.base.metric (S + c) χ q =
      rowMetricCoord X.data.S.base.metric S χ (OpenPartialHomeomorph.refl E4)
        (q + ((c, 0, 0, 0) : ℝ × E4 × E4 × E4)) := by
  obtain ⟨σ, z, v, w⟩ := q
  have hq : ((σ, z, v, w) : ℝ × E4 × E4 × E4) + (c, 0, 0, 0) = (σ + c, z, v, w) := by simp
  have ht : S + c + σ = S + (σ + c) := by ring
  rw [hq]
  simp only [chartMetricFamily, rowMetricCoord, ht]
  rfl

section Window
variable {X : ℕ → ClosedUnitRicciSource.{u} E} {S : ℕ → ℝ} {p : ∀ i, (X i).data.M}
  {U : ℕ → Set E4} {χ : ∀ i, E4 → (X i).data.M}

/-- **The chart metric hypotheses of the interior core, from flat window convergence.** If
the pulled-back metrics converge to the Euclidean one jointly on `[a, b]`, then on every
window `(c - η, c + η) ⊆ [a, b] ∩ [-1, 1]` the chart metric family based at `S i + c` is
eventually smooth on `(-η, η) × B(0, ρ) × ℝ⁴ × ℝ⁴` with eventual bounds for every
derivative on compacta (rescaling the vector slots into the unit balls), and eventually
uniformly elliptic on compacta of `(-η, η) × B(0, ρ)` (with constant `1/2`). -/
theorem flatWindow_chartMetric_window
    (hreg : ∀ i, Icc (S i - 1) (S i + 1) ⊆ (X i).domain.regular)
    (hch : CentredChartsRegular X p U χ) {a b c η ρ : ℝ}
    (hflat : FlatWindowConverges X S χ a b)
    (ha : a ≤ c - η) (hb : c + η ≤ b) (h1 : -1 ≤ c - η) (h1' : c + η ≤ 1) :
    EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ (Metric.ball (0 : E4) ρ ×ˢ univ))
        (fun i => chartMetricFamily (X i).data.S.base.metric (S i + c) (χ i)) ∧
      ∀ Q, IsCompact Q → Q ⊆ Ioo (-η) η ×ˢ Metric.ball (0 : E4) ρ → ∃ lam : ℝ, 0 < lam ∧
        ∀ᶠ i in atTop, ∀ q ∈ Q, ∀ v, lam * ‖v‖ ^ 2 ≤
          chartMetricFamily (X i).data.S.base.metric (S i + c) (χ i) (q.1, q.2, v, v) := by
  set v₀ : ℝ × E4 × E4 × E4 := (c, 0, 0, 0) with hv₀
  let G : ℕ → ℝ × E4 × E4 × E4 → ℝ := fun i =>
    rowMetricCoord (X i).data.S.base.metric (S i) (χ i) (OpenPartialHomeomorph.refl E4)
  let F : ℕ → ℝ × E4 × E4 × E4 → ℝ := fun i q => G i (q + v₀)
  let F₀ : ℝ × E4 × E4 × E4 → ℝ := fun q => inner ℝ q.2.2.1 q.2.2.2
  have hFeq' : ∀ i q, chartMetricFamily (X i).data.S.base.metric (S i + c) (χ i) q = F i q :=
    fun i q => chartMetricFamily_eq_rowMetricCoord_shift (X i) (S i) c (χ i) q
  have hFeq : (fun i => chartMetricFamily (X i).data.S.base.metric (S i + c) (χ i)) = F := by
    funext i q
    exact hFeq' i q
  have hF₀v : ∀ q, F₀ (q + v₀) = F₀ q := fun q => by simp [F₀, hv₀]
  -- the joint convergence, translated in time
  have hconv : ∀ K : Set E4, IsCompact K → ∀ m : ℕ, MapCPConvergenceOn
      (Ioo (-η) η ×ˢ (K ×ˢ (Metric.closedBall (0 : E4) 1 ×ˢ Metric.closedBall (0 : E4) 1)))
      m F F₀ := by
    intro K hK m ε hε
    obtain ⟨k0, hk0⟩ := hflat K hK m ε hε
    refine ⟨k0, fun k hk r hr x hx => ?_⟩
    have hfun : (fun y => F k y - F₀ y) = fun y => G k (y + v₀) - F₀ (y + v₀) := by
      funext y
      simp only [F, hF₀v]
    have key : iteratedFDeriv ℝ r (fun y => G k (y + v₀) - F₀ (y + v₀)) x =
        iteratedFDeriv ℝ r (fun w => G k w - F₀ w) (x + v₀) :=
      iteratedFDeriv_comp_add_right (f := fun w => G k w - F₀ w) r v₀ x
    have hmem : x + v₀ ∈ Icc a b ×ˢ
        (K ×ˢ (Metric.closedBall (0 : E4) 1 ×ˢ Metric.closedBall (0 : E4) 1)) := by
      have hx1 := hx.1
      have hx2 := hx.2
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [hv₀, Prod.fst_add]
        linarith [hx1.1]
      · simp only [hv₀, Prod.fst_add]
        linarith [hx1.2]
      · simpa [hv₀] using hx2
    have h := hk0 k hk r hr (x + v₀) hmem
    unfold mapDerivNorm at h ⊢
    rw [hfun, key]
    exact h
  let O : Set (ℝ × E4 × E4 × E4) := Ioo (-η) η ×ˢ (Metric.ball (0 : E4) ρ ×ˢ univ)
  have hO : IsOpen O := isOpen_Ioo.prod (Metric.isOpen_ball.prod isOpen_univ)
  have hFs : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (F i) O := by
    filter_upwards [hch.2.1 _ (isCompact_closedBall (0 : E4) ρ)] with i hi
    intro q hq
    have hqU : q.2.1 ∈ U i := hi (Metric.ball_subset_closedBall hq.2.1)
    have he : (q + v₀).2.1 = q.2.1 := by simp [hv₀]
    have hΦ : ContMDiffAt (𝓡 4) 𝓘(ℝ, E)
        ∞ (χ i ∘ (OpenPartialHomeomorph.refl E4).symm) (q + v₀).2.1 := by
      rw [he]
      exact (hch.2.2 i).1.contMDiffAt ((hch.1 i).1.mem_nhds hqU)
    have ht : (q + v₀).1 ∈ Ioo (-1 : ℝ) 1 := by
      simp only [hv₀, Prod.fst_add]
      exact ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
    have hG := (X i).rowMetricCoord_contDiffAt (hreg i) (χ i)
      (OpenPartialHomeomorph.refl E4) ht hΦ
    exact (hG.comp q ((contDiff_id.add (contDiff_const (c := v₀))).contDiffAt)).contDiffWithinAt
  have hF₀ : ContDiffOn ℝ ∞ F₀ O :=
    ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).inner ℝ
      (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).contDiffOn
  refine ⟨?_, fun Q hQ hQO => ?_⟩
  · rw [hFeq]
    refine ⟨hFs, fun Q hQ hQO m => ?_⟩
    -- derivative bounds: rescale the vector slots into the unit balls
    obtain ⟨Cq, hCq⟩ := hQ.exists_bound_of_continuousOn continuous_norm.continuousOn
    let R : ℝ := |Cq| + 1
    have hR1 : 1 ≤ R := le_add_of_nonneg_left (abs_nonneg _)
    have hR : 0 < R := zero_lt_one.trans_le hR1
    let Λ : (ℝ × E4 × E4 × E4) →L[ℝ] (ℝ × E4 × E4 × E4) :=
      (ContinuousLinearMap.fst ℝ ℝ (E4 × E4 × E4)).prod
        (((ContinuousLinearMap.fst ℝ E4 (E4 × E4)).comp
            (ContinuousLinearMap.snd ℝ ℝ (E4 × E4 × E4))).prod
          (R⁻¹ • ((ContinuousLinearMap.snd ℝ E4 (E4 × E4)).comp
            (ContinuousLinearMap.snd ℝ ℝ (E4 × E4 × E4)))))
    have hΛq (q : ℝ × E4 × E4 × E4) : Λ q = (q.1, q.2.1, R⁻¹ • q.2.2) := rfl
    have hRinv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
    have hΛ : ‖Λ‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => ?_
      rw [hΛq, one_mul]
      refine norm_prod_le_iff.mpr ⟨norm_fst_le q, norm_prod_le_iff.mpr
        ⟨(norm_fst_le q.2).trans (norm_snd_le q), ?_⟩⟩
      change ‖R⁻¹ • q.2.2‖ ≤ ‖q‖
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR]
      exact (mul_le_of_le_one_left (norm_nonneg _) hRinv).trans
        ((norm_snd_le q.2).trans (norm_snd_le q))
    have hRR : R * R * (R⁻¹ * R⁻¹) = 1 := by field_simp
    have hhom (i : ℕ) : F i = fun q => (R * R) • F i (Λ q) := by
      funext q
      obtain ⟨σ, z, v, w⟩ := q
      rw [← hFeq' i, ← hFeq' i]
      change chartMetricFamily _ _ _ (σ, z, v, w) =
        (R * R) * chartMetricFamily _ _ _ (σ, z, R⁻¹ • v, R⁻¹ • w)
      rw [chartMetricFamily_smul, ← mul_assoc, hRR, one_mul]
    have hΛO : ∀ q ∈ O, Λ q ∈ O := fun q hq => ⟨hq.1, hq.2.1, mem_univ _⟩
    let K : Set E4 := (fun q : ℝ × E4 × E4 × E4 => q.2.1) '' Q
    have hK : IsCompact K := hQ.image (continuous_fst.comp continuous_snd)
    have hQ' : IsCompact (Λ '' Q) := hQ.image Λ.continuous
    have hQ'O : Λ '' Q ⊆ O := by
      rintro _ ⟨q, hq, rfl⟩
      exact hΛO q (hQO hq)
    have hQ'S : Λ '' Q ⊆
        Ioo (-η) η ×ˢ (K ×ˢ (Metric.closedBall (0 : E4) 1 ×ˢ Metric.closedBall (0 : E4) 1)) := by
      rintro _ ⟨q, hq, rfl⟩
      have hqO := hQO hq
      have hqR : ‖q‖ ≤ R := by
        have h := hCq q hq
        rw [norm_norm] at h
        exact h.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
      have hv : ‖R⁻¹ • q.2.2.1‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR, inv_mul_le_iff₀ hR, mul_one]
        exact (norm_fst_le q.2.2).trans ((norm_snd_le q.2).trans ((norm_snd_le q).trans hqR))
      have hw : ‖R⁻¹ • q.2.2.2‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR, inv_mul_le_iff₀ hR, mul_one]
        exact (norm_snd_le q.2.2).trans ((norm_snd_le q.2).trans ((norm_snd_le q).trans hqR))
      rw [hΛq]
      exact ⟨hqO.1, ⟨q, hq, rfl⟩, mem_closedBall_zero_iff.mpr hv, mem_closedBall_zero_iff.mpr hw⟩
    obtain ⟨C, hC⟩ := exists_eventually_norm_iteratedFDeriv_le_of_mapCP hO hQ' hQ'O hFs hF₀
      ((hconv K hK m).mono_set hQ'S)
    refine ⟨R * R * C, ?_⟩
    filter_upwards [hFs, hC] with i hi hiC q hq
    have hqO := hQO hq
    have hcomp : ContDiffAt ℝ ∞ (fun x => F i (Λ x)) q :=
      ((hi.comp Λ.contDiff.contDiffOn hΛO) q hqO).contDiffAt (hO.mem_nhds hqO)
    have h1 : iteratedFDeriv ℝ m (F i) q =
        (R * R) • iteratedFDeriv ℝ m (fun x => F i (Λ x)) q := by
      conv_lhs => rw [hhom i]
      exact iteratedFDeriv_const_smul_apply' (f := fun x => F i (Λ x))
        (hcomp.of_le (by exact_mod_cast le_top))
    have h2 := norm_iteratedFDeriv_comp_clm_le hO hi Λ hΛ (hΛO q hqO) m
    have h3 := hiC (Λ q) ⟨q, hq, rfl⟩
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hR hR)]
    exact mul_le_mul_of_nonneg_left (h2.trans h3) (mul_pos hR hR).le
  · -- ellipticity: `C⁰` convergence to the Euclidean inner product on unit vectors
    let K : Set E4 := Prod.snd '' Q
    have hK : IsCompact K := hQ.image continuous_snd
    obtain ⟨k0, hk0⟩ := hconv K hK 0 (1 / 2) (by norm_num)
    refine ⟨1 / 2, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop k0] with i hi q hq v
    have hqO := hQO hq
    have hunit : ∀ w : E4, ‖w‖ = 1 → 1 / 2 ≤
        chartMetricFamily (X i).data.S.base.metric (S i + c) (χ i) (q.1, q.2, w, w) := by
      intro w hw
      have hmem : ((q.1, q.2, w, w) : ℝ × E4 × E4 × E4) ∈ Ioo (-η) η ×ˢ
          (K ×ˢ (Metric.closedBall (0 : E4) 1 ×ˢ Metric.closedBall (0 : E4) 1)) :=
        ⟨hqO.1, ⟨q, hq, rfl⟩, mem_closedBall_zero_iff.mpr hw.le,
          mem_closedBall_zero_iff.mpr hw.le⟩
      have hd := hk0 i hi 0 le_rfl _ hmem
      rw [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hd
      have hinner : F₀ (q.1, q.2, w, w) = 1 := by
        simp only [F₀]
        rw [real_inner_self_eq_norm_sq, hw]
        norm_num
      have h3 := neg_abs_le (F i (q.1, q.2, w, w) - F₀ (q.1, q.2, w, w))
      rw [hFeq' i]
      linarith
    by_cases hv : v = 0
    · subst hv
      have h0 := chartMetricFamily_smul (X i).data.S.base.metric (S i + c) (χ i) q.1 q.2 0 0 0 0
      rw [smul_zero, zero_mul, zero_mul] at h0
      rw [h0, norm_zero]
      norm_num
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have h1 := hunit _ hu
      rw [chartMetricFamily_smul] at h1
      calc 1 / 2 * ‖v‖ ^ 2
          ≤ ‖v‖⁻¹ * ‖v‖⁻¹ * chartMetricFamily (X i).data.S.base.metric (S i + c) (χ i)
              (q.1, q.2, v, v) * ‖v‖ ^ 2 := by
            gcongr
        _ = _ := by field_simp

end Window

/-! ## The analytic child -/

/-- **Child: local `L²` bounds of the coordinates on chart images**
(`Lem_splitting_map_HE_control_beyond`, TeX line 6454; `HKCorPnbhdinPstar`). Same row
hypotheses and charts as `CentredForwardJointJetBoundsStatement` (flat convergence on the
two-sided window `[-1/8, 1/8]`). For every radius `ρ`, the squares of the coordinates
`Y = B (y - y(pᵢ, zᵢ))` at the times `zᵢ + σ`, `σ ∈ [-1/8, 1/8]`, have eventually bounded
integrals over the chart images `χᵢ(B̄(0, ρ))` with respect to the time-`(zᵢ + σ)` volume.

*Why true.* (Units `r = 1`.) `Lem_splitting_map_HE_control_beyond` applies to `Y` (heat
equation on `[zᵢ - δᵢ⁻¹, zᵢ + 1]`, strong `(2, δᵢ, 1)`-splitting at `(pᵢ, zᵢ)` on the band,
`N_{pᵢ, zᵢ}(δᵢ⁻¹) ≥ -A`, and `δᵢ → 0`): for fixed `ζ` and `i` large, `|Y| ≤ C(A) r'` on
`P*(pᵢ, zᵢ; r')` for `r' ∈ [ζ, ζ⁻¹]`. The window convergence at `σ = 0` makes the
time-`zᵢ` distance from `pᵢ = χᵢ 0` to `χᵢ x` at most `2 |x| + 1` eventually, so
`χᵢ(B̄(0, ρ)) × [zᵢ - 1/8, zᵢ + 1/8]` lies in the parabolic neighbourhood
`P(pᵢ, zᵢ; 2ρ + 1, -1/8, 1/8)`, hence (`HKCorPnbhdinPstar`, with the entropy bound) in
`P*(pᵢ, zᵢ; C'(A, ρ))`; so `|Y| ≤ C(A, ρ)` there. The pulled-back metrics are eventually
`≤ 2 δ` on `[-1/8, 1/8] × B̄(0, ρ)`, and `χᵢ` is injective there, so the volume of
`χᵢ(B̄(0, ρ))` is at most `4 |B̄(0, ρ)|` at each of those times (area formula).

*Strictly smaller.* A zeroth-order integral bound only; no derivative is bounded. -/
def CentredChartImageL2BoundStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ),
  (∀ i, 0 < δ i) → Tendsto δ atTop (𝓝 0) → (∀ i, δ i ≤ 1 / 100) →
  Tendsto D atTop atTop → (∀ i, (B i).det ≠ 0) →
  (∀ i, Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 100) ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ splittingStart (z i).time (δ i) 1) →
  (∀ i, (z i).time + 100 ≤ (X i).time) →
  (∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
    (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1) ×ˢ univ)) →
  (∀ i j, ∀ s ∈ Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1), ∀ x,
    HasDerivWithinAt (fun s => y i j s x)
      (sliceLaplacian (X i).data.S.base.metric s (y i j s) x)
      (Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 1)) s) →
  (∀ i, -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
    (splittingStart (z i).time (δ i) 1) (z i).time (p i)) →
  (∀ i, ENNReal.ofReal 1 ≤ curvatureRadius (X i).data.S (p i) (z i).time) →
  (∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel (z i).time (δ i) 1 (p i)
    (splittingLinearAction (B i) (poleShiftedCoordinates (y i) (z i).time (p i)))) →
  (∀ i, IsScaleNormalizedAlmostStatic (X i).data.S (X i).kernel (z i).time (δ i) 1 (p i)) →
  (∀ i, IntrinsicFiberFloorAt (X i) (e i) (y i) (w i) (T₀ i) (L i) (z i) (p i) (D i)) →
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (U : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X (φ i)).data.M),
  CentredChartsRegular (fun i => X (φ i)) (fun i => p (φ i)) U χ →
  FlatWindowConverges (fun i => X (φ i)) (fun i => (z (φ i)).time) χ (-1 / 8) (1 / 8) →
    ∀ (ρ : ℝ) (j : Fin 2), ∃ C : ℝ, ∀ᶠ i in atTop, ∀ σ ∈ Icc (-1 / 8 : ℝ) (1 / 8),
      ∫⁻ x in χ i '' Metric.closedBall 0 ρ,
        ENNReal.ofReal (centredCoords B y (fun i => (z i).time) p φ i j
          ((z (φ i)).time + σ) x ^ 2)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) (X (φ i)).data.M
          ((X (φ i)).data.S.base.metric ((z (φ i)).time + σ)) ≤ ENNReal.ofReal C

/-! ## The window estimate -/

/-- The centred coordinates on the window `T + c + σ`, read in the charts. -/
def centredWindowCoord {X : ℕ → ClosedUnitRicciSource.{u} E}
    (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (T : ℕ → ℝ)
    (p : ∀ i, (X i).data.M) (φ : ℕ → ℕ) (χ : ∀ i, E4 → (X (φ i)).data.M) (c : ℝ) (i : ℕ)
    (j : Fin 2) (q : ℝ × E4) : ℝ :=
  centredCoords B y T p φ i j (T (φ i) + c + q.1) (χ i q.2)

section Coords
variable {X : ℕ → ClosedUnitRicciSource.{u} E} {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ}
  {T t₀ : ℕ → ℝ} {p : ∀ i, (X i).data.M} {B : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {φ : ℕ → ℕ}
  {U : ℕ → Set E4} {χ : ∀ i, E4 → (X (φ i)).data.M}

/-- The centred coordinates of one row are smooth on the band and solve the heat equation
there. -/
theorem centredCoords_smooth_heat
    (hy : ∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
      (Icc (t₀ i) (T i + 1) ×ˢ univ))
    (hheat : ∀ i j, ∀ s ∈ Icc (t₀ i) (T i + 1), ∀ x,
      HasDerivWithinAt (fun s => y i j s x)
        (sliceLaplacian (X i).data.S.base.metric s (y i j s) x) (Icc (t₀ i) (T i + 1)) s)
    (i : ℕ) (j : Fin 2) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry (centredCoords B y T p φ i j))
        (Icc (t₀ (φ i)) (T (φ i) + 1) ×ˢ univ) ∧
      ∀ s ∈ Icc (t₀ (φ i)) (T (φ i) + 1), ∀ x,
        HasDerivWithinAt (fun s => centredCoords B y T p φ i j s x)
          (sliceLaplacian (X (φ i)).data.S.base.metric s (centredCoords B y T p φ i j s) x)
          (Icc (t₀ (φ i)) (T (φ i) + 1)) s := by
  obtain ⟨hs, hh⟩ := centredLinearAction_smooth_heat (X (φ i)).data.S.base.metric
    (Icc (t₀ (φ i)) (T (φ i) + 1)) (y (φ i)) (B (φ i)) (T (φ i)) (p (φ i)) (hy (φ i))
    (fun k t ht x => hheat (φ i) k t ht x)
  exact ⟨hs j, fun s hs' x => hh j s hs' x⟩

/-- **Smoothness at the past slice** (proved): the chart coordinates at `T - 1/16` are
eventually smooth on every ball. -/
theorem pastChartCoord_eventually_contDiffOn (hT : ∀ i, t₀ i ≤ T i - 100)
    (hy : ∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
      (Icc (t₀ i) (T i + 1) ×ˢ univ))
    (hheat : ∀ i j, ∀ s ∈ Icc (t₀ i) (T i + 1), ∀ x,
      HasDerivWithinAt (fun s => y i j s x)
        (sliceLaplacian (X i).data.S.base.metric s (y i j s) x) (Icc (t₀ i) (T i + 1)) s)
    (hch : CentredChartsRegular (fun i => X (φ i)) (fun i => p (φ i)) U χ)
    (j : Fin 2) (ρ : ℝ) :
    ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (pastChartCoord B y T p φ χ i j) (Metric.ball 0 ρ) := by
  filter_upwards [hch.2.1 _ (isCompact_closedBall (0 : E4) ρ)] with i hi
  have hs := (centredCoords_smooth_heat (B := B) (p := p) (φ := φ) hy hheat i j).1
  have hg : ContMDiffOn 𝓘(ℝ, E4) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun x => (T (φ i) - 1 / 16, χ i x)) (U i) :=
    contMDiffOn_const.prodMk (hch.2.2 i).1
  have hc := hs.comp hg (fun x _ => ⟨⟨by linarith [hT (φ i)], by linarith⟩, mem_univ _⟩)
  exact (hc.mono (Metric.ball_subset_closedBall.trans hi)).contDiffOn

/-- **Joint smoothness on the two-sided window** (proved): the chart coordinates as
functions of `(σ, x)` are eventually smooth on `(-1/9, 1/9) × B(0, ρ)`. -/
theorem forwardChartCoord_eventually_contDiffOn (hT : ∀ i, t₀ i ≤ T i - 100)
    (hy : ∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
      (Icc (t₀ i) (T i + 1) ×ˢ univ))
    (hheat : ∀ i j, ∀ s ∈ Icc (t₀ i) (T i + 1), ∀ x,
      HasDerivWithinAt (fun s => y i j s x)
        (sliceLaplacian (X i).data.S.base.metric s (y i j s) x) (Icc (t₀ i) (T i + 1)) s)
    (hch : CentredChartsRegular (fun i => X (φ i)) (fun i => p (φ i)) U χ)
    (j : Fin 2) (ρ : ℝ) :
    ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (forwardChartCoord B y T p φ χ i j)
      (Ioo (-1 / 9 : ℝ) (1 / 9) ×ˢ Metric.ball 0 ρ) := by
  filter_upwards [hch.2.1 _ (isCompact_closedBall (0 : E4) ρ)] with i hi
  have hs := (centredCoords_smooth_heat (B := B) (p := p) (φ := φ) hy hheat i j).1
  have hχ : ContMDiffOn 𝓘(ℝ, ℝ × E4) 𝓘(ℝ, E) ∞ (fun q : ℝ × E4 => χ i q.2)
      (Ioo (-1 / 9 : ℝ) (1 / 9) ×ˢ U i) :=
    (hch.2.2 i).1.comp contDiff_snd.contMDiff.contMDiffOn (fun q hq => hq.2)
  have hg : ContMDiffOn 𝓘(ℝ, ℝ × E4) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × E4 => (T (φ i) + q.1, χ i q.2)) (Ioo (-1 / 9 : ℝ) (1 / 9) ×ˢ U i) :=
    (contDiff_const.add contDiff_fst).contMDiff.contMDiffOn.prodMk hχ
  have hc := hs.comp hg (fun q hq =>
    ⟨⟨by linarith [hT (φ i), hq.1.1], by linarith [hq.1.2]⟩, mem_univ _⟩)
  exact (hc.mono (prod_mono subset_rfl (Metric.ball_subset_closedBall.trans hi))).contDiffOn

/-- **The window estimate.** Under the band, the charts, flat convergence on `[-1/8, 1/8]` and
the local `L²` bounds, the chart coordinates on a window `(c - η, c + η) ⊆ [-1/8, 1/8]` are
eventually uniformly smooth on `(-η, η) × B(0, ρ)` (`parabolicInteriorChartBound`). -/
theorem centredWindowCoord_uniformlySmooth (hdim : Module.finrank ℝ E = 4)
    (hT : ∀ i, t₀ i ≤ T i - 100)
    (hreg : ∀ i, Icc (t₀ i) (T i + 100) ⊆ (X i).domain.regular)
    (hy : ∀ i j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i j))
      (Icc (t₀ i) (T i + 1) ×ˢ univ))
    (hheat : ∀ i j, ∀ s ∈ Icc (t₀ i) (T i + 1), ∀ x,
      HasDerivWithinAt (fun s => y i j s x)
        (sliceLaplacian (X i).data.S.base.metric s (y i j s) x) (Icc (t₀ i) (T i + 1)) s)
    (hch : CentredChartsRegular (fun i => X (φ i)) (fun i => p (φ i)) U χ)
    (hflat : FlatWindowConverges (fun i => X (φ i)) (fun i => T (φ i)) χ (-1 / 8) (1 / 8))
    (j : Fin 2)
    (hL2 : ∀ ρ : ℝ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ σ ∈ Icc (-1 / 8 : ℝ) (1 / 8),
      ∫⁻ x in χ i '' Metric.closedBall 0 ρ,
        ENNReal.ofReal (centredCoords B y T p φ i j (T (φ i) + σ) x ^ 2)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) (X (φ i)).data.M
          ((X (φ i)).data.S.base.metric (T (φ i) + σ)) ≤ ENNReal.ofReal C)
    {c η ρ : ℝ} (hη : 0 < η) (hc1 : -1 / 8 ≤ c - η) (hc2 : c + η ≤ 1 / 8) :
    EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ Metric.ball (0 : E4) ρ)
      (fun i => centredWindowCoord B y T p φ χ c i j) := by
  have hreg' : ∀ i, Icc (T (φ i) - 1) (T (φ i) + 1) ⊆ (X (φ i)).domain.regular :=
    fun i s hs => hreg (φ i) ⟨by linarith [hT (φ i), hs.1], by linarith [hs.2]⟩
  obtain ⟨hmet, hell⟩ := flatWindow_chartMetric_window (X := fun i => X (φ i))
    (S := fun i => T (φ i)) (c := c) (η := η) (ρ := ρ) hreg' hch hflat
    (by linarith) (by linarith) (by linarith) (by linarith)
  refine parabolicInteriorChartBound E (fun i => (X (φ i)).data.M)
    (fun i => (X (φ i)).data.S.base.metric) (fun i => T (φ i) + c) η
    (fun i => centredCoords B y T p φ i j) 4 χ (Metric.ball 0 ρ) hdim.symm Metric.isOpen_ball
    hη ?_ ?_ hmet hell ?_ ?_
  · filter_upwards [hch.2.1 _ (isCompact_closedBall (0 : E4) ρ)] with i hi
    exact (hch.2.2 i).1.mono (Metric.ball_subset_closedBall.trans hi)
  · intro K _ hK
    filter_upwards [hch.2.1 K hK] with i hi
    exact (hch.2.2 i).2.1.mono hi
  · refine Eventually.of_forall fun i => ?_
    obtain ⟨hs, hh⟩ := centredCoords_smooth_heat (B := B) (p := p) (φ := φ) hy hheat i j
    have hsub : Ioo (T (φ i) + c - η) (T (φ i) + c + η) ⊆ Ioo (t₀ (φ i)) (T (φ i) + 1) :=
      fun s hs' => ⟨by linarith [hT (φ i), hs'.1], by linarith [hs'.2]⟩
    refine ⟨hs.mono (prod_mono (hsub.trans Ioo_subset_Icc_self) subset_rfl),
      fun σ hσ x => ?_⟩
    exact (hh σ (Ioo_subset_Icc_self (hsub hσ)) x).hasDerivAt
      (Icc_mem_nhds (hsub hσ).1 (hsub hσ).2)
  · intro K hKU _
    obtain ⟨C, hC⟩ := hL2 ρ
    refine ⟨C, hC.mono fun i hi σ hσ => ?_⟩
    have hσ' : c + σ ∈ Icc (-1 / 8 : ℝ) (1 / 8) :=
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have e : T (φ i) + c + σ = T (φ i) + (c + σ) := by ring
    rw [e]
    exact (lintegral_mono_set (image_mono (hKU.trans Metric.ball_subset_closedBall))).trans
      (hi _ hσ')

end Coords

/-! ## The two jet-bound children -/

/-- **`CentredForwardJointJetBoundsStatement` (C1a) over the `L²` child.** Smoothness is
proved directly; the bounds are the window estimate with `c = 0`, `η = 1/9`. -/
theorem centredForwardJointJetBounds_of_L2 (hL2 : CentredChartImageL2BoundStatement.{u} E) :
    CentredForwardJointJetBoundsStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    φ hφ U χ hreg hflat N j
  have hT : ∀ i, splittingStart (z i).time (δ i) 1 ≤ (z i).time - 100 :=
    fun i => splittingStart_le_sub_hundred (h1 i) (h3 i)
  have hreg100 : ∀ i, Icc (splittingStart (z i).time (δ i) 1) ((z i).time + 100) ⊆
      (X i).domain.regular := h6
  refine ⟨forwardChartCoord_eventually_contDiffOn (T := fun i => (z i).time) hT h9 h10 hreg j
    (N + 2), fun k => ?_⟩
  have hL2' := hL2 hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 φ hφ U χ hreg hflat
  have hU := centredWindowCoord_uniformlySmooth (T := fun i => (z i).time) (c := 0)
    (η := 1 / 9) (ρ := N + 2) hdim hT hreg100 h9 h10 hreg hflat j (fun ρ => hL2' ρ j)
    (by norm_num) (by norm_num) (by norm_num)
  have hQ : Icc (-1 / 10 : ℝ) (1 / 10) ×ˢ Metric.closedBall (0 : E4) (N + 1) ⊆
      Ioo (-1 / 9 : ℝ) (1 / 9) ×ˢ Metric.ball (0 : E4) (N + 2) := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    refine ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
    rw [mem_ball_zero_iff]
    have := mem_closedBall_zero_iff.mp hx
    linarith
  have hQ' : Icc (-1 / 10 : ℝ) (1 / 10) ×ˢ Metric.closedBall (0 : E4) (N + 1) ⊆
      Ioo (-(1 / 9) : ℝ) (1 / 9) ×ˢ Metric.ball (0 : E4) (N + 2) := by
    convert hQ using 3
    norm_num
  obtain ⟨C, hC⟩ := hU.2 _ (isCompact_Icc.prod (isCompact_closedBall _ _)) hQ' k
  refine ⟨C, ?_⟩
  filter_upwards [hC] with i hiC q hq
  have hfun : forwardChartCoord B y (fun i => (z i).time) p φ χ i j =
      centredWindowCoord B y (fun i => (z i).time) p φ χ 0 i j := by
    funext q
    simp only [forwardChartCoord, centredWindowCoord, add_zero]
  rw [hfun]
  exact hiC q hq

/-- **`CentredPastSliceJetBoundsStatement` (A2a) over the forward flat extension and the `L²`
child.** Smoothness is proved directly. For the bounds, `ForwardFlatChartsStatement`
(pseudolocality) gives flat convergence on `[-1/8, 1/8]` for the same charts; the window
estimate with `c = -1/16`, `η = 1/32` and the slice `σ = 0` (`norm_iteratedFDeriv_slice_le`)
bound every derivative at the past slice. -/
theorem centredPastSliceJetBounds_of_children (hFF : ForwardFlatChartsStatement.{u} E)
    (hL2 : CentredChartImageL2BoundStatement.{u} E) :
    CentredPastSliceJetBoundsStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    φ hφ U χ hreg hflat N j
  have hT : ∀ i, splittingStart (z i).time (δ i) 1 ≤ (z i).time - 100 :=
    fun i => splittingStart_le_sub_hundred (h1 i) (h3 i)
  refine ⟨pastChartCoord_eventually_contDiffOn (T := fun i => (z i).time) hT h9 h10 hreg j
    (N + 2), fun k => ?_⟩
  have hreg3 : ∀ i, Icc ((z (φ i)).time - 3) ((z (φ i)).time + 3) ⊆
      (X (φ i)).domain.regular :=
    fun i s hs => h6 (φ i) ⟨by linarith [hT (φ i), hs.1], by linarith [hs.2]⟩
  have hflat2 := (hFF hdim (fun i => X (φ i)) (fun i => (z (φ i)).time) (fun i => p (φ i)) U χ
    hreg3 hreg hflat).1
  have hL2' := hL2 hdim hWA A X e y w T₀ L z p B δ D h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 φ hφ U χ hreg hflat2
  have hU := centredWindowCoord_uniformlySmooth (T := fun i => (z i).time) (c := -1 / 16)
    (η := 1 / 32) (ρ := N + 2) hdim hT h6 h9 h10 hreg hflat2 j (fun ρ => hL2' ρ j)
    (by norm_num) (by norm_num) (by norm_num)
  have hQ : ({0} : Set ℝ) ×ˢ Metric.closedBall (0 : E4) (N + 1) ⊆
      Ioo (-(1 / 32) : ℝ) (1 / 32) ×ˢ Metric.ball (0 : E4) (N + 2) := by
    rintro ⟨s, x⟩ ⟨hs, hx⟩
    rw [mem_singleton_iff] at hs
    refine ⟨⟨by rw [hs]; norm_num, by rw [hs]; norm_num⟩, ?_⟩
    rw [mem_ball_zero_iff]
    have := mem_closedBall_zero_iff.mp hx
    linarith
  obtain ⟨C, hC⟩ := hU.2 _ (isCompact_singleton.prod (isCompact_closedBall _ _)) hQ k
  refine ⟨C, ?_⟩
  filter_upwards [hU.1, hC] with i hi hiC x hx
  have hxb : x ∈ Metric.ball (0 : E4) (N + 2) := by
    rw [mem_ball_zero_iff]
    have := mem_closedBall_zero_iff.mp hx
    linarith
  have hs := norm_iteratedFDeriv_slice_le Metric.isOpen_ball (by norm_num : (0 : ℝ) < 1 / 32)
    hi hxb k
  have hfun : pastChartCoord B y (fun i => (z i).time) p φ χ i j =
      fun x => centredWindowCoord B y (fun i => (z i).time) p φ χ (-1 / 16) i j (0, x) := by
    funext x
    have e : (z (φ i)).time - 1 / 16 = (z (φ i)).time + -1 / 16 + 0 := by ring
    simp only [pastChartCoord, centredWindowCoord]
    rw [e]
  rw [hfun]
  exact hs.trans (hiC (0, x) ⟨rfl, hx⟩)

end RicciFlow.Bamler.Structure
