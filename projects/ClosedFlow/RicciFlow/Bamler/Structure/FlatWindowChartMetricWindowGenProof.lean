/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredForwardCoordinatesGenSplit
import RicciFlow.Bamler.Structure.ConeLimitRadialWindowBounds
import RicciFlow.Bamler.Structure.ConeLimitGenRadialConvergence
import RicciFlow.Bamler.Structure.HLimGenForwardWindowCompactness

/-! # The chart metric window from flat window convergence, dimension `n` (split point W)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7128–7129 and 7147). This file proves
`FlatWindowChartMetricWindowStatementGen E n` (`CentredForwardCoordinatesGenSplit.lean`, split
point W of child C1a) for every `n`, with no further input. It is the dimension-`n` port of the
proved dimension-four `flatWindow_chartMetric_window` (`CentredFlatCoreJetBoundsProof.lean`):

* the chart metric family based at `Sᵢ + c` is the row metric coordinate based at `Sᵢ`,
  translated by `c` in time (`chartMetricFamily_eq_rowMetricCoord_shiftGen`);
* **smoothness** on `(-η, η) × B(0, ρ) × ℝⁿ × ℝⁿ` from the regular band `[Sᵢ - 1, Sᵢ + 1]` and
  the charts (`rowMetricCoord_contDiffAt_hlimGen`);
* **derivative bounds** on compacta by rescaling the vector slots into the unit balls
  (bilinearity, `chartMetricFamily_smulGen`) and the joint `C^m` convergence on
  `[a, b] × K × B̄(0, 1)²`;
* **ellipticity** with constant `1/2` from the `C⁰` convergence on unit vectors.

No constant depends on `n`; the edge case `n = 0` needs no separate argument.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.ParabolicInterior
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Window
variable {n : ℕ}

local notation "En" => EuclideanSpace ℝ (Fin n)

/-- The chart metric family at the base time `S + c` is the row metric coordinate at the base
time `S`, translated by `c` in time (dimension-`n` copy of
`chartMetricFamily_eq_rowMetricCoord_shift`). -/
theorem chartMetricFamily_eq_rowMetricCoord_shiftGen (X : ClosedUnitRicciSource.{u} E)
    (S c : ℝ) (χ : En → X.data.M) (q : ℝ × En × En × En) :
    chartMetricFamily X.data.S.base.metric (S + c) χ q =
      rowMetricCoord X.data.S.base.metric S χ (OpenPartialHomeomorph.refl En)
        (q + ((c, 0, 0, 0) : ℝ × En × En × En)) := by
  obtain ⟨σ, z, v, w⟩ := q
  have hq : ((σ, z, v, w) : ℝ × En × En × En) + (c, 0, 0, 0) = (σ + c, z, v, w) := by simp
  have ht : S + c + σ = S + (σ + c) := by ring
  rw [hq]
  simp only [chartMetricFamily, rowMetricCoord, ht]
  rfl

variable (n) in
/-- **Split point W (Gen), proved.** If the pulled-back metrics converge to the Euclidean one
jointly on `[a, b]`, then on every window `(c - η, c + η) ⊆ [a, b] ∩ [-1, 1]` the chart metric
family based at `S i + c` is eventually uniformly smooth on `(-η, η) × B(0, ρ) × ℝⁿ × ℝⁿ` and
eventually uniformly elliptic (constant `1/2`) on compacta of `(-η, η) × B(0, ρ)`. Port of
`flatWindow_chartMetric_window`. -/
theorem flatWindowChartMetricWindowGen :
    FlatWindowChartMetricWindowStatementGen.{u} E n := by
  intro X S p U χ a b c η ρ hreg hch hflat ha hb h1 h1'
  set v₀ : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin n) := (c, 0, 0, 0) with hv₀
  let G : ℕ → ℝ × En × En × En → ℝ := fun i =>
    rowMetricCoord (X i).data.S.base.metric (S i) (χ i) (OpenPartialHomeomorph.refl En)
  let F : ℕ → ℝ × En × En × En → ℝ := fun i q => G i (q + v₀)
  let F₀ : ℝ × En × En × En → ℝ := fun q => inner ℝ q.2.2.1 q.2.2.2
  have hFeq' : ∀ i q, chartMetricFamily (X i).data.S.base.metric (S i + c) (χ i) q = F i q :=
    fun i q => chartMetricFamily_eq_rowMetricCoord_shiftGen (X i) (S i) c (χ i) q
  have hFeq : (fun i => chartMetricFamily (X i).data.S.base.metric (S i + c) (χ i)) = F := by
    funext i q
    exact hFeq' i q
  have hF₀v : ∀ q, F₀ (q + v₀) = F₀ q := fun q => by simp [F₀, hv₀]
  -- the joint convergence, translated in time
  have hconv : ∀ K : Set En, IsCompact K → ∀ m : ℕ, MapCPConvergenceOn
      (Ioo (-η) η ×ˢ (K ×ˢ (Metric.closedBall (0 : En) 1 ×ˢ Metric.closedBall (0 : En) 1)))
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
        (K ×ˢ (Metric.closedBall (0 : En) 1 ×ˢ Metric.closedBall (0 : En) 1)) := by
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
  let O : Set (ℝ × En × En × En) := Ioo (-η) η ×ˢ (Metric.ball (0 : En) ρ ×ˢ univ)
  have hO : IsOpen O := isOpen_Ioo.prod (Metric.isOpen_ball.prod isOpen_univ)
  have hFs : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (F i) O := by
    filter_upwards [hch.2.1 _ (isCompact_closedBall (0 : En) ρ)] with i hi
    intro q hq
    have hqU : q.2.1 ∈ U i := hi (Metric.ball_subset_closedBall hq.2.1)
    have he : (q + v₀).2.1 = q.2.1 := by simp [hv₀]
    have hΦ : ContMDiffAt (𝓡 n) 𝓘(ℝ, E)
        ∞ (χ i ∘ (OpenPartialHomeomorph.refl En).symm) (q + v₀).2.1 := by
      rw [he]
      exact (hch.2.2 i).1.contMDiffAt ((hch.1 i).1.mem_nhds hqU)
    have ht : (q + v₀).1 ∈ Ioo (-1 : ℝ) 1 := by
      simp only [hv₀, Prod.fst_add]
      exact ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩
    have hG := (X i).rowMetricCoord_contDiffAt_hlimGen (hreg i) (χ i)
      (OpenPartialHomeomorph.refl En) ht hΦ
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
    let Λ : (ℝ × En × En × En) →L[ℝ] (ℝ × En × En × En) :=
      (ContinuousLinearMap.fst ℝ ℝ (En × En × En)).prod
        (((ContinuousLinearMap.fst ℝ En (En × En)).comp
            (ContinuousLinearMap.snd ℝ ℝ (En × En × En))).prod
          (R⁻¹ • ((ContinuousLinearMap.snd ℝ En (En × En)).comp
            (ContinuousLinearMap.snd ℝ ℝ (En × En × En)))))
    have hΛq (q : ℝ × En × En × En) : Λ q = (q.1, q.2.1, R⁻¹ • q.2.2) := rfl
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
      rw [chartMetricFamily_smulGen, ← mul_assoc, hRR, one_mul]
    have hΛO : ∀ q ∈ O, Λ q ∈ O := fun q hq => ⟨hq.1, hq.2.1, mem_univ _⟩
    let K : Set En := (fun q : ℝ × En × En × En => q.2.1) '' Q
    have hK : IsCompact K := hQ.image (continuous_fst.comp continuous_snd)
    have hQ' : IsCompact (Λ '' Q) := hQ.image Λ.continuous
    have hQ'O : Λ '' Q ⊆ O := by
      rintro _ ⟨q, hq, rfl⟩
      exact hΛO q (hQO hq)
    have hQ'S : Λ '' Q ⊆
        Ioo (-η) η ×ˢ (K ×ˢ (Metric.closedBall (0 : En) 1 ×ˢ Metric.closedBall (0 : En) 1)) := by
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
    let K : Set En := Prod.snd '' Q
    have hK : IsCompact K := hQ.image continuous_snd
    obtain ⟨k0, hk0⟩ := hconv K hK 0 (1 / 2) (by norm_num)
    refine ⟨1 / 2, by norm_num, ?_⟩
    filter_upwards [eventually_ge_atTop k0] with i hi q hq v
    have hqO := hQO hq
    have hunit : ∀ w : En, ‖w‖ = 1 → 1 / 2 ≤
        chartMetricFamily (X i).data.S.base.metric (S i + c) (χ i) (q.1, q.2, w, w) := by
      intro w hw
      have hmem : ((q.1, q.2, w, w) : ℝ × En × En × En) ∈ Ioo (-η) η ×ˢ
          (K ×ˢ (Metric.closedBall (0 : En) 1 ×ˢ Metric.closedBall (0 : En) 1)) :=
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
      have h0 := chartMetricFamily_smulGen (X i).data.S.base.metric (S i + c) (χ i) q.1 q.2
        0 0 0 0
      rw [smul_zero, zero_mul, zero_mul] at h0
      rw [h0, norm_zero]
      norm_num
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have h1 := hunit _ hu
      rw [chartMetricFamily_smulGen] at h1
      calc 1 / 2 * ‖v‖ ^ 2
          ≤ ‖v‖⁻¹ * ‖v‖⁻¹ * chartMetricFamily (X i).data.S.base.metric (S i + c) (χ i)
              (q.1, q.2, v, v) * ‖v‖ ^ 2 := by
            gcongr
        _ = _ := by field_simp

end Window

end RicciFlow.Bamler.Structure
