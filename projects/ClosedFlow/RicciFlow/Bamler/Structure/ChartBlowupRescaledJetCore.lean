/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartBlowupRescaledJetCoeff
import RicciFlow.Bamler.Structure.ChartBlowupRescaledJetLaplacian
import RicciFlow.Bamler.Structure.ChartBlowupRescaledJetMass
import RicciFlow.Analysis.Heat.EuclideanMoserBound

/-! # Uniform smoothness of the rescaled densities

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_NN_in_limit` (c),
l.5317–5325, step A1. For `0 < η < T₀` the shifted rescaled densities
`w_n(σ, z) = u_n(T₀ + σ, z)` are eventually uniformly smooth on `(-η, η) × B(0, R)`
(`blowupShifted_uniformlySmooth`). This is the proved Euclidean interior estimate
`euclideanParabolicInterior` (variable coefficients, non-divergence form, local `L¹` input),
applied with the coefficients of `ChartBlowupRescaledJetCoeff.lean`. The remaining inputs:

* `eventually_contDiffOn_blowupShifted`: smoothness (from `eventually_contDiffOn_blowupRescaled`);
* `eventually_blowupShifted_equation`: `∂_σ w = Δ_{B_n} w + c_n w` on the window, from the
  conjugate heat equation of `v`, the chart Laplacian formula `sliceChartLaplacianFormula` and
  the scaling `Δ_{τ⁻¹ P}(τ^{m/2} Y) = τ τ^{m/2} Δ_P Y` (`jetLaplacian_coordJet_smul`);
* `blowupShifted_L1`: local `L¹` bounds uniform on `[-a, a]`, from the uniform ball masses
  (`eventually_blowupRescaled_mass_Icc`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.SmoothKernel (IsConjugateHeatOn borelOf borelSpace_borelOf)
open RicciFlow.Analysis.Heat.BlowUp (densityMeasure)
open RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Heat.ParabolicInterior
open scoped Topology Manifold ContDiff ENNReal

universe u

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

section Core

variable {m : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]

/-- **Smoothness of the shifted rescaled densities on the window.** -/
theorem eventually_contDiffOn_blowupShifted {g : ℝ → SmoothRiemannianMetric (𝓡 m) M}
    {J : Set ℝ} {t : ℝ} (ht : J ∈ 𝓝 t) (p : M) {v : ℝ → M → ℝ}
    (hv : ∀ c ∈ J, ∀ d, c ≤ d → d < t → IsConjugateHeatOn g c d v)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) {τs : ℕ → ℝ}
    (hτs0 : ∀ n, 0 < τs n) (hτs : Tendsto τs atTop (𝓝 0)) {T₀ η : ℝ} (hη : 0 < η)
    (hηT : η < T₀) (R : ℝ) :
    ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (blowupShifted p L v t τs T₀ n)
      (Ioo (-η) η ×ˢ ball (0 : EuclideanSpace ℝ (Fin m)) R) := by
  filter_upwards [eventually_contDiffOn_blowupRescaled ht p hv L hτs0 hτs (a := T₀ - η)
    (b := T₀ + η) (R := R) (by linarith) (by linarith)] with n hn
  exact hn.comp (by fun_prop : ContDiff ℝ ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin m) => (T₀ + q.1, q.2))).contDiffOn
    (fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2⟩)

variable [T2Space M] [SigmaCompactSpace M]

/-- **The rescaled equation on the window.** Eventually, for `|σ| < η`, `‖z‖ < R`,
`∂_σ w_n = Δ_{B_n(σ)} w_n + c_n w_n` at `(σ, z)`. -/
theorem eventually_blowupShifted_equation {g : ℝ → SmoothRiemannianMetric (𝓡 m) M}
    {c d : ℝ} {hcd : c ≤ d} (hsm : MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g)
    {J : Set ℝ} {t : ℝ} (hct : c < t) (htd : t < d) (ht : J ∈ 𝓝 t) (p : M) {v : ℝ → M → ℝ}
    (hv : ∀ c ∈ J, ∀ d, c ≤ d → d < t → IsConjugateHeatOn g c d v)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (hL : ∀ w : EuclideanSpace ℝ (Fin m), ‖L w‖ ^ 2 = (g t).inner p w w) {τs : ℕ → ℝ}
    (hτs0 : ∀ n, 0 < τs n) (hτs : Tendsto τs atTop (𝓝 0)) {T₀ η : ℝ} (hη : 0 < η)
    (hηT : η < T₀) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ σ : ℝ, |σ| < η → ∀ z : EuclideanSpace ℝ (Fin m), ‖z‖ < R →
      HasDerivAt (fun σ' => blowupShifted p L v t τs T₀ n (σ', z))
        (1 * jetLaplacian (coordJet (blowupMetric g p L t τs T₀ n σ)
            (fun z' => blowupShifted p L v t τs T₀ n (σ, z')) z) +
          blowupPotential g p L t τs T₀ n (σ, z) * blowupShifted p L v t τs T₀ n (σ, z)) σ := by
  obtain ⟨ε, hε, hwin⟩ := blowup_window_mem hct htd p L T₀ η R
  obtain ⟨ε₀, hε₀, hε₀J⟩ := Metric.mem_nhds_iff.mp ht
  have hτb : Tendsto (fun n => τs n * (2 * (T₀ + η))) atTop (𝓝 0) := by
    simpa using hτs.mul_const (2 * (T₀ + η))
  filter_upwards [eventually_blowupParam_le hτs hε,
    eventually_blowupMetric_elliptic hsm hct htd p L hL hτs0 hτs T₀ η R,
    hτb.eventually (gt_mem_nhds hε₀)] with n hn hell hc' σ hσ z hz
  set τ := τs n with hτdef
  have hτ : 0 < τ := hτs0 n
  set e := extChartAt (𝓡 m) p with he
  set A : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun z' => e p + Real.sqrt τ • L.symm z' with hA
  have hAs : ContDiff ℝ ∞ A := by rw [hA]; fun_prop
  set s := t - τ * (T₀ + σ) with hs
  set c' := t - τ * (2 * (T₀ + η)) with hc'def
  set d' := t - τ * ((T₀ - η) / 2) with hd'def
  have hσ' := abs_lt.mp hσ
  have hc'J : c' ∈ J := hε₀J (by
    rw [Metric.mem_ball, Real.dist_eq, hc'def,
      show t - τ * (2 * (T₀ + η)) - t = -(τ * (2 * (T₀ + η))) by ring, abs_neg,
      abs_of_pos (mul_pos hτ (by linarith))]
    exact hc')
  have hc'd' : c' ≤ d' := by rw [hc'def, hd'def]; nlinarith
  have hd't : d' < t := by
    rw [hd'def]
    have : 0 < τ * ((T₀ - η) / 2) := mul_pos hτ (by linarith)
    linarith
  have hsI : s ∈ Ioo c' d' := ⟨by rw [hs, hc'def]; nlinarith, by rw [hs, hd'def]; nlinarith⟩
  have hvq := hv c' hc'J d' hc'd' hd't
  obtain ⟨-, hy⟩ := hwin _ _ σ z hn.1 hn.2 hσ hz
  -- the chart map and its regularity
  set U : Set (EuclideanSpace ℝ (Fin m)) := A ⁻¹' e.target with hUdef
  have hU : IsOpen U := (isOpen_extChartAt_target p).preimage hAs.continuous
  have hzU : z ∈ U := hy
  have hΦU : ContMDiffOn (𝓡 m) (𝓡 m) ∞ (blowupChart p L τ) U :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 m) p).comp hAs.contMDiff.contMDiffOn
      (fun z' hz' => hz')
  have hΦz : ContMDiffAt (𝓡 m) (𝓡 m) ∞ (blowupChart p L τ) z :=
    hΦU.contMDiffAt (hU.mem_nhds hzU)
  set P := pullbackMetricCoefficients (g s) (blowupChart p L τ) with hPdef
  have hPd : DifferentiableAt ℝ P z :=
    ((contDiffOn_pullback_metric_coefficients (g s) hU hΦU).contDiffAt
      (hU.mem_nhds hzU)).differentiableAt (by simp)
  have hslice := hvq.sliceSmooth s ⟨hsI.1.le, hsI.2.le⟩
  set Y : EuclideanSpace ℝ (Fin m) → ℝ := fun z' => v s (blowupChart p L τ z') with hYdef
  have hYm : ContMDiffAt (𝓡 m) 𝓘(ℝ, ℝ) ∞ Y z := hslice.contMDiffAt.comp z hΦz
  have hYd : ContDiffAt ℝ 2 Y z :=
    (contMDiffAt_iff_contDiffAt.mp hYm).of_le (show (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) by simp)
  have hpos : ∀ w : EuclideanSpace ℝ (Fin m), w ≠ 0 → 0 < P z w w := by
    intro w hw
    have h1 := hell σ hσ z hz w
    simp only [blowupMetric, smul_apply, smul_eq_mul] at h1
    have hw2 : 0 < ‖w‖ ^ 2 := by positivity
    have h2 : P z w w = τ * (τ⁻¹ * P z w w) := by field_simp
    rw [h2]
    exact mul_pos hτ (by linarith)
  have hdet : (coordJet P Y z).1.det ≠ 0 := coordJet_det_ne_zero hpos
  have hlapM : sliceLaplacian g s (v s) (blowupChart p L τ z) = jetLaplacian (coordJet P Y z) :=
    sliceChartLaplacianFormula (E := EuclideanSpace ℝ (Fin m)) M (g s) m (blowupChart p L τ)
      (v s) z finrank_euclideanSpace_fin.symm hΦz hslice hdet
  have hscale : jetLaplacian (coordJet (blowupMetric g p L t τs T₀ n σ)
      (fun z' => blowupShifted p L v t τs T₀ n (σ, z')) z) =
      τ⁻¹⁻¹ * τ ^ ((m : ℝ) / 2) * jetLaplacian (coordJet P Y z) :=
    jetLaplacian_coordJet_smul hPd hYd (inv_ne_zero hτ.ne') hdet _
  -- the time derivative
  have hlin : HasDerivAt (fun σ' : ℝ => t - τ * (T₀ + σ')) (-τ) σ := by
    have h := (((hasDerivAt_id σ).const_add T₀).const_mul τ).const_sub t
    simpa using h
  have heq := hvq.equation s hsI (blowupChart p L τ z)
  have hcomp := (heq.comp σ hlin).const_mul (τ ^ ((m : ℝ) / 2))
  refine hcomp.congr_deriv ?_
  rw [hscale, ← hlapM]
  simp only [blowupPotential, blowupShifted, blowupRescaled, inv_inv]
  ring

/-- **Local `L¹` bounds of the shifted rescaled densities, uniform on `[-a, a]`.** -/
theorem blowupShifted_L1 {g : ℝ → SmoothRiemannianMetric (𝓡 m) M} {J : Set ℝ}
    (hRF : RicciFlow.Geometry.IsRicciFlowOn g J) {t : ℝ} (ht : J ∈ 𝓝 t) (p : M)
    {v : ℝ → M → ℝ} (hv : ∀ c ∈ J, ∀ d, c ≤ d → d < t → IsConjugateHeatOn g c d v)
    (hv0 : ∀ s ∈ J, s < t → ∀ y, 0 ≤ v s y)
    (hmass : ∀ s ∈ J, s < t → densityMeasure g v s univ ≤ 1)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (hL : ∀ w : EuclideanSpace ℝ (Fin m), ‖L w‖ ^ 2 = (g t).inner p w w) {τs : ℕ → ℝ}
    (hτs0 : ∀ n, 0 < τs n) (hτs : Tendsto τs atTop (𝓝 0)) {T₀ η : ℝ} (hηT : η < T₀)
    (R : ℝ) :
    ∀ K ⊆ ball (0 : EuclideanSpace ℝ (Fin m)) R, IsCompact K → ∀ a : ℝ, 0 < a → a < η →
      ∃ C : ℝ, ∀ᶠ n in atTop, ∀ σ ∈ Icc (-a) a,
        ∫⁻ z in K, ENNReal.ofReal (|blowupShifted p L v t τs T₀ n (σ, z)| ^ (1 : ℝ)) ≤
          ENNReal.ofReal C := by
  intro K hK _ a ha haη
  refine ⟨2, ?_⟩
  obtain ⟨ε₀, hε₀, hε₀J⟩ := Metric.mem_nhds_iff.mp ht
  have hτT : Tendsto (fun n => τs n * (T₀ + a)) atTop (𝓝 0) := by
    simpa using hτs.mul_const (T₀ + a)
  filter_upwards [eventually_blowupRescaled_mass_Icc hRF ht p hv hv0 hmass L hL hτs0 hτs
    (T₁ := T₀ - a) (T₂ := T₀ + a) (by linarith) R, hτT.eventually (gt_mem_nhds hε₀)]
    with n hn hn' σ hσ
  have hT : T₀ + σ ∈ Icc (T₀ - a) (T₀ + a) := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hpos : 0 < τs n * (T₀ + σ) := mul_pos (hτs0 n) (by linarith [hσ.1])
  have hle : τs n * (T₀ + σ) ≤ τs n * (T₀ + a) :=
    mul_le_mul_of_nonneg_left (by linarith [hσ.2]) (hτs0 n).le
  have hsJ : t - τs n * (T₀ + σ) ∈ J := hε₀J (by
    rw [Metric.mem_ball, Real.dist_eq, show t - τs n * (T₀ + σ) - t = -(τs n * (T₀ + σ)) by ring,
      abs_neg, abs_of_pos hpos]
    linarith)
  have hst : t - τs n * (T₀ + σ) < t := by linarith
  have hnn : ∀ z, 0 ≤ blowupShifted p L v t τs T₀ n (σ, z) := fun z =>
    mul_nonneg (Real.rpow_nonneg (hτs0 n).le _) (hv0 _ hsJ hst _)
  calc ∫⁻ z in K, ENNReal.ofReal (|blowupShifted p L v t τs T₀ n (σ, z)| ^ (1 : ℝ))
      = ∫⁻ z in K, ENNReal.ofReal (blowupRescaled p L v t τs n (T₀ + σ) z) := by
        refine lintegral_congr fun z => ?_
        rw [Real.rpow_one, abs_of_nonneg (hnn z)]
        rfl
    _ ≤ ∫⁻ z in closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
          ENNReal.ofReal (blowupRescaled p L v t τs n (T₀ + σ) z) :=
        lintegral_mono_set (hK.trans ball_subset_closedBall)
    _ ≤ ENNReal.ofReal 2 := hn _ hT

/-- **Headline: the shifted rescaled densities are eventually uniformly smooth.** -/
theorem blowupShifted_uniformlySmooth {g : ℝ → SmoothRiemannianMetric (𝓡 m) M}
    {J : Set ℝ} (hRF : RicciFlow.Geometry.IsRicciFlowOn g J) {t : ℝ} (ht : J ∈ 𝓝 t)
    (p : M) {v : ℝ → M → ℝ} (hv : ∀ c ∈ J, ∀ d, c ≤ d → d < t → IsConjugateHeatOn g c d v)
    (hv0 : ∀ s ∈ J, s < t → ∀ y, 0 ≤ v s y)
    (hmass : ∀ s ∈ J, s < t → densityMeasure g v s univ ≤ 1)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (hL : ∀ w : EuclideanSpace ℝ (Fin m), ‖L w‖ ^ 2 = (g t).inner p w w) {τs : ℕ → ℝ}
    (hτs0 : ∀ n, 0 < τs n) (hτs : Tendsto τs atTop (𝓝 0)) {T₀ η : ℝ} (hη : 0 < η)
    (hηT : η < T₀) (R : ℝ) :
    EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ ball (0 : EuclideanSpace ℝ (Fin m)) R)
      (blowupShifted p L v t τs T₀) := by
  obtain ⟨c, d, hcd, hct, htd, hsm⟩ := exists_smooth_window hRF ht
  refine euclideanParabolicInterior m (blowupMetric g p L t τs T₀)
    (blowupPotential g p L t τs T₀) (blowupShifted p L v t τs T₀) η 1 1
    (ball (0 : EuclideanSpace ℝ (Fin m)) R) isOpen_ball hη one_ne_zero le_rfl
    (blowupMetric_uniformlySmooth hsm hct htd p L hτs0 hτs T₀ η R) ?_ ?_
    (blowupPotential_uniformlySmooth hsm hct htd p L hτs T₀ η R)
    (eventually_contDiffOn_blowupShifted ht p hv L hτs0 hτs hη hηT R) ?_
    (blowupShifted_L1 hRF ht p hv hv0 hmass L hL hτs0 hτs hηT R)
  · refine Eventually.of_forall fun n σ z w w' => ?_
    simp only [blowupMetric, smul_apply, smul_eq_mul, pullbackMetricCoefficients_apply]
    rw [(g (t - τs n * (T₀ + σ))).symm]
  · intro Q _ hQs
    refine ⟨1 / 2, by norm_num, ?_⟩
    filter_upwards [eventually_blowupMetric_elliptic hsm hct htd p L hL hτs0 hτs T₀ η R]
      with n hn q hq w
    exact hn q.1 (abs_lt.mpr ⟨(hQs hq).1.1, (hQs hq).1.2⟩) q.2
      (mem_ball_zero_iff.mp (hQs hq).2) w
  · intro Q _ hQs
    filter_upwards [eventually_blowupShifted_equation hsm hct htd ht p hv L hL hτs0 hτs hη
      hηT R] with n hn q hq
    exact hn q.1 (abs_lt.mpr ⟨(hQs hq).1.1, (hQs hq).1.2⟩) q.2
      (mem_ball_zero_iff.mp (hQs hq).2)

end Core

end RicciFlow.Bamler.Structure
