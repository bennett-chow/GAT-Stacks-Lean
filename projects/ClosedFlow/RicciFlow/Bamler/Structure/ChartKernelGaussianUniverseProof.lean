/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ChartKernelGaussianUniverse
import RicciFlow.Bamler.Structure.ChartKernelNashLocalProof

/-! # Universe-polymorphic chart Gaussian assemblies (add-only, Lane C)

The proofs of `chartKernelGaussianAsymptotics_of_children`
(`ChartKernelGaussianAsymptotics.lean`) and `chartKernelNashLocal_of_asymptotics`
(`ChartKernelNashLocalProof.lean`), copied verbatim with the manifold `M : Type u`, targeting
the `…StatementU.{u}` siblings of `ChartKernelGaussianUniverse.lean`. The helper lemmas used
(`gaussProfile`, `le_of_abs_log_le`, `setIntegral_le_setIntegral_withDensity`,
`gaussTruncMoment_mono`, …) do not mention `M`, so they are reused as they are.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel (IsConjugateHeatOn borelOf borelSpace_borelOf)
open RicciFlow.Analysis.Heat.BlowUp (densityMeasure)
open scoped Topology ENNReal NNReal Manifold ContDiff

universe u

namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-- **Small-time Gaussian asymptotics at the base point over the two children**, `M : Type u`. -/
theorem chartKernelGaussianAsymptoticsU_of_children
    (hA : ChartKernelPointwiseGaussianStatementU.{u})
    (hB : SmallBallGaussianVolumeStatementU.{u}) :
    ChartKernelGaussianAsymptoticsStatementU.{u} := by
  intro m hm M _ _ _ _ _ g J hJ hRF t ht p v hv hv0 hmass hconc R ε hε
  have := borelSpace_borelOf M
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set L₃ := gaussTruncMoment m R with hL₃
  have hL₃0 : 0 ≤ L₃ := gaussTruncMoment_nonneg m R
  set ε₁ := ε / (2 * (L₃ + 1)) with hε₁
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₁L : ε₁ * (L₃ + 1) = ε / 2 := by
    rw [hε₁]; field_simp
  set r₂ := Real.sqrt (8 * m) with hr₂
  obtain ⟨τa, hτa, hAa⟩ := hA m hm g J hJ hRF t ht p v hv hv0 hmass hconc R ε hε
  obtain ⟨τb, hτb, hAb⟩ := hA m hm g J hJ hRF t ht p v hv hv0 hmass hconc r₂ (1 / 4)
    (by norm_num)
  obtain ⟨τc, hτc, hAc⟩ := hA m hm g J hJ hRF t ht p v hv hv0 hmass hconc R ε₁ hε₁0
  have hB₂ := hB m hm g J hRF t ht p (gaussProfile m) (continuous_gaussProfile m) r₂
  have hB₃ := hB m hm g J hRF t ht p (fun r => r ^ 2 / 4 * gaussProfile m r)
    (by have := continuous_gaussProfile m; fun_prop) R
  rw [← gaussTruncMoment_eq] at hB₃
  have h34 := three_quarters_le_integral_gaussProfile_ball m hm
  -- the window
  have hJt : ∀ᶠ τ in 𝓝[>] (0 : ℝ), t - τ ∈ J := by
    have : Tendsto (fun τ : ℝ => t - τ) (𝓝[>] (0 : ℝ)) (𝓝 t) := by
      have h := ((continuous_sub_left t).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa only [sub_zero] using h
    exact this ht
  have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), (0 < τ ∧ τ < τa ∧ τ < τb ∧ τ < τc) ∧ t - τ ∈ J ∧
      2 / 3 < (τ ^ ((m : ℝ) / 2))⁻¹ *
        ∫ q in riemannianBallOf (g (t - τ)) p (r₂ * Real.sqrt τ),
          gaussProfile m ((riemannianEDistOf (g (t - τ)) p q).toReal / Real.sqrt τ)
          ∂riemannianVolumeMeasure (𝓡 m) M (g (t - τ)) ∧
      L₃ - ε / 2 < (τ ^ ((m : ℝ) / 2))⁻¹ *
        ∫ q in riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ),
          (fun r => r ^ 2 / 4 * gaussProfile m r)
            ((riemannianEDistOf (g (t - τ)) p q).toReal / Real.sqrt τ)
          ∂riemannianVolumeMeasure (𝓡 m) M (g (t - τ)) ∧
      (τ ^ ((m : ℝ) / 2))⁻¹ *
        ∫ q in riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ),
          (fun r => r ^ 2 / 4 * gaussProfile m r)
            ((riemannianEDistOf (g (t - τ)) p q).toReal / Real.sqrt τ)
          ∂riemannianVolumeMeasure (𝓡 m) M (g (t - τ)) < L₃ + 1 := by
    have hmin : (0 : ℝ) < min τa (min τb τc) := lt_min hτa (lt_min hτb hτc)
    filter_upwards [Ioo_mem_nhdsGT hmin, hJt,
      hB₂ (Ioi_mem_nhds (by linarith : (2 / 3 : ℝ) < _)),
      hB₃ (Ioi_mem_nhds (by linarith : L₃ - ε / 2 < L₃)),
      hB₃ (Iio_mem_nhds (by linarith : L₃ < L₃ + 1))] with τ hτ hτJ h2 h3 h3'
    refine ⟨⟨hτ.1, ?_, ?_, ?_⟩, hτJ, h2, h3, h3'⟩
    · exact hτ.2.trans_le (min_le_left _ _)
    · exact hτ.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    · exact hτ.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨τ₁, hτ₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨τ₁, hτ₁, fun τ hτ0 hτ1 => ?_⟩
  obtain ⟨⟨hτ, hτa', hτb', hτc'⟩, hsJ, hI₂, hI₃, hI₃'⟩ := hsub ⟨hτ0, hτ1⟩
  set s := t - τ with hs
  have hst : s < t := by rw [hs]; linarith
  have hvs : IsConjugateHeatOn g s s v := hv s hsJ s le_rfl hst
  have hvm : Measurable (v s) :=
    (hvs.sliceSmooth s ⟨le_rfl, le_rfl⟩).continuous.measurable
  have hdm : Measurable fun q => (riemannianEDistOf (g s) p q).toReal :=
    (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist (g s) p).measurable
      |>.ennreal_toReal
  have hball (r : ℝ) : MeasurableSet (riemannianBallOf (g s) p r) :=
    (isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist (g s) p)
      continuous_const).measurableSet
  have hfin (r : ℝ) : densityMeasure g v s (riemannianBallOf (g s) p r) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((measure_mono (subset_univ _)).trans
      (hmass s hsJ hst))
  refine ⟨hAa τ hτ hτa', ?_, ?_⟩
  · -- conclusion 2
    have hr : Real.sqrt (8 * m * τ) = r₂ * Real.sqrt τ := by
      rw [hr₂, Real.sqrt_mul (by positivity)]
    rw [hr]
    have hlow := setIntegral_le_setIntegral_withDensity
      (riemannianVolumeMeasure (𝓡 m) M (g s)) (hball (r₂ * Real.sqrt τ)) hvm
      (h := fun _ => (1 : ℝ))
      (ℓ := fun q => Real.exp (-(1 / 4)) * (τ ^ ((m : ℝ) / 2))⁻¹ *
        gaussProfile m ((riemannianEDistOf (g s) p q).toReal / Real.sqrt τ))
      measurable_const (by
        have := continuous_gaussProfile m
        exact (this.measurable.comp (hdm.div_const _)).const_mul _)
      (fun _ => zero_le_one) (fun _ => mul_nonneg (by positivity) (gaussProfile_nonneg _ _))
      (K := 1) (fun _ _ => le_rfl) (hfin _) (fun q hq => by
        obtain ⟨hpos, hlog⟩ := hAb τ hτ hτb' q hq
        rw [one_mul]
        exact le_of_abs_log_le hτ hpos hlog)
    rw [integral_const_mul, setIntegral_const, smul_eq_mul, mul_one] at hlow
    change _ ≤ (densityMeasure g v s).real _ at hlow
    apply ENNReal.ofReal_le_of_le_toReal
    rw [← measureReal_def]
    have he : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4)) := by
      have := Real.add_one_le_exp (-(1 / 4) : ℝ); linarith
    have hI0 : 0 ≤ (τ ^ ((m : ℝ) / 2))⁻¹ *
        ∫ q in riemannianBallOf (g (t - τ)) p (r₂ * Real.sqrt τ),
          gaussProfile m ((riemannianEDistOf (g (t - τ)) p q).toReal / Real.sqrt τ)
          ∂riemannianVolumeMeasure (𝓡 m) M (g (t - τ)) := by linarith
    nlinarith
  · -- conclusion 3
    have hlow := setIntegral_le_setIntegral_withDensity
      (riemannianVolumeMeasure (𝓡 m) M (g s)) (hball (R * Real.sqrt τ)) hvm
      (h := fun q => (riemannianEDistOf (g s) p q).toReal ^ 2 / (4 * τ))
      (ℓ := fun q => Real.exp (-ε₁) * (τ ^ ((m : ℝ) / 2))⁻¹ *
        (fun r => r ^ 2 / 4 * gaussProfile m r)
          ((riemannianEDistOf (g s) p q).toReal / Real.sqrt τ))
      ((hdm.pow_const 2).div_const _) (by
        have := continuous_gaussProfile m
        exact ((((hdm.div_const _).pow_const 2).div_const 4).mul
          (this.measurable.comp (hdm.div_const _))).const_mul _)
      (fun _ => div_nonneg (sq_nonneg _) (by linarith))
      (fun _ => mul_nonneg (by positivity) (mul_nonneg (by positivity) (gaussProfile_nonneg _ _)))
      (K := R ^ 2 / 4) (fun q hq => by
        have hd := ENNReal.toReal_lt_of_lt_ofReal hq
        have hd0 := (riemannianEDistOf (g s) p q).toReal_nonneg
        have hsq : (riemannianEDistOf (g s) p q).toReal ^ 2 ≤ R ^ 2 * τ := by
          have := pow_le_pow_left₀ hd0 hd.le 2
          rwa [mul_pow, Real.sq_sqrt hτ.le] at this
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith)
      (hfin _) (fun q hq => by
        obtain ⟨hpos, hlog⟩ := hAc τ hτ hτc' q hq
        have hl := le_of_abs_log_le hτ hpos hlog
        have hX : ((riemannianEDistOf (g s) p q).toReal / Real.sqrt τ) ^ 2 / 4 =
            (riemannianEDistOf (g s) p q).toReal ^ 2 / (4 * τ) := by
          rw [div_pow, Real.sq_sqrt hτ.le]; ring
        simp only
        rw [hX]
        have hX0 : 0 ≤ (riemannianEDistOf (g s) p q).toReal ^ 2 / (4 * τ) :=
          div_nonneg (sq_nonneg _) (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left hl hX0])
    rw [integral_const_mul] at hlow
    change _ ≤ ∫ q in _, _ ∂densityMeasure g v s at hlow
    set I₃ := (τ ^ ((m : ℝ) / 2))⁻¹ *
        ∫ q in riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ),
          (fun r => r ^ 2 / 4 * gaussProfile m r)
            ((riemannianEDistOf (g (t - τ)) p q).toReal / Real.sqrt τ)
          ∂riemannianVolumeMeasure (𝓡 m) M (g (t - τ)) with hI₃def
    have hI0 : 0 ≤ I₃ := by
      exact mul_nonneg (by positivity)
        (integral_nonneg fun _ => mul_nonneg (by positivity) (gaussProfile_nonneg _ _))
    have he : 1 - ε₁ ≤ Real.exp (-ε₁) := by
      have := Real.add_one_le_exp (-ε₁); linarith
    have hlow' : Real.exp (-ε₁) * I₃ ≤ ∫ q in riemannianBallOf (g s) p (R * Real.sqrt τ),
        (riemannianEDistOf (g s) p q).toReal ^ 2 / (4 * τ) ∂densityMeasure g v s := by
      rw [hI₃def, ← mul_assoc]; exact hlow
    have h1 : (1 - ε₁) * I₃ ≤ Real.exp (-ε₁) * I₃ := mul_le_mul_of_nonneg_right he hI0
    have h2 : ε₁ * I₃ ≤ ε₁ * (L₃ + 1) := mul_le_mul_of_nonneg_left hI₃'.le hε₁0.le
    nlinarith

/-- **The local Nash form of the chart Gaussian asymptotics**, `M : Type u`. -/
theorem chartKernelNashLocalU_of_asymptoticsU
    (h : ChartKernelGaussianAsymptoticsStatementU.{u}) :
    ChartKernelNashLocalStatementU.{u} := by
  intro m hm M _ _ _ _ _ g J hJ hRF t hJt p v hheat hnn hmass hconc η hη
  have := borelSpace_borelOf M
  set ε : ℝ := η / 3 with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨D, hD, τ₀, hτ₀, hc⟩ := hconc ε hε
  obtain ⟨R₁, hR₁, hG⟩ := exists_gaussTruncMoment_ge m hε
  set R : ℝ := max D R₁ with hRdef
  have hR : 0 < R := lt_max_of_lt_left hD
  obtain ⟨τ₁', hτ₁', hA⟩ :=
    h m hm g J hJ hRF t hJt p v hheat hnn hmass hconc R ε hε
  obtain ⟨δ, hδ, hδJ⟩ := Metric.mem_nhds_iff.1 hJt
  refine ⟨R, hR, min (min τ₀ τ₁') δ, lt_min (lt_min hτ₀ hτ₁') hδ, fun τ hτ hτ1 => ?_⟩
  have hτ0 : τ < τ₀ := (hτ1.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)
  have hτ1' : τ < τ₁' := (hτ1.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)
  have hτδ : τ < δ := hτ1.trans_le (min_le_right _ _)
  have hsJ : t - τ ∈ J := hδJ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]; linarith)
  have hst : t - τ < t := by linarith
  obtain ⟨hpt, -, hmom⟩ := hA τ hτ hτ1'
  set ν := densityMeasure g v (t - τ) with hν
  set S := riemannianBallOf (g (t - τ)) p (R * Real.sqrt τ) with hS
  have hSm : MeasurableSet S := by
    refine (isOpen_lt ?_ continuous_const).measurableSet
    unfold riemannianEDistOf
    exact DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist (g (t - τ)) p
  have hdcont : Continuous fun q => riemannianEDistOf (g (t - τ)) p q := by
    unfold riemannianEDistOf
    exact DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist (g (t - τ)) p
  -- mass bounds
  have hconcS : 1 - ENNReal.ofReal ε ≤ ν S := by
    have h1 := hc (t - τ) hsJ (by linarith) hst
    rw [sub_sub_cancel] at h1
    exact h1.trans (measure_mono (riemannianBallOf_mono _ _
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))))
  have hunion : ν S + ν Sᶜ = ν univ := measure_add_measure_compl hSm
  have huniv : ν univ ≤ 1 := hmass (t - τ) hsJ hst
  have hSfin : ν S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    ((measure_mono (subset_univ S)).trans huniv)
  have hcompl : ν Sᶜ ≤ ENNReal.ofReal ε := by
    have h1 : ν Sᶜ ≤ 1 - ν S :=
      ENNReal.le_sub_of_add_le_left hSfin (hunion.le.trans huniv)
    refine h1.trans ?_
    rw [tsub_le_iff_left]
    rw [tsub_le_iff_left] at hconcS
    rwa [add_comm]
  refine ⟨hcompl.trans (ENNReal.ofReal_le_ofReal (by linarith)), ?_⟩
  -- the integral
  have hνS : ν.real S ≤ 1 := by
    have : ν S ≤ 1 := (measure_mono (subset_univ S)).trans huniv
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  have hνS0 : 0 ≤ ν.real S := measureReal_nonneg
  set d : M → ℝ := fun q => (riemannianEDistOf (g (t - τ)) p q).toReal ^ 2 / (4 * τ) with hd
  set f : M → ℝ := fun q =>
    -Real.log (v (t - τ) q) - (m : ℝ) / 2 * Real.log (4 * Real.pi * τ) with hf
  have hvm : Measurable (v (t - τ)) :=
    ((hheat (t - τ) hsJ (t - τ) le_rfl hst).sliceSmooth (t - τ)
      ⟨le_rfl, le_rfl⟩).continuous.measurable
  have hdm : Measurable d :=
    ((hdcont.measurable.ennreal_toReal).pow_const 2).div_const _
  have hfm : Measurable f :=
    (hvm.log.neg).sub_const _
  have hdbd : ∀ q ∈ S, ‖d q‖ ≤ (R * Real.sqrt τ) ^ 2 / (4 * τ) := by
    intro q hq
    have h0 : 0 ≤ (riemannianEDistOf (g (t - τ)) p q).toReal := ENNReal.toReal_nonneg
    have h1 : (riemannianEDistOf (g (t - τ)) p q).toReal ≤ R * Real.sqrt τ :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) (le_of_lt hq)
    rw [Real.norm_of_nonneg (by positivity)]
    change (riemannianEDistOf (g (t - τ)) p q).toReal ^ 2 / (4 * τ) ≤ _
    gcongr
  have hdi : IntegrableOn d S ν :=
    Measure.integrableOn_of_bounded hSfin hdm.aestronglyMeasurable
      ((ae_restrict_iff' hSm).2 (ae_of_all _ hdbd))
  have hfi : IntegrableOn f S ν := by
    refine Measure.integrableOn_of_bounded (M := (R * Real.sqrt τ) ^ 2 / (4 * τ) + ε) hSfin
      hfm.aestronglyMeasurable ((ae_restrict_iff' hSm).2 (ae_of_all _ fun q hq => ?_))
    have h1 := (hpt q hq).2
    have h2 := hdbd q hq
    rw [Real.norm_eq_abs] at h2 ⊢
    have h3 : |f q| ≤ |f q - d q| + |d q| := by
      calc |f q| = |(f q - d q) + d q| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have h4 : |f q - d q| ≤ ε := h1
    linarith
  have hconst : IntegrableOn (fun _ => ε) S ν := integrableOn_const hSfin
  have hlow : ∫ q in S, (d q - ε) ∂ν ≤ ∫ q in S, f q ∂ν := by
    refine setIntegral_mono_on (hdi.sub hconst) hfi hSm fun q hq => ?_
    have h1 := (hpt q hq).2
    have h4 : |f q - d q| ≤ ε := h1
    have := neg_abs_le (f q - d q)
    linarith
  rw [integral_sub hdi hconst, setIntegral_const, smul_eq_mul] at hlow
  have hmono := gaussTruncMoment_mono m (le_max_right D R₁ : R₁ ≤ R)
  have hmom' : gaussTruncMoment m R - ε ≤ ∫ q in S, d q ∂ν := hmom
  have hεS : ν.real S * ε ≤ ε := by nlinarith
  change (m : ℝ) / 2 - η ≤ ∫ q in S, f q ∂ν
  linarith

/-- **The local Nash form over the two chart children**, `M : Type u`. -/
theorem chartKernelNashLocalU_of_children (hpt : ChartKernelPointwiseGaussianStatementU.{u})
    (hvol : SmallBallGaussianVolumeStatementU.{u}) : ChartKernelNashLocalStatementU.{u} :=
  chartKernelNashLocalU_of_asymptoticsU (chartKernelGaussianAsymptoticsU_of_children hpt hvol)

end RicciFlow.Bamler.Structure
