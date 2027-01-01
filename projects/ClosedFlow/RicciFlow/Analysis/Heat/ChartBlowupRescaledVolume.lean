/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.ChartBlowupVolume
import RicciFlow.Analysis.Heat.SmoothKernelMeasure
import DifferentialGeometry.Analysis.Integration.Measure.Family.Decomposition
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Lebesgue integrals over the image of a ball under a blow-up chart

Measure-theoretic input for the mass and concentration conjuncts of
`ChartBlowupRescaledControlStatement` (Bamler III, arXiv:2009.03243v2, proof of
`Thm_NN_in_limit` (c), step A1). Write `e = extChartAt (𝓡 m) p`, `z(y) = e(p) + √τ L⁻¹ y`
and `Φ = e⁻¹ ∘ z`. If `z` maps `B̄(0, R)` into the chart target, then for measurable
`f ≥ 0` on `M` and any metric `g'`,

`∫_{Φ(B̄(0, R))} f dg' = (τ^{m/2} / ρ₀) ∫_{B̄(0, R)} ρ_{g'}(Φ y) f(Φ y) dy`

(`setLIntegral_blowup_image`), where `ρ_{g'}` is the chart density of `g'` at `p`,
`ρ₀ = ρ_h(p)` and `‖L w‖² = h_p(w, w)`. The proof: the volume on a compact chart set is the
chart local measure (`setLIntegral_eq_chart_modelHaar`), the affine Jacobian formula, and
`|det L|⁻¹ ρ₀ · modelHaar = Lebesgue` (`chartDensity_mul_setLIntegral_modelHaar`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf)
open scoped Topology ENNReal NNReal Manifold ContDiff

namespace RicciFlow.Analysis.Heat.ChartBlowupRescaled

/-- Lebesgue measure does not depend on the presentation of the Borel `σ`-algebra
(lower integrals). -/
theorem setLIntegral_volume_eq_of_borel (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (m₁ : MeasurableSpace E) (h₁ : @BorelSpace E _ m₁) (S : Set E) (f : E → ℝ≥0∞) :
    (letI : MeasurableSpace E := m₁
     letI : BorelSpace E := h₁
     ∫⁻ x in S, f x) =
    (letI : MeasurableSpace E := borel E
     letI : BorelSpace E := ⟨rfl⟩
     ∫⁻ x in S, f x) := by
  have he : m₁ = borel E := h₁.measurable_eq
  subst he
  rfl

/-- **The model Haar measure against the chart density at the centre (lower integrals).**
If `‖L w‖² = h_p(w, w)`, then `|det L|⁻¹ ρ_p(p) ∫_S F d(modelHaar) = ∫_S F dy`. -/
theorem chartDensity_mul_setLIntegral_modelHaar {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
    (h : SmoothRiemannianMetric (𝓡 m) M) (p : M)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (hL : ∀ w : EuclideanSpace ℝ (Fin m), ‖L w‖ ^ 2 = h.inner p w w)
    (S : Set (EuclideanSpace ℝ (Fin m))) (F : EuclideanSpace ℝ (Fin m) → ℝ≥0∞) :
    ENNReal.ofReal (|(L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)).det|⁻¹ *
        chartDensity h p p) * ∫⁻ y in S, F y ∂(modelHaar (E := EuclideanSpace ℝ (Fin m))) =
      ∫⁻ y in S, F y := by
  have hstd := setLIntegral_volume_eq_of_borel (EuclideanSpace ℝ (Fin m)) inferInstance
    inferInstance S F
  let : MeasurableSpace (EuclideanSpace ℝ (Fin m)) := borel _
  have : BorelSpace (EuclideanSpace ℝ (Fin m)) := ⟨rfl⟩
  set c : ℝ≥0 := Measure.addHaarScalarFactor (modelHaar (E := EuclideanSpace ℝ (Fin m)))
    (volume : Measure (EuclideanSpace ℝ (Fin m))) with hcdef
  have hinner (u w : EuclideanSpace ℝ (Fin m)) : h.inner p u w = inner ℝ (L u) (L w) := by
    exact RicciFlow.Analysis.Heat.BlowUp.inner_eq_of_norm_sq_eq
      (fun u w : EuclideanSpace ℝ (Fin m) => h.inner p u w)
      (fun u u' w => congrArg (· w) ((h.inner p).map_add u u'))
      (fun u w w' => (h.inner p u).map_add w w') (fun u w => h.symm p u w)
      L.toLinearEquiv.toLinearMap hL u w
  have hc : (c : ℝ) * chartDensity h p p =
      |(L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)).det| := by
    have h' := modelHaarScalarFactor_mul_chartDensity_self_euclideanSpace (I := 𝓡 m) h p
    rw [← RicciFlow.Analysis.Heat.BlowUp.sqrt_det_gram_eq_abs_det L]
    refine h'.trans ?_
    congr 2
    ext j k
    exact hinner _ _
  have hμ : modelHaar (E := EuclideanSpace ℝ (Fin m)) = c • volume :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have hc0 : (0 : ℝ) < c := by
    rw [hcdef]
    exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hρ0 : 0 < chartDensity h p p := chartDensity_pos h p
    (FiberBundle.mem_baseSet_trivializationAt' p)
  rw [hμ, Measure.restrict_smul, lintegral_smul_measure, hstd, ENNReal.smul_def, smul_eq_mul,
    ← mul_assoc, ← hc]
  have key : ENNReal.ofReal (((c : ℝ) * chartDensity h p p)⁻¹ * chartDensity h p p) *
      ((c : ℝ≥0) : ℝ≥0∞) = 1 := by
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hρ0.ne', mul_one, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hc0.ne', ENNReal.ofReal_one]
  rw [key, one_mul]

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]

attribute [local instance] borelOf

/-- **A compact chart set: lower integrals are chart integrals.** -/
theorem setLIntegral_eq_chart_modelHaar [T2Space M] [SigmaCompactSpace M]
    (g' : SmoothRiemannianMetric (𝓡 m) M) (p : M) {K : Set M}
    (hK : IsCompact K) (hKs : K ⊆ (extChartAt (𝓡 m) p).source) {f : M → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ q in K, f q ∂riemannianVolumeMeasure (𝓡 m) M g' =
      ∫⁻ w in (extChartAt (𝓡 m) p).target,
        ENNReal.ofReal (chartDensity g' p ((extChartAt (𝓡 m) p).symm w)) *
          K.indicator f ((extChartAt (𝓡 m) p).symm w)
        ∂(modelHaar (E := EuclideanSpace ℝ (Fin m))) := by
  have _ : BorelSpace M := ⟨rfl⟩
  let _ : MeasurableSpace (EuclideanSpace ℝ (Fin m)) := borel _
  have _ : BorelSpace (EuclideanSpace ℝ (Fin m)) := ⟨rfl⟩
  rw [riemannianVolumeMeasure_restrict_eq_chartLocalMeasure_restrict g' p hK
    (by rw [← extChartAt_source (I := 𝓡 m)]; exact hKs)]
  rw [← lintegral_indicator hK.measurableSet, chartLocalMeasure_def]
  have hsymm : AEMeasurable (extChartAt (𝓡 m) p).symm
      (((modelHaar (E := EuclideanSpace ℝ (Fin m))).restrict
        (extChartAt (𝓡 m) p).target).withDensity
        (fun y => ENNReal.ofReal (chartDensity g' p ((extChartAt (𝓡 m) p).symm y)))) :=
    (aemeasurable_extChartAt_symm_restrict_target (I := 𝓡 m) p).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [lintegral_map' (hf.indicator hK.measurableSet).aemeasurable hsymm]
  exact lintegral_withDensity_eq_lintegral_mul₀
    (aemeasurable_chartDensity_symm_pullback (I := 𝓡 m) g' p)
    ((hf.indicator hK.measurableSet).comp_aemeasurable
      (aemeasurable_extChartAt_symm_restrict_target (I := 𝓡 m) p))

omit [IsManifold (𝓡 m) ∞ M] in
/-- The Jacobian of `y ↦ s L⁻¹ y`. -/
theorem abs_det_smul_symm (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) {s : ℝ}
    (hs : 0 < s) :
    |(s • (L.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))).det| =
      s ^ m * |(L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)).det|⁻¹ := by
  have h1 : (s • (L.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))).det =
      s ^ m * (L.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)).det := by
    change LinearMap.det (((s • (L.symm : EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m))) : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
        EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) = _
    rw [ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul, finrank_euclideanSpace_fin]
  have h2 : (L.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)).det *
      (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)).det = 1 := by
    change LinearMap.det _ * LinearMap.det _ = 1
    rw [← LinearMap.det_comp]
    have : ((L.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
        EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) ∘ₗ
        ((L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
          EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) = LinearMap.id := by
      ext x; simp
    rw [this, LinearMap.det_id]
  rw [h1, abs_mul, abs_pow, abs_of_pos hs, eq_inv_of_mul_eq_one_left h2, abs_inv]

/-- **Lower integrals over the image of a ball under the blow-up chart.** With
`Φ(y) = e⁻¹(e(p) + √τ L⁻¹ y)`, `‖L w‖² = h_p(w, w)` and `e(p) + √τ L⁻¹ (B̄(0, R))` inside the
chart target: `∫_{Φ(B̄(0, R))} f dg' = (τ^{m/2} / ρ_h(p)) ∫_{B̄(0, R)} ρ_{g'}(Φ y) f(Φ y) dy`. -/
theorem setLIntegral_blowup_image [T2Space M] [SigmaCompactSpace M]
    (g' h : SmoothRiemannianMetric (𝓡 m) M) (p : M)
    (L : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (hL : ∀ w : EuclideanSpace ℝ (Fin m), ‖L w‖ ^ 2 = h.inner p w w) {τ R : ℝ} (hτ : 0 < τ)
    (hT : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
      extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y ∈ (extChartAt (𝓡 m) p).target)
    {f : M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q in (fun y => (extChartAt (𝓡 m) p).symm (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y))
        '' closedBall (0 : EuclideanSpace ℝ (Fin m)) R, f q ∂riemannianVolumeMeasure (𝓡 m) M g' =
      ENNReal.ofReal (τ ^ ((m : ℝ) / 2) / chartDensity h p p) *
        ∫⁻ y in closedBall (0 : EuclideanSpace ℝ (Fin m)) R,
          ENNReal.ofReal (chartDensity g' p ((extChartAt (𝓡 m) p).symm
            (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y))) *
          f ((extChartAt (𝓡 m) p).symm (extChartAt (𝓡 m) p p + Real.sqrt τ • L.symm y)) := by
  set e := extChartAt (𝓡 m) p with he
  set z : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
    fun y => e p + Real.sqrt τ • L.symm y with hz
  set B := closedBall (0 : EuclideanSpace ℝ (Fin m)) R with hB
  set K := (fun y => e.symm (z y)) '' B with hK
  have hfin := chartDensity_mul_setLIntegral_modelHaar h p L hL B
    (fun y => ENNReal.ofReal (chartDensity g' p (e.symm (z y))) * f (e.symm (z y)))
  have _ : BorelSpace M := ⟨rfl⟩
  let _ : MeasurableSpace (EuclideanSpace ℝ (Fin m)) := borel _
  have _ : BorelSpace (EuclideanSpace ℝ (Fin m)) := ⟨rfl⟩
  have hzc : Continuous z := by rw [hz]; fun_prop
  have hKc : IsCompact K :=
    (isCompact_closedBall _ _).image_of_continuousOn
      ((continuousOn_extChartAt_symm p).comp hzc.continuousOn hT)
  have hKs : K ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_target (hT y hy)
  rw [setLIntegral_eq_chart_modelHaar g' p hKc hKs hf]
  have hzB : IsCompact (z '' B) := (isCompact_closedBall _ _).image hzc
  have hzBt : z '' B ⊆ e.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact hT y hy
  have hind : EqOn (fun w => ENNReal.ofReal (chartDensity g' p (e.symm w)) *
      K.indicator f (e.symm w))
      ((z '' B).indicator fun w => ENNReal.ofReal (chartDensity g' p (e.symm w)) * f (e.symm w))
      e.target := by
    intro w hw
    by_cases hwz : w ∈ z '' B
    · obtain ⟨y, hy, rfl⟩ := hwz
      simp only
      rw [indicator_of_mem (show e.symm (z y) ∈ K from ⟨y, hy, rfl⟩),
        indicator_of_mem (show z y ∈ z '' B from ⟨y, hy, rfl⟩)]
    · have hK' : e.symm w ∉ K := by
        rintro ⟨y, hy, hyw⟩
        apply hwz
        refine ⟨y, hy, ?_⟩
        have h' := congrArg e hyw
        simp only at h'
        rwa [e.right_inv (hT y hy), e.right_inv hw] at h'
      simp only
      rw [indicator_of_notMem hwz, indicator_of_notMem hK', mul_zero]
  rw [setLIntegral_congr_fun (measurableSet_extChartAt_target p) hind,
    setLIntegral_indicator hzB.isClosed.measurableSet, inter_eq_left.mpr hzBt]
  have hzd : ∀ y, HasFDerivAt z
      (Real.sqrt τ • (L.symm : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))) y := by
    intro y
    have h1 := ((L.symm : EuclideanSpace ℝ (Fin m) →L[ℝ]
      EuclideanSpace ℝ (Fin m)).hasFDerivAt (x := y)).const_smul (Real.sqrt τ)
    exact h1.const_add (e p)
  have hsq : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hinj : InjOn z B := by
    intro y₁ _ y₂ _ h12
    have h1 := add_left_cancel h12
    have h2 := smul_right_injective _ hsq.ne' h1
    exact L.symm.injective h2
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul (modelHaar (E := EuclideanSpace ℝ (Fin m)))
    measurableSet_closedBall (fun y _ => (hzd y).hasFDerivWithinAt) hinj]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hfin, ← mul_assoc,
    abs_det_smul_symm L hsq]
  congr 1
  have hpow : Real.sqrt τ ^ m = τ ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
    congr 1
    ring
  have hρ0 : 0 < chartDensity h p p := chartDensity_pos h p
    (FiberBundle.mem_baseSet_trivializationAt' p)
  rw [← ENNReal.ofReal_mul (by positivity), hpow]
  congr 1
  field_simp

end RicciFlow.Analysis.Heat.ChartBlowupRescaled
