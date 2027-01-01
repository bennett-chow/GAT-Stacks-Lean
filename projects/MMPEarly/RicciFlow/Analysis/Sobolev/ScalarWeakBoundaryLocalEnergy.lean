/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex - assisted)
-/
import RicciFlow.Analysis.Parabolic.TimeSobolev.MovingMassInitialEnergy
import RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryLocalDual
import RicciFlow.Analysis.Sobolev.ScalarMinimalForm
import RicciFlow.Analysis.Sobolev.ScalarMetricCompactMassDerivative
import Mathlib.MeasureTheory.Measure.Support

/-!
# Initial local energy from the original weak boundary datum

The moving compact mass chain rule and actual dual endpoint recover the initial
localized energy of the same native weak trajectory, without an assumed strong trace.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private lemma shift_preserving (lo hi : ℝ) :
    MeasurePreserving (fun s : ℝ => lo + s) (timeMeasure (hi - lo))
      (volume.restrict (Icc lo hi)) := by
  have h := (measurePreserving_add_right volume lo).restrict_image_emb
    (Homeomorph.addRight lo).isClosedEmbedding.measurableEmbedding (Icc (0 : ℝ) (hi - lo))
  simpa only [timeMeasure, image_add_const_Icc, zero_add, sub_add_cancel, add_comm lo] using h

private lemma unshift_preserving (lo hi : ℝ) :
    MeasurePreserving (fun s : ℝ => s - lo) (volume.restrict (Icc lo hi))
      (timeMeasure (hi - lo)) := by
  have h := (measurePreserving_add_right volume (-lo)).restrict_image_emb
    (Homeomorph.addRight (-lo)).isClosedEmbedding.measurableEmbedding (Icc lo hi)
  rw [image_add_const_Icc] at h
  simpa only [timeMeasure, add_neg_cancel, sub_eq_add_neg] using h


section Shift
variable {X L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup L] [NormedSpace ℝ L]

private lemma shifted_mass_primitive {a b : ℝ} (hab : a < b) (i : X →L[ℝ] L) (hi : DenseRange i)
    (J R : Icc a b → L →L[ℝ] L →L[ℝ] ℝ) (hJ : Continuous J) (hR : Continuous R)
    (hs : ∀ t x y, J t x y = J t y x)
    (hpos : ∀ t x, 0 ≤ J t x x)
    (hd : ∀ t (ht : t ∈ Icc a b),
      HasDerivWithinAt (fun r => J (projIcc a b hab.le r)) (R ⟨t, ht⟩) (Icc a b) t)
    (V : Lp X 2 (volume.restrict (Icc a b))) (q : ℝ → X →L[ℝ] ℝ)
    (w : timeH1 (X →L[ℝ] ℝ) (b - a))
    (hp : w.toFun =ᵐ[timeMeasure (b - a)]
      fun t => (J (projIcc a b hab.le (a + t)) (i (V (a + t)))).comp i)
    (hq : w.deriv =ᵐ[timeMeasure (b - a)] fun t => q (a + t))
    (f₀ : L) (hw₀ : w.toFun 0 = (J ⟨a, le_rfl, hab.le⟩ f₀).comp i) :
    let pt := projIcc a b hab.le
    let E := fun t => J (pt t) (i (V t)) (i (V t))
    let Q := fun t => 2 * q t (V t) - R (pt t) (i (V t)) (i (V t))
    E =ᵐ[volume.restrict (Icc a b)] fun t => J ⟨a, le_rfl, hab.le⟩ f₀ f₀+∫ r in a..t, Q r := by
  dsimp only
  let τ := b - a
  have hτ : 0 < τ := sub_pos.mpr hab
  let pt := projIcc a b hab.le
  let J₀ := fun t : Icc (0 : ℝ) τ => J (pt (a + t))
  let R₀ := fun t : Icc (0 : ℝ) τ => R (pt (a + t))
  let U := ((Lp.memLp V).comp_measurePreserving (shift_preserving a b)).toLp
    (fun t => V (a + t))
  have hU : U =ᵐ[timeMeasure τ] fun t => V (a + t) := MemLp.coeFn_toLp _
  have hJ₀ : Continuous J₀ := hJ.comp (continuous_projIcc.comp
    (continuous_const.add continuous_subtype_val))
  have hR₀ : Continuous R₀ := hR.comp (continuous_projIcc.comp
    (continuous_const.add continuous_subtype_val))
  have hs₀ t x y : J₀ t x y = J₀ t y x := hs _ _ _
  have hd₀ t (ht : t ∈ Icc (0 : ℝ) τ) :
      HasDerivWithinAt (fun r => J₀ (projIcc 0 τ hτ.le r)) (R₀ ⟨t, ht⟩) (Icc 0 τ) t := by
    have hat : a + t ∈ Icc a b := ⟨by linarith [ht.1], by dsimp [τ] at ht; linarith [ht.2]⟩
    have hmap : MapsTo (fun r => a + r) (Icc (0 : ℝ) τ) (Icc a b) := by
      intro r hr
      exact ⟨by linarith [hr.1], by dsimp [τ] at hr; linarith [hr.2]⟩
    have hh := (hd (a + t) hat).scomp t ((hasDerivAt_id t).const_add a).hasDerivWithinAt hmap
    simp only [one_smul] at hh
    have hh' : HasDerivWithinAt (fun r => J (pt (a + r))) (R₀ ⟨t, ht⟩) (Icc 0 τ) t := by
      simpa only [R₀, pt, projIcc_of_mem hab.le hat, Function.comp_def] using hh
    apply hh'.congr_of_mem
    · intro r hr
      simp only [J₀, projIcc_of_mem hτ.le hr]
    · exact ht
  have hp₀ : w.toFun =ᵐ[timeMeasure τ]
      fun t => (J₀ (projIcc 0 τ hτ.le t) (i (U t))).comp i := by
    filter_upwards [hp, hU, ae_restrict_mem measurableSet_Icc] with t hpt hut ht
    rw [hpt, hut]
    simp only [J₀, projIcc_of_mem hτ.le ht, pt]
  obtain ⟨_, _, E, _, hEc, hE, _, hftc, _, _⟩ :=
    exists_moving_mass_energy hτ i J₀ R₀ hJ₀ hR₀ hs₀ hd₀ U w hp₀
  let Q := fun t => 2 * q t (V t) - R (pt t) (i (V t)) (i (V t))
  have hRate : (fun t => 2 * w.deriv t (U t) - R₀ (projIcc 0 τ hτ.le t) (i (U t)) (i (U t)))
      =ᵐ[timeMeasure τ] fun t => Q (a + t) := by
    filter_upwards [hq, hU, ae_restrict_mem measurableSet_Icc] with t hqt hut ht
    rw [hqt, hut]
    simp only [Q, R₀, projIcc_of_mem hτ.le ht]
  have hE' : E =ᵐ[timeMeasure τ]
      fun t => J (pt (a + t)) (i (V (a + t))) (i (V (a + t))) := by
    filter_upwards [hE, hU, ae_restrict_mem measurableSet_Icc] with t het hut ht
    rw [het, hut]
    simp only [J₀, projIcc_of_mem hτ.le ht, pt]
  have hw₀' : w.toFun 0 = (J₀ ⟨0,le_rfl,hτ.le⟩ f₀).comp i := by
    simpa only [J₀, pt, add_zero, projIcc_left] using hw₀
  have hInitial := (moving_mass_energy_initial hτ i hi J₀ R₀ hJ₀ hR₀ hs₀
    (fun t x => hpos _ x) hd₀ U w hp₀ f₀ hw₀' E hEc hE).1
  have he0 : E 0 = J ⟨a, le_rfl, hab.le⟩ f₀ f₀ := by
    simpa only [J₀, pt, add_zero, projIcc_left] using hInitial
  have hh := (unshift_preserving a b).quasiMeasurePreserving.ae_eq_comp hE'
  filter_upwards [hh, ae_restrict_mem measurableSet_Icc] with t het ht
  have ht' : t - a ∈ Icc (0 : ℝ) τ := ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩
  have he := hftc 0 ⟨le_rfl, hτ.le⟩ (t - a) ht'
  have hint : (∫ r in (0 : ℝ)..(t - a),
      2 * w.deriv r (U r) - R₀ (projIcc 0 τ hτ.le r) (i (U r)) (i (U r))) = ∫ r in a..t, Q r := by
    calc
      _ = ∫ r in (0 : ℝ)..(t - a), Q (a + r) := by
        apply intervalIntegral.integral_congr_ae_restrict
        exact ae_mono (Measure.restrict_mono
          (uIoc_subset_uIcc.trans (uIcc_subset_Icc ⟨le_rfl, hτ.le⟩ ht')) le_rfl) hRate
      _ = _ := by
        rw [intervalIntegral.integral_comp_add_left]
        simp only [add_zero, add_sub_cancel]
  rw [hint] at he
  dsimp only [Function.comp_def] at het
  simp only [add_sub_cancel] at het
  rw [← het]
  change E (t - a) = J ⟨a, le_rfl, hab.le⟩ f₀ f₀+∫ r in a..t, Q r
  linarith
end Shift


private lemma primitive_regular {a b : ℝ} (hab : a < b) {Q : ℝ → ℝ}
    (hQ : Integrable Q (volume.restrict (Icc a b))) (c : ℝ) :
    let F := fun t => c+∫ r in a..t, Q r
    AbsolutelyContinuousOnInterval F a b ∧ ContinuousOn F (Icc a b) ∧
    (∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt F (Q t) t) ∧
    (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, F t - F s = ∫ r in s..t, Q r) ∧
    (∀ η : ℝ → ℝ, ContDiff ℝ 1 η →
      Integrable (fun r => deriv η r * F r + η r * Q r) (volume.restrict (Icc a b)) ∧
      (∫ r in Icc a b, deriv η r * F r + η r * Q r) = η b * F b - η a * F a) := by
  dsimp only
  let F := fun t => c+∫ r in a..t, Q r
  have hint : IntervalIntegrable Q volume a b := by
    rw [intervalIntegrable_iff', uIcc_of_le hab.le]
    exact hQ
  have ha : a ∈ uIcc a b := by simp
  have hac : AbsolutelyContinuousOnInterval F a b :=
    ((LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hint.absolutelyContinuousOnInterval_intervalIntegral ha)
  have hFc : ContinuousOn F (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using hac.continuousOn
  have hd : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt F (Q t) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hint.ae_hasDerivAt_integral] with t ht htK
    exact (ht (by simpa only [uIcc_of_le hab.le] using htK) a ha).const_add c
  refine ⟨hac, hFc, hd, ?_, ?_⟩
  · intro s hs t ht
    have hsint : IntervalIntegrable Q volume a s :=
      (intervalIntegrable_iff').mpr (IntegrableOn.mono_set hQ (uIcc_subset_Icc ⟨le_rfl, hab.le⟩ hs))
    have htint : IntervalIntegrable Q volume s t :=
      (intervalIntegrable_iff').mpr (IntegrableOn.mono_set hQ (uIcc_subset_Icc hs ht))
    have h := intervalIntegral.integral_add_adjacent_intervals hsint htint
    linarith
  · intro η hη
    refine ⟨(IntegrableOn.continuousOn_mul hη.continuous_deriv_one.continuousOn
      hFc.integrableOn_Icc isCompact_Icc).add
      (IntegrableOn.continuousOn_mul hη.continuous.continuousOn hQ isCompact_Icc), ?_⟩
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
    calc
      _ = ∫ r in a..b, deriv η r * F r + η r * deriv F r := by
        apply intervalIntegral.integral_congr_ae_restrict
        have hs : uIoc a b ⊆ Icc a b := by
          rw [uIoc_of_le hab.le]
          exact Ioc_subset_Icc_self
        filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) hd] with r hr
        rw [hr.deriv]
      _ = _ := hη.contDiffOn.absolutelyContinuousOnInterval.integral_deriv_mul_eq_sub hac

private lemma time_bilinear_integrable {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {a b : ℝ} (hab : a ≤ b) (B : Icc a b → Y →L[ℝ] Z →L[ℝ] ℝ)
    (hc : ∀ y z, Continuous (fun t => B t y z)) {N : ℝ} (hb : ∀ t, ‖B t‖ ≤ N)
    {f : ℝ → Y} (hf : MemLp f 2 (volume.restrict (Icc a b)))
    {v : ℝ → Z} (hv : MemLp v 2 (volume.restrict (Icc a b))) :
    Integrable (fun r => B (projIcc a b hab r) (f r) (v r))
      (volume.restrict (Icc a b)) := by
  apply integrable_bilinear_of_apply_aestronglyMeasurable _ _ (ae_of_all _ fun r => hb _) hf hv
  intro y z
  exact ((hc y z).comp continuous_projIcc).aestronglyMeasurable

open Bundle Manifold Function
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2 DifferentialGeometry.CheegerGromovCompactness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- The physical manifold carries its native Borel measurable structure. -/
private local instance : MeasurableSpace M := borel M
/-- Compatibility of the physical measurable and topological structures. -/
private local instance : BorelSpace M := ⟨rfl⟩

private lemma energy_bound (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {a b C : ℝ}
    (hb : ∀ t ∈ Icc a b, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (t : Icc a b) :
    ‖scalarMetricFamilyEnergy g₀ g hb t‖ ≤ |Real.sqrt (C ^ Module.finrank ℝ E) * C| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  intro v
  exact ((scalarMetricFamilyForms_bound g₀ g hb t u v).2).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
      (norm_nonneg _))


private lemma energy_time_integrable (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (V : Lp (TensorH1Compl g₀ 0 0) 2 (volume.restrict (Icc lo hi)))
    (Lχ : TensorH1Compl g₀ 0 0 →L[ℝ] TensorH1Compl g₀ 0 0) :
    Integrable (fun r => scalarMetricFamilyEnergy g₀ g hb (projIcc lo hi hlt.le r)
      (V r) (Lχ (V r))) (volume.restrict (Icc lo hi)) := by
  have hec (a b : TensorH1Compl g₀ 0 0) :
      Continuous (fun t : Icc lo hi => scalarMetricFamilyEnergy g₀ g hb t a b) :=
    Continuous.comp (f := fun t : Icc lo hi => (t, (a, b)))
      (scalarMetricFamilyForms_continuous g₀ hg hKD hb).2
      (continuous_id.prodMk continuous_const)
  exact time_bilinear_integrable hlt.le (scalarMetricFamilyEnergy g₀ g hb) hec
    (energy_bound g₀ g hb) (Lp.memLp V) (Lχ.comp_memLp V)

/-- The original compact-test weak boundary datum fixes the localized scalar energy
representative of the same native weak limit, without a supplied strong time trace. -/
theorem scalarWeakBoundaryLocalEnergy
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (ρ : M → ℝ) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) (hρc : HasCompactSupport ρ) :
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let X := TensorH1Compl g₀ 0 0
  let K := Icc lo hi
  let ν := volume.restrict K
  let pt := projIcc lo hi hlt.le
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let T := fun t : K => scalarH1MetricEquiv g₀ (g t) (hb t t.property)
  let e := scalarMetricFamilyEnergy g₀ g hb
  let χ := fun x => ρ x ^ 2
  ∃ A B : ℝ, ∃ hA : 0 ≤ A, ∃ hB : 0 ≤ B,
    ∃ ha : ∀ x, |χ x| ≤ A,
    ∃ hgrad : ∀ x, Real.sqrt (g₀.inner x (gradFun g₀ χ x) (gradFun g₀ χ x)) ≤ B,
    let Lχ := scalarH1Mul g₀ χ (hρ.pow 2) A B hA hB ha hgrad
    ∀ (f₀ : L) (F : Lp L 2 ν) (V : Lp X 2 ν),
      (∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
        let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
        let Pψ := fun r => ∫ x, scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
        let Qψ := fun r => (∫ x, F r x * ψ x ∂μ r) - e (pt r) (V r) b -
          ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
        ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η hi = 0 →
          Integrable (fun r => deriv η r * Pψ r + η r * Qψ r) ν ∧
          (∫ r, deriv η r * Pψ r + η r * Qψ r ∂ν) =
            -η lo * ∫ x, f₀ x * ψ x ∂riemannianVolumeMeasure I M (g lo)) →
      let Energy := fun r => ∫ x, χ x * (scalarH1ToL2 g₀ (V r) x)^2 ∂μ r
      let Load := fun r => ∫ x, F r x * χ x * scalarH1ToL2 g₀ (V r) x ∂μ r
      let Grad := fun r => e (pt r) (V r) (Lχ (V r))
      let Curv := fun r => ∫ x, metricScalarAt (g (pt r)) x * χ x *
        (scalarH1ToL2 g₀ (V r) x)^2 ∂μ r
      let Rate := fun r => 2 * Load r - 2 * Grad r - Curv r
      let Initial := ∫ x, χ x * (f₀ x)^2 ∂riemannianVolumeMeasure I M (g lo)
      Integrable (fun x => χ x * (f₀ x)^2)
        (riemannianVolumeMeasure I M (g lo)) ∧
      (∀ r : ℝ,
        Integrable (fun x => χ x * (scalarH1ToL2 g₀ (V r) x)^2) (μ r) ∧
        Integrable (fun x => F r x * χ x * scalarH1ToL2 g₀ (V r) x) (μ r) ∧
        Integrable (fun x => metricScalarAt (g (pt r)) x * χ x *
          (scalarH1ToL2 g₀ (V r) x)^2) (μ r) ∧
        Integrable (fun x => (g (pt r)).inner x
          (scalarGlobalGradient (g (pt r)) (T (pt r) (V r)) x)
          (scalarGlobalGradient (g (pt r)) (T (pt r) (Lχ (V r))) x)) (μ r) ∧
        Grad r = ∫ x, (g (pt r)).inner x
          (scalarGlobalGradient (g (pt r)) (T (pt r) (V r)) x)
          (scalarGlobalGradient (g (pt r)) (T (pt r) (Lχ (V r))) x) ∂μ r) ∧
      Integrable Energy ν ∧ Integrable Load ν ∧ Integrable Grad ν ∧
      Integrable Curv ν ∧ Integrable Rate ν ∧
      ∃ Z : ℝ → ℝ, AbsolutelyContinuousOnInterval Z lo hi ∧
        ContinuousOn Z K ∧ Z =ᵐ[ν] Energy ∧ Z lo = Initial ∧
        (∀ t ∈ K, 0 ≤ Z t) ∧
        (∀ᵐ r ∂ν, HasDerivAt Z (Rate r) r) ∧
        (∀ s ∈ K, ∀ t ∈ K, Z t - Z s = ∫ r in s..t, Rate r) ∧
        (∀ t ∈ K, Z t + 2 * (∫ r in lo..t, Grad r) =
          Initial + 2 * (∫ r in lo..t, Load r) - ∫ r in lo..t, Curv r) ∧
        (∀ η : ℝ → ℝ, ContDiff ℝ 1 η →
          Integrable (fun r => deriv η r * Energy r + η r * Rate r) ν ∧
          (∫ r, deriv η r * Energy r + η r * Rate r ∂ν) =
            η hi * Z hi - η lo * Initial) ∧
        (∀ z : ℝ → ℝ, ContinuousOn z K → z =ᵐ[ν] Energy → EqOn z Z K)
 := by
  dsimp only
  let χ := fun x => ρ x ^ 2
  have hχ : ContMDiff I 𝓘(ℝ) ∞ χ := hρ.pow 2
  have hχc : HasCompactSupport χ := by
    have he : χ = ρ * ρ := by funext x; exact pow_two _
    rw [he]
    exact hρc.mul_right
  let K := Icc lo hi
  let ν := volume.restrict K
  let L := Lp ℝ 2 (riemannianVolumeMeasure I M g₀)
  let X := TensorH1Compl g₀ 0 0
  let pt := projIcc lo hi hlt.le
  let j := scalarH1ToL2 g₀
  let e := scalarMetricFamilyEnergy g₀ g hb
  obtain ⟨A, B, hA, hB, ha, hgrad, N, hN, hdual⟩ :=
    scalarWeakBoundaryLocalDual g₀ hg hlt hKD hb hpde χ hχ hχc
  refine ⟨A, B, hA, hB, ha, hgrad, ?_⟩
  let Lχ := scalarH1Mul g₀ χ hχ A B hA hB ha hgrad
  obtain ⟨NJ, J, R, hNJ, hJR, hJRB, hJ, hR, hd, _, _, _, _⟩ :=
    scalarMetricCompactMassDerivative g₀ hg hlt hKD hb hpde χ hχ hχc
  have jp (t : K) (f b : L) := (hJR t f b).2.2.1
  have rp (t : K) (f b : L) := (hJR t f b).2.2.2.1
  have hs (t : K) (f b : L) := (hJR t f b).2.2.2.2.1
  have hJc (f b : L) : Continuous (fun t => J t f b) :=
    (hJ.clm_apply continuous_const).clm_apply continuous_const
  have hRc (f b : L) : Continuous (fun t => R t f b) :=
    (hR.clm_apply continuous_const).clm_apply continuous_const
  intro f₀ F V hw
  obtain ⟨p, q, p₀, hpPhys, hp0Phys, _, _, hqPhys, _, hpMem, hqMem, _, _, w, hwp, hwq, hw0, _⟩ :=
    hdual f₀ F V hw
  clear hdual hw hN hNJ
  let Energy := fun r => ∫ x, χ x * (j (V r) x)^2
    ∂riemannianVolumeMeasure I M (g (pt r))
  let Load := fun r => ∫ x, F r x * χ x * j (V r) x
    ∂riemannianVolumeMeasure I M (g (pt r))
  let Grad := fun r => e (pt r) (V r) (Lχ (V r))
  let Curv := fun r => ∫ x, metricScalarAt (g (pt r)) x * χ x * (j (V r) x)^2
    ∂riemannianVolumeMeasure I M (g (pt r))
  let Rate := fun r => 2 * Load r - 2 * Grad r - Curv r
  have hj (r : ℝ) : J (pt r) (j (V r)) (j (V r)) = Energy r := by
    rw [jp]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp only [Energy]; ring
  have hjload (r : ℝ) : J (pt r) (F r) (j (V r)) = Load r := by
    rw [jp]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp only [Load]; ring
  have hrcurv (r : ℝ) : R (pt r) (j (V r)) (j (V r)) = -Curv r := by
    rw [rp]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp only [Curv]; ring
  have hqval (r : ℝ) : q r (V r) = Load r - Grad r - Curv r := by
    rw [(hqPhys r (V r)).2.2.2.2]
    change Load r - Grad r - _ = Load r - Grad r - Curv r
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp only [Curv, j]; ring
  have hRate (r : ℝ) : 2 * q r (V r) - R (pt r) (j (V r)) (j (V r)) = Rate r := by
    rw [hqval, hrcurv]
    dsimp only [Rate]
    ring
  have hjMem : MemLp (fun r => j (V r)) 2 ν := j.comp_memLp V
  have hEnergy : Integrable Energy ν :=
    (time_bilinear_integrable hlt.le J hJc (fun t => (hJRB t).1) hjMem hjMem).congr
      (ae_of_all _ hj)
  have hLoad : Integrable Load ν :=
    (time_bilinear_integrable hlt.le J hJc (fun t => (hJRB t).1) (Lp.memLp F) hjMem).congr
      (ae_of_all _ hjload)
  have hCurv : Integrable Curv ν :=
    (time_bilinear_integrable hlt.le R hRc (fun t => (hJRB t).2) hjMem hjMem).neg.congr
      (ae_of_all _ fun r => by
        change -(R (pt r) (j (V r)) (j (V r))) = Curv r
        rw [hrcurv, neg_neg])
  have hGrad : Integrable Grad ν := energy_time_integrable g₀ hg hlt hKD hb V Lχ
  have hRateInt : Integrable Rate ν := ((hLoad.const_mul 2).sub (hGrad.const_mul 2)).sub hCurv
  have hpw : w.toFun =ᵐ[timeMeasure (hi - lo)]
      fun t => (J (pt (lo + t)) (j (V (lo + t)))).comp j := by
    filter_upwards [hwp.symm] with t ht
    rw [ht]
    ext b
    change p (lo+t) b = J (pt (lo+t)) (j (V (lo+t))) (j b)
    rw [(hpPhys (lo+t) b).2, jp]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp only [j]; ring
  have hpw0 : w.toFun 0 = (J ⟨lo,le_rfl,hlt.le⟩ f₀).comp j := by
    rw [hw0]
    ext b
    rw [(hp0Phys b).2]
    change _ = J ⟨lo,le_rfl,hlt.le⟩ f₀ (j b)
    rw [jp]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp only [j]; ring
  have hpos (t : K) (f : L) : 0 ≤ J t f f := by
    rw [jp]
    apply integral_nonneg
    intro x
    convert sq_nonneg (ρ x * f x) using 1
    dsimp only [χ]
    ring
  have hc := shifted_mass_primitive hlt j (scalarH1ToL2_denseRange g₀)
    J R hJ hR hs hpos hd V q w hpw hwq f₀ hpw0
  let c := J ⟨lo,le_rfl,hlt.le⟩ f₀ f₀
  let Z := fun t => c+∫ r in lo..t, Rate r
  have hZ : Z =ᵐ[ν] Energy := by
    filter_upwards [hc] with t ht
    rw [← hj, ht]
    change (c+∫ r in lo..t, Rate r) = c+∫ r in lo..t,
      2*q r (V r)-R (pt r) (j (V r)) (j (V r))
    congr 1
    apply intervalIntegral.integral_congr
    intro r _
    exact (hRate r).symm
  obtain ⟨hAC,hCont,hDer,hFTC,hIBP⟩ := primitive_regular hlt hRateInt c
  have hInitial : Z lo = ∫ x, χ x * (f₀ x)^2 ∂riemannianVolumeMeasure I M (g lo) := by
    simp only [Z, intervalIntegral.integral_same, add_zero, c, jp]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp only; ring
  have hInitialInt : Integrable (fun x => χ x * (f₀ x)^2)
      (riemannianVolumeMeasure I M (g lo)) := by
    convert (hJR ⟨lo,le_rfl,hlt.le⟩ f₀ f₀).1 using 1
    funext x
    ring
  have hnonneg : ∀ t ∈ K, 0 ≤ Z t := by
    have ha : Z =ᵐ[ν] fun t => max 0 (Z t) := by
      filter_upwards [hZ] with t ht
      have h : 0 ≤ Z t := by rw [ht, ← hj]; exact hpos _ _
      exact (max_eq_right h).symm
    have he := Measure.eqOn_Icc_of_ae_eq volume hlt.ne ha hCont (by fun_prop)
    intro t ht
    rw [he ht]
    exact le_max_left _ _
  refine ⟨hInitialInt, ?_, hEnergy, hLoad, hGrad, hCurv, hRateInt,
    Z, hAC,hCont,hZ,hInitial,hnonneg,hDer,hFTC,?_,?_,?_⟩
  · intro r
    have hE := (hJR (pt r) (j (V r)) (j (V r))).1
    have hC := (hJR (pt r) (j (V r)) (j (V r))).2.1
    refine ⟨?_, (hqPhys r (V r)).1, ?_, (hqPhys r (V r)).2.2.1, (hqPhys r (V r)).2.2.2.1⟩
    · convert hE using 1
      funext x
      ring
    · convert hC using 1
      funext x
      ring
  · intro t ht
    have hf := hFTC lo ⟨le_rfl,hlt.le⟩ t ht
    have hh {f : ℝ → ℝ} (hf : Integrable f ν) : IntervalIntegrable f volume lo t :=
      (intervalIntegrable_iff').mpr (IntegrableOn.mono_set hf
        (uIcc_subset_Icc ⟨le_rfl,hlt.le⟩ ht))
    have he : (∫ r in lo..t, Rate r) =
        2*(∫ r in lo..t, Load r)-2*(∫ r in lo..t, Grad r)-(∫ r in lo..t, Curv r) := by
      change (∫ r in lo..t, 2*Load r-2*Grad r-Curv r) = _
      rw [intervalIntegral.integral_sub ((hh hLoad).const_mul 2 |>.sub ((hh hGrad).const_mul 2))
        (hh hCurv), intervalIntegral.integral_sub ((hh hLoad).const_mul 2)
        ((hh hGrad).const_mul 2), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    change Z t-Z lo = _ at hf
    rw [he,hInitial] at hf
    linarith
  · intro η hη
    obtain ⟨hint,he⟩ := hIBP η hη
    have ha : (fun r => deriv η r * Z r+η r*Rate r) =ᵐ[ν]
        fun r => deriv η r * Energy r+η r*Rate r := by
      filter_upwards [hZ] with r hr
      rw [hr]
    refine ⟨hint.congr ha, ?_⟩
    rw [← integral_congr_ae ha]
    rw [he]
    change η hi * Z hi - η lo * Z lo = _
    rw [hInitial]
  · intro z hz hzE
    exact Measure.eqOn_Icc_of_ae_eq volume hlt.ne (hzE.trans hZ.symm) hz hCont

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
