/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex - assisted)
-/
import RicciFlow.Analysis.Parabolic.TimeSobolev.MovingMassEnergy
import RicciFlow.Analysis.Sobolev.ScalarMetricCompactMassDerivative
import Mathlib.MeasureTheory.Measure.Support

/-!
# Physical local energy for scalar weak evolution

The moving compact mass chain rule gives scalar energy representatives for the
same native weak trajectory. Compact mass need not be coercive or invertible.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private lemma initial_eq_of_ae {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ} {l : ℝ}
    (hf : ContinuousWithinAt f (Icc a b) a)
    (hg : Tendsto g (𝓝[Icc a b] a) (𝓝 l))
    (he : f =ᵐ[volume.restrict (Icc a b)] g) : f a = l := by
  let ν := volume.restrict (Icc a b)
  let S := {t : ℝ | t ∈ Icc a b ∧ f t = g t}
  have hS : S ∈ ae ν := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, he] with t ht heq
    exact ⟨ht, heq⟩
  have hsupp : a ∈ ν.support := by
    have hi : Ioo a b ⊆ ν.support := by
      intro t ht
      apply Measure.interior_inter_support
      constructor
      · simpa only [interior_Icc] using ht
      · rw [Measure.support_eq_univ]
        exact mem_univ _
    have hcl : closure (Ioo a b) ⊆ ν.support := closure_minimal hi Measure.isClosed_support
    apply hcl
    rw [closure_Ioo hab.ne]
    exact ⟨le_rfl, hab.le⟩
  have hcl : a ∈ closure S :=
    Measure.support_subset_of_isClosed isClosed_closure
      (Filter.mem_of_superset hS subset_closure) hsupp
  have := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hsK : S ⊆ Icc a b := fun _ ht => ht.1
  have hf' := hf.tendsto.mono_left (nhdsWithin_mono a hsK)
  have hg' := hg.mono_left (nhdsWithin_mono a hsK)
  apply tendsto_nhds_unique hf'
  apply hg'.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ht.2.symm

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

private lemma bilinear_initial_tendsto {a b : ℝ} (hab : a < b)
    (J : Icc a b → L →L[ℝ] L →L[ℝ] ℝ) (hJ : Continuous J)
    (u : Icc a b → L) (f₀ : L)
    (hu : Tendsto u (𝓝 (⟨a, le_rfl, hab.le⟩ : Icc a b)) (𝓝 f₀)) :
    Tendsto (fun r => J (projIcc a b hab.le r)
      (u (projIcc a b hab.le r)) (u (projIcc a b hab.le r)))
      (𝓝[Icc a b] a) (𝓝 (J ⟨a, le_rfl, hab.le⟩ f₀ f₀)) := by
  have hpt : Tendsto (projIcc a b hab.le) (𝓝[Icc a b] a)
      (𝓝 (⟨a, le_rfl, hab.le⟩ : Icc a b)) := by
    have hh := (continuous_projIcc (h := hab.le)).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Icc a b) (a := a))
    simpa only [projIcc_left] using hh
  have hu₀ := hu.comp hpt
  have hJ₀ := (hJ.tendsto (⟨a, le_rfl, hab.le⟩ : Icc a b)).comp hpt
  have hev : Continuous (fun v : (L →L[ℝ] L →L[ℝ] ℝ) × (L × L) => v.1 v.2.1 v.2.2) :=
    (continuous_fst.clm_apply continuous_snd.fst).clm_apply continuous_snd.snd
  exact hev.continuousAt.tendsto.comp (hJ₀.prodMk_nhds (hu₀.prodMk_nhds hu₀))

private lemma shifted_mass_primitive {a b : ℝ} (hab : a < b) (i : X →L[ℝ] L)
    (J R : Icc a b → L →L[ℝ] L →L[ℝ] ℝ) (hJ : Continuous J) (hR : Continuous R)
    (hs : ∀ t x y, J t x y = J t y x)
    (hd : ∀ t (ht : t ∈ Icc a b),
      HasDerivWithinAt (fun r => J (projIcc a b hab.le r)) (R ⟨t, ht⟩) (Icc a b) t)
    (V : Lp X 2 (volume.restrict (Icc a b))) (q : ℝ → X →L[ℝ] ℝ)
    (w : timeH1 (X →L[ℝ] ℝ) (b - a))
    (hp : w.toFun =ᵐ[timeMeasure (b - a)]
      fun t => (J (projIcc a b hab.le (a + t)) (i (V (a + t)))).comp i)
    (hq : w.deriv =ᵐ[timeMeasure (b - a)] fun t => q (a + t)) :
    let pt := projIcc a b hab.le
    let E := fun t => J (pt t) (i (V t)) (i (V t))
    let Q := fun t => 2 * q t (V t) - R (pt t) (i (V t)) (i (V t))
    ∃ c : ℝ, E =ᵐ[volume.restrict (Icc a b)] fun t => c+∫ r in a..t, Q r := by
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
  obtain ⟨_, _, E, _, _, hE, _, hftc, _, _⟩ :=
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
  refine ⟨E 0, ?_⟩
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
  change E (t - a) = E 0+∫ r in a..t, Q r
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

private lemma regular_rep_of_primitive {a b : ℝ} (hab : a < b) {Q Energy : ℝ → ℝ}
    (hQ : Integrable Q (volume.restrict (Icc a b))) {c l : ℝ}
    (hE : (fun t => c + ∫ r in a..t, Q r) =ᵐ[volume.restrict (Icc a b)] Energy)
    (hlim : Tendsto Energy (𝓝[Icc a b] a) (𝓝 l)) :
    ∃ F : ℝ → ℝ, AbsolutelyContinuousOnInterval F a b ∧ ContinuousOn F (Icc a b) ∧
      F =ᵐ[volume.restrict (Icc a b)] Energy ∧ F a = l ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt F (Q t) t) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, F t - F s = ∫ r in s..t, Q r) ∧
      (∀ η : ℝ → ℝ, ContDiff ℝ 1 η →
        Integrable (fun r => deriv η r * Energy r + η r * Q r)
          (volume.restrict (Icc a b)) ∧
        (∫ r in Icc a b, deriv η r * Energy r + η r * Q r) = η b * F b - η a * F a) ∧
      (∀ z : ℝ → ℝ, ContinuousOn z (Icc a b) →
        z =ᵐ[volume.restrict (Icc a b)] Energy → EqOn z F (Icc a b)) := by
  obtain ⟨hAC, hCont, hDer, hFTC, hIBP⟩ := primitive_regular hab hQ c
  refine ⟨_, hAC, hCont, hE, initial_eq_of_ae hab (hCont a ⟨le_rfl, hab.le⟩) hlim hE,
    hDer, hFTC, ?_, ?_⟩
  · intro η hη
    have hh := hIBP η hη
    have he : (fun r => deriv η r * (c + ∫ s in a..r, Q s) + η r * Q r)
        =ᵐ[volume.restrict (Icc a b)] fun r => deriv η r * Energy r + η r * Q r := by
      filter_upwards [hE] with r hr
      rw [hr]
    exact ⟨hh.1.congr he, (integral_congr_ae he.symm).trans hh.2⟩
  · intro z hz hzE
    exact Measure.eqOn_Icc_of_ae_eq volume hab.ne (hzE.trans hE.symm) hz hCont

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

/-- The same native scalar weak evolution has a localized physical energy
representative, with the actual Ricci moving - volume correction and initial value. -/
theorem scalarWeakEvolutionLocalEnergy
    (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (hpde : ∀ t ∈ Icc lo hi, ∀ (x : M) (v w : TangentSpace I x),
      HasDerivAt (fun r => (g r).inner x v w) (-2 * ricciTensor (g t) x v w) t)
    (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hχc : HasCompactSupport χ) :
  let μ₀ := riemannianVolumeMeasure I M g₀
  let L := Lp ℝ 2 μ₀
  let X := TensorH1Compl g₀ 0 0
  let K := Icc lo hi
  let ν := volume.restrict K
  let pt := projIcc lo hi hlt.le
  let s₀ : K := ⟨lo, le_rfl, hlt.le⟩
  let μ := fun r => riemannianVolumeMeasure I M (g (pt r))
  let T := fun t : K => scalarH1MetricEquiv g₀ (g t) (hb t t.property)
  let e := scalarMetricFamilyEnergy g₀ g hb
  ∃ A B : ℝ, ∃ hA : 0 ≤ A, ∃ hB : 0 ≤ B,
    ∃ ha : ∀ x, |χ x| ≤ A,
    ∃ hgrad : ∀ x, Real.sqrt (g₀.inner x (gradFun g₀ χ x) (gradFun g₀ χ x)) ≤ B,
    let Lχ := scalarH1Mul g₀ χ hχ A B hA hB ha hgrad
    ∀ (f₀ : L) (F : Lp L 2 ν) (V : Lp X 2 ν) (u : K → L),
      (∀ b : L, Continuous (fun t => ⟪u t, b⟫_ℝ)) →
      u s₀ = f₀ → Tendsto u (𝓝 s₀) (𝓝 f₀) →
      (fun r => u (pt r)) =ᵐ[ν] (fun r => scalarH1ToL2 g₀ (V r)) →
      (∀ (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ),
        let b := smoothToTensorH1Compl g₀ 0 0 ⟨SmoothCcTensor.ofScalar g₀ ψ hψ hψc⟩
        let Pψ := fun r => ∫ x, u (pt r) x * ψ x ∂μ r
        let Qψ := fun r => (∫ x, F r x * ψ x ∂μ r) - e (pt r) (V r) b-
          ∫ x, metricScalarAt (g (pt r)) x * scalarH1ToL2 g₀ (V r) x * ψ x ∂μ r
        ∀ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η →
          tsupport η ⊆ Ioo lo hi →
          Integrable (fun r => deriv η r * Pψ r + η r * Qψ r) ν ∧
          (∫ r, deriv η r * Pψ r + η r * Qψ r ∂ν) = 0) →
      let Energy := fun r => ∫ x, χ x * (u (pt r) x)^2 ∂μ r
      let Load := fun r => ∫ x, F r x * χ x * scalarH1ToL2 g₀ (V r) x ∂μ r
      let Grad := fun r => e (pt r) (V r) (Lχ (V r))
      let Curv := fun r => ∫ x, metricScalarAt (g (pt r)) x * χ x*
        (scalarH1ToL2 g₀ (V r) x)^2 ∂μ r
      let Rate := fun r => 2 * Load r - 2 * Grad r - Curv r
      (∀ r : ℝ,
        Integrable (fun x => χ x * (u (pt r) x)^2) (μ r) ∧
        Integrable (fun x => F r x * χ x * scalarH1ToL2 g₀ (V r) x) (μ r) ∧
        Integrable (fun x => metricScalarAt (g (pt r)) x * χ x*
          (scalarH1ToL2 g₀ (V r) x)^2) (μ r) ∧
        Integrable (fun x => (g (pt r)).inner x
          (scalarGlobalGradient (g (pt r)) (T (pt r) (V r)) x)
          (scalarGlobalGradient (g (pt r)) (T (pt r) (Lχ (V r))) x)) (μ r) ∧
        Grad r = ∫ x, (g (pt r)).inner x
          (scalarGlobalGradient (g (pt r)) (T (pt r) (V r)) x)
          (scalarGlobalGradient (g (pt r)) (T (pt r) (Lχ (V r))) x) ∂μ r) ∧
      Integrable Energy ν ∧ Integrable Load ν ∧ Integrable Grad ν ∧
      Integrable Curv ν ∧ Integrable Rate ν ∧
      ∃ Eχ : ℝ → ℝ, AbsolutelyContinuousOnInterval Eχ lo hi ∧
        ContinuousOn Eχ K ∧ Eχ =ᵐ[ν] Energy ∧
        Eχ lo = ∫ x, χ x * (f₀ x)^2 ∂riemannianVolumeMeasure I M (g lo) ∧
        (∀ᵐ r ∂ν, HasDerivAt Eχ (Rate r) r) ∧
        (∀ a ∈ K, ∀ b ∈ K, Eχ b - Eχ a = ∫ r in a..b, Rate r) ∧
        (∀ η : ℝ → ℝ, ContDiff ℝ 1 η →
          Integrable (fun r => deriv η r * Energy r + η r * Rate r) ν ∧
          (∫ r, deriv η r * Energy r + η r * Rate r ∂ν) = η hi * Eχ hi - η lo * Eχ lo) ∧
        (∀ z : ℝ → ℝ, ContinuousOn z K → z =ᵐ[ν] Energy → EqOn z Eχ K) := by
  dsimp only
  let K := Icc lo hi
  let ν := volume.restrict K
  let L := Lp ℝ 2 (riemannianVolumeMeasure I M g₀)
  let X := TensorH1Compl g₀ 0 0
  let pt := projIcc lo hi hlt.le
  let j := scalarH1ToL2 g₀
  let e := scalarMetricFamilyEnergy g₀ g hb
  obtain ⟨A, B, hA, hB, ha, hgrad, N, hN, hdual⟩ :=
    scalarWeakEvolutionLocalDual g₀ hg hlt hKD hb χ hχ hχc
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
  intro f₀ F V u huc _hinit hu0 hae hw
  obtain ⟨p, q, hpPhys, _, _, hqPhys, _, hpMem, hqMem, _, _, w, hwp, hwq, _, _, _⟩ :=
    hdual F V u huc hae hw
  clear hdual hw huc _hinit hN hNJ
  let Energy := fun r => ∫ x, χ x * (u (pt r) x)^2
    ∂riemannianVolumeMeasure I M (g (pt r))
  let Load := fun r => ∫ x, F r x * χ x * j (V r) x
    ∂riemannianVolumeMeasure I M (g (pt r))
  let Grad := fun r => e (pt r) (V r) (Lχ (V r))
  let Curv := fun r => ∫ x, metricScalarAt (g (pt r)) x * χ x * (j (V r) x)^2
    ∂riemannianVolumeMeasure I M (g (pt r))
  let Rate := fun r => 2 * Load r - 2 * Grad r - Curv r
  have hj (r : ℝ) : J (pt r) (u (pt r)) (u (pt r)) = Energy r := by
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
  have huMem : MemLp (fun r => u (pt r)) 2 ν := hjMem.ae_eq hae.symm
  have hEnergy : Integrable Energy ν :=
    (time_bilinear_integrable hlt.le J hJc (fun t => (hJRB t).1) huMem huMem).congr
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
    have hae' := (shift_preserving lo hi).quasiMeasurePreserving.ae_eq_comp hae
    filter_upwards [hae', ae_restrict_mem measurableSet_Icc] with t ht htK
    change u (pt (lo + t)) = j (V (lo + t)) at ht
    rw [hwp t htK]
    ext b
    change p (pt (lo + t)) b = J (pt (lo + t)) (j (V (lo + t))) (j b)
    rw [(hpPhys (pt (lo + t)) b).2, ht, jp]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp only [j]; ring
  obtain ⟨c, hc⟩ := shifted_mass_primitive hlt j J R hJ hR hs hd V q w hpw hwq
  let Eχ := fun t => c+∫ r in lo..t, Rate r
  have hEχ : Eχ =ᵐ[ν] Energy := by
    filter_upwards [hc, hae] with t hct hat
    rw [← hj, hat]
    rw [hct]
    change (c+∫ r in lo..t, Rate r) = c+∫ r in lo..t,
      2 * q r (V r) - R (pt r) (j (V r)) (j (V r))
    congr 1
    apply intervalIntegral.integral_congr
    intro r _
    exact (hRate r).symm
  have hlim : Tendsto Energy (𝓝[K] lo)
      (𝓝 (J ⟨lo, le_rfl, hlt.le⟩ f₀ f₀)) :=
    (bilinear_initial_tendsto hlt J hJ u f₀ hu0).congr' (Eventually.of_forall hj)
  obtain ⟨E₁, hAC, hCont, hE₁, hInitial, hDer, hFTC, hIBP, hUnique⟩ :=
    regular_rep_of_primitive hlt hRateInt hEχ hlim
  have hInitial' : E₁ lo = ∫ x, χ x * (f₀ x)^2 ∂riemannianVolumeMeasure I M (g lo) := by
    rw [hInitial, jp]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp only; ring
  refine ⟨?_, hEnergy, hLoad, hGrad, hCurv, hRateInt, E₁, hAC, hCont, hE₁, hInitial', hDer, hFTC,
    hIBP, hUnique⟩
  · intro r
    have hE := (hJR (pt r) (u (pt r)) (u (pt r))).1
    have hC := (hJR (pt r) (j (V r)) (j (V r))).2.1
    refine ⟨?_, (hqPhys r (V r)).1, ?_, (hqPhys r (V r)).2.2.1, (hqPhys r (V r)).2.2.2.1⟩
    · convert hE using 1
      funext x
      ring
    · convert hC using 1
      funext x
      ring

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
