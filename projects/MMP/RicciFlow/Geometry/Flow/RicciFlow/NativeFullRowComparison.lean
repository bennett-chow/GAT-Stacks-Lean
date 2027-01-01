/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFullRowWeakExcess
import RicciFlow.Geometry.Flow.RicciFlow.NativeEvolutionDomination
import RicciFlow.Geometry.Flow.RicciFlow.ReversedScalarContinuousEnergy

/-! # Scalar comparison with the actual full conjugate row -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

open Function
private lemma compact_norm_bound {Y : Type*} [NormedAddCommGroup Y]
    {f : ℝ → Y} (hc : Continuous f) (hs : HasCompactSupport f) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ t, ‖f t‖ ≤ N := by
  obtain ⟨N, hN⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 N, le_max_left _ _, fun t => ?_⟩
  by_cases ht : t ∈ tsupport f
  · exact (hN t ht).trans (le_max_right _ _)
  · simp only [image_eq_zero_of_notMem_tsupport ht, norm_zero]
    exact le_max_left _ _

private lemma weak_identity_of_nonneg {T : ℝ} {F Q : ℝ → ℝ}
    (hF : Integrable F (timeMeasure T)) (hQ : Integrable Q (timeMeasure T))
    (hw : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
      tsupport η ⊆ Ioo (0 : ℝ) T → (∀ t, 0 ≤ η t) →
      (∫ t, deriv η t * F t ∂timeMeasure T) = -(∫ t, η t * Q t ∂timeMeasure T))
    {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ioo (0 : ℝ) T) :
    (∫ t, deriv η t * F t ∂timeMeasure T) = -(∫ t, η t * Q t ∂timeMeasure T) := by
  obtain ⟨O, hO, hηO, hOT, hOc⟩ :=
    exists_open_between_and_isCompact_closure hηc isOpen_Ioo hηs
  obtain ⟨κ, hκ, hκrange, hκsupp, hκone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (1 : ℕ∞)) hO (isClosed_tsupport η) hηO
  have hκc : HasCompactSupport κ := by
    change IsCompact (closure (support κ))
    rwa [hκsupp]
  have hκs : tsupport κ ⊆ Ioo (0 : ℝ) T := by
    change closure (support κ) ⊆ _
    rwa [hκsupp]
  obtain ⟨C, hC, hCb⟩ := compact_norm_bound hη.continuous hηc
  let ξ := fun t => C * κ t
  have hξ : ContDiff ℝ 1 ξ := contDiff_const.mul hκ
  have hξc : HasCompactSupport ξ := hκc.mul_left
  have hξs : tsupport ξ ⊆ Ioo (0 : ℝ) T :=
    (tsupport_mul_subset_right (f := fun _ : ℝ => C) (g := κ)).trans hκs
  have hξpos t : 0 ≤ ξ t := mul_nonneg hC (hκrange (mem_range_self t)).1
  have hsumpos t : 0 ≤ η t + ξ t := by
    by_cases ht : t ∈ tsupport η
    · have he := (hκone t).mp ht
      have hh := hCb t
      rw [Real.norm_eq_abs] at hh
      dsimp only [ξ]
      rw [he, mul_one]
      linarith [neg_abs_le (η t)]
    · rw [image_eq_zero_of_notMem_tsupport ht, zero_add]
      exact hξpos t
  have hsum := hw (fun t => η t + ξ t) (hη.add hξ) (hηc.add hξc)
    ((tsupport_add _ _).trans (union_subset hηs hξs)) hsumpos
  have hξw := hw ξ hξ hξc hξs hξpos
  have hiF : Integrable (fun t => deriv η t * F t) (timeMeasure T) :=
    IntegrableOn.continuousOn_mul hη.continuous_deriv_one.continuousOn hF isCompact_Icc
  have hiξF : Integrable (fun t => deriv ξ t * F t) (timeMeasure T) :=
    IntegrableOn.continuousOn_mul hξ.continuous_deriv_one.continuousOn hF isCompact_Icc
  have hiQ : Integrable (fun t => η t * Q t) (timeMeasure T) :=
    IntegrableOn.continuousOn_mul hη.continuous.continuousOn hQ isCompact_Icc
  have hiξQ : Integrable (fun t => ξ t * Q t) (timeMeasure T) :=
    IntegrableOn.continuousOn_mul hξ.continuous.continuousOn hQ isCompact_Icc
  have hd t : deriv (fun t => η t + ξ t) t = deriv η t + deriv ξ t :=
    deriv_add (hη.differentiable (by norm_num) t) (hξ.differentiable (by norm_num) t)
  simp_rw [hd, add_mul] at hsum
  rw [integral_add hiF hiξF, integral_add hiQ hiξQ] at hsum
  linarith

private lemma scalar_ac_of_weak {T : ℝ} (hT : 0 < T) {F Q : ℝ → ℝ}
    (hF : Integrable F (timeMeasure T)) (hQ : Integrable Q (timeMeasure T))
    (hw : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
      tsupport η ⊆ Ioo (0 : ℝ) T →
      (∫ t, deriv η t*F t ∂timeMeasure T) = -(∫ t, η t*Q t ∂timeMeasure T)) :
    ∃ E : ℝ → ℝ, AbsolutelyContinuousOnInterval E 0 T ∧
      ContinuousOn E (Icc 0 T) ∧ E =ᵐ[timeMeasure T] F ∧
      (∀ᵐ t ∂timeMeasure T, HasDerivAt E (Q t) t) ∧
      (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
        E t-E s = ∫ r in s..t, Q r) ∧
      (∀ η : ℝ → ℝ, ContDiff ℝ 1 η →
        Integrable (fun r => deriv η r*F r+η r*Q r) (timeMeasure T) ∧
        (∫ r, deriv η r*F r+η r*Q r ∂timeMeasure T) = η T*E T-η 0*E 0) ∧
      (∀ z : ℝ → ℝ, ContinuousOn z (Icc 0 T) → z =ᵐ[timeMeasure T] F →
        EqOn z E (Icc 0 T)) := by
  have hFI : IntegrableOn F (Icc (0 : ℝ) T) := hF
  have hQI : IntegrableOn Q (Icc (0 : ℝ) T) := hQ
  obtain ⟨c, hc⟩ := weakDeriv_primitive hT (hFI.mono_set Ioo_subset_Icc_self)
    (hQI.mono_set Ioo_subset_Icc_self) (fun η hη hηc hηs => by
      simpa only [smul_eq_mul, Measure.restrict_congr_set Ioo_ae_eq_Icc, timeMeasure] using
        hw η (hη.of_le (by norm_num)) hηc hηs)
  let E := fun t => c+∫ r in (0 : ℝ)..t, Q r
  have hEq : E =ᵐ[timeMeasure T] F := by
    simpa only [Measure.restrict_congr_set Ioo_ae_eq_Icc, timeMeasure] using hc.symm
  have hint : IntervalIntegrable Q volume 0 T := by
    rw [intervalIntegrable_iff', uIcc_of_le hT.le]
    exact hQI
  have h0 : (0 : ℝ) ∈ uIcc 0 T := by simp
  have hac : AbsolutelyContinuousOnInterval E 0 T :=
    ((LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hint.absolutelyContinuousOnInterval_intervalIntegral h0)
  have hEc : ContinuousOn E (Icc (0 : ℝ) T) := by
    simpa only [uIcc_of_le hT.le] using hac.continuousOn
  have hd : ∀ᵐ t ∂timeMeasure T, HasDerivAt E (Q t) t := by
    rw [timeMeasure, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hint.ae_hasDerivAt_integral] with t ht htK
    exact (ht (by simpa only [uIcc_of_le hT.le] using htK) 0 h0).const_add c
  refine ⟨E, hac, hEc, hEq, hd, ?_, ?_, ?_⟩
  · intro s hs t ht
    have hsint : IntervalIntegrable Q volume 0 s :=
      (intervalIntegrable_iff').mpr (hQI.mono_set (uIcc_subset_Icc ⟨le_rfl, hT.le⟩ hs))
    have htint : IntervalIntegrable Q volume s t :=
      (intervalIntegrable_iff').mpr (hQI.mono_set (uIcc_subset_Icc hs ht))
    dsimp only [E]
    have h := intervalIntegral.integral_add_adjacent_intervals hsint htint
    linarith
  · intro η hη
    have hiF : Integrable (fun r => deriv η r*F r) (timeMeasure T) :=
      IntegrableOn.continuousOn_mul hη.continuous_deriv_one.continuousOn hFI isCompact_Icc
    have hiQ : Integrable (fun r => η r*Q r) (timeMeasure T) :=
      IntegrableOn.continuousOn_mul hη.continuous.continuousOn hQI isCompact_Icc
    refine ⟨hiF.add hiQ, ?_⟩
    change (∫ r in Icc (0 : ℝ) T, deriv η r*F r+η r*Q r) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
    calc
      _ = ∫ r in (0 : ℝ)..T, deriv η r*E r+η r*deriv E r := by
        apply intervalIntegral.integral_congr_ae_restrict
        have hs : uIoc (0 : ℝ) T ⊆ Icc 0 T := by
          rw [uIoc_of_le hT.le]
          exact Ioc_subset_Icc_self
        filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) hEq,
          ae_mono (Measure.restrict_mono hs le_rfl) hd] with r he hr
        rw [he, hr.deriv]
      _ = _ := hη.contDiffOn.absolutelyContinuousOnInterval.integral_deriv_mul_eq_sub hac
  · intro z hz hzF
    exact Measure.eqOn_Icc_of_ae_eq volume hT.ne (hzF.trans hEq.symm) hz hEc

private lemma zero_of_energy_rate {T K : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    (F Q : ℝ → ℝ) (hF : ContinuousOn F (Icc 0 T)) (hQ : Integrable Q (timeMeasure T))
    (h0 : F 0 = 0) (hpos : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ F t)
    (hrate : ∀ᵐ t ∂timeMeasure T, Q t ≤ K * F t)
    (hFTC : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, F t - F s = ∫ r in s..t, Q r) :
    ∀ t ∈ Icc (0 : ℝ) T, F t = 0 := by
  have hh := energy_and_dissipation_le_exp hT hK F (fun _ => 0) Q hF
    (integrable_zero _ _ _) hQ (ae_of_all _ fun _ => le_rfl)
    (by simpa only [mul_zero, add_zero] using hrate) (hFTC 0 ⟨le_rfl, hT.le⟩)
  intro t ht
  apply le_antisymm _ (hpos t ht)
  simpa only [intervalIntegral.integral_zero, mul_zero, add_zero, h0, zero_mul] using hh t ht

private lemma zero_excess_of_signed_identity {T K : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    (E : Icc (0 : ℝ) T → ℝ) (EE f R : ℝ → ℝ)
    (hE : Continuous E) (h0 : E ⟨0, le_rfl, hT.le⟩ = 0) (hpos : ∀ t, 0 ≤ E t)
    (hEq : (fun t => E (projIcc 0 T hT.le t)) =ᵐ[timeMeasure T] EE)
    (hEE : Integrable EE (timeMeasure T)) (hf : Integrable f (timeMeasure T))
    (hR : Integrable R (timeMeasure T))
    (hrate : ∀ᵐ t ∂timeMeasure T, 2 * f t - R t ≤ K * EE t)
    (hw : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
      tsupport η ⊆ Ioo (0 : ℝ) T → (∀ t, 0 ≤ η t) →
      (∫ t, deriv η t * EE t ∂timeMeasure T) +
        2 * (∫ t, η t * f t ∂timeMeasure T) - (∫ t, η t * R t ∂timeMeasure T) = 0) :
    ∀ t, E t = 0 := by
  let Q := fun t => 2 * f t - R t
  have hQ : Integrable Q (timeMeasure T) := (hf.const_mul 2).sub hR
  have hweak : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
      tsupport η ⊆ Ioo (0 : ℝ) T →
      (∫ t, deriv η t * EE t ∂timeMeasure T) = -(∫ t, η t * Q t ∂timeMeasure T) := by
    apply weak_identity_of_nonneg hEE hQ
    intro η hη hηc hηs hηpos
    have hiF : Integrable (fun t => η t * f t) (timeMeasure T) :=
      IntegrableOn.continuousOn_mul hη.continuous.continuousOn hf isCompact_Icc
    have hiR : Integrable (fun t => η t * R t) (timeMeasure T) :=
      IntegrableOn.continuousOn_mul hη.continuous.continuousOn hR isCompact_Icc
    have he : (fun t => η t * Q t) = (fun t => 2 * (η t * f t) - η t * R t) := by
      funext t
      dsimp only [Q]
      ring
    rw [he, integral_sub (hiF.const_mul 2) hiR, integral_const_mul]
    linarith only [hw η hη hηc hηs hηpos]
  obtain ⟨G, _hAC, _hc, _ha, _hd, hFTC, _hip, heq⟩ := scalar_ac_of_weak hT hEE hQ hweak
  let F := fun t => E (projIcc 0 T hT.le t)
  have hFc : ContinuousOn F (Icc (0 : ℝ) T) :=
    (hE.comp continuous_projIcc).continuousOn
  have hFG := heq F hFc hEq
  have hF0 : F 0 = 0 := by simpa only [F, projIcc_of_mem hT.le ⟨le_rfl, hT.le⟩] using h0
  have hFpos : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ F t := fun t _ => hpos _
  have hFrate : ∀ᵐ t ∂timeMeasure T, Q t ≤ K * F t := by
    filter_upwards [hrate, hEq] with t ht he
    exact ht.trans_eq (congrArg (K * ·) he.symm)
  have hFtc : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      F t - F s = ∫ r in s..t, Q r := by
    intro s hs t ht
    rw [hFG hs, hFG ht]
    exact hFTC s hs t ht
  have hz := zero_of_energy_rate hT hK F Q hFc hQ hF0 hFpos hFrate hFtc
  intro t
  simpa only [F, projIcc_of_mem hT.le t.property] using hz t t.property


omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] in
private lemma compact_time_value_bound {J : Set ℝ} {f : ℝ × M → ℝ}
    (hf : ContinuousOn f (J ×ˢ (univ : Set M))) {K : Set M} (hK : IsCompact K)
    {a b : ℝ} (hab : Icc a b ⊆ J) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (t : Icc a b) x, x ∈ K → |f (t, x)| ≤ A := by
  obtain ⟨A, hA⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (hf.mono (prod_mono hab (subset_univ K)))
  refine ⟨max A 0, le_max_right _ _, fun t x hx => ?_⟩
  exact (show |f (t, x)| ≤ A from by
    simpa only [Real.norm_eq_abs] using hA (t, x) ⟨t.property, hx⟩).trans (le_max_left _ _)


private lemma finite_open_volume (g : SmoothRiemannianMetric I M)
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) [SigmaCompactSpace U] :
    IsFiniteMeasure (riemannianVolumeMeasure I U (g.restrictOpen U)) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let : IsFiniteMeasure ((riemannianVolumeMeasure I M g).restrict U) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hUK).trans_lt hK.measure_lt_top).ne
  have hm := map_riemannianVolumeMeasure_restrictOpen g U
  let : IsFiniteMeasure (Measure.map (Subtype.val : U → M)
      (riemannianVolumeMeasure I U (g.restrictOpen U))) := hm.symm ▸ inferInstance
  exact Measure.isFiniteMeasure_of_map continuous_subtype_val.measurable.aemeasurable

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E]
    [IsManifold I ∞ M] in
private lemma barrier_bounded_continuous {J : Set ℝ} (hJ : IsOpen J)
    {f : ℝ × M → ℝ} (hf : ContinuousOn f (J ×ˢ (univ : Set M)))
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) {a b : ℝ} (hab : Icc a b ⊆ J)
    (A : ℝ) (ha : ∀ (t : Icc a b) x, x ∈ K → |f (t, x)| ≤ A) :
    ∃ B : Icc a b → BoundedContinuousFunction U ℝ,
      Continuous B ∧ ∀ t x, B t x = f (t, (x : M)) := by
  have hs (t : Icc a b) : Continuous (fun x : U => f (t, (x : M))) := by
    exact hf.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      (fun x => ⟨hab t.property, mem_univ _⟩)
  let B : Icc a b → BoundedContinuousFunction U ℝ := fun t =>
    BoundedContinuousFunction.mkOfBound ⟨_, hs t⟩ (2 * A) (fun x y => by
      change |f (t, (x : M)) - f (t, (y : M))| ≤ 2 * A
      exact (abs_sub _ _).trans (by linarith [ha t x (hUK x.property), ha t y (hUK y.property)]))
  refine ⟨B, ?_, fun _ _ => rfl⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : ∀ᶠ r in 𝓝 (t : ℝ), ∀ x ∈ K, |f (r, x) - f (t, x)| < ε / 2 := by
    apply hK.eventually_forall_of_forall_eventually
    intro x _
    have hn := (hJ.prod isOpen_univ).mem_nhds (show ((t : ℝ), x) ∈ J ×ˢ univ from
      ⟨hab t.property, trivial⟩)
    have hd : ContinuousAt (fun p : ℝ × M => |f p - f (t, p.2)|) ((t : ℝ), x) := by
      have hslice : Continuous (fun y : M => f (t, y)) :=
        hf.comp_continuous (continuous_const.prodMk continuous_id)
          (fun y => ⟨hab t.property, mem_univ y⟩)
      exact (((hf _ ⟨hab t.property, trivial⟩).continuousAt hn).sub
        (hslice.comp continuous_snd).continuousAt).abs
    exact hd.eventually (gt_mem_nhds (by simpa using half_pos hε))
  have het := continuous_subtype_val.continuousAt.tendsto.eventually he
  filter_upwards [het] with r hr
  exact ((BoundedContinuousFunction.dist_le (by positivity : 0 ≤ ε / 2)).mpr
    (fun x => by change |f (r, (x : M)) - f (t, (x : M))| ≤ ε / 2
                 exact (hr x (hUK x.property)).le)).trans_lt
      (half_lt_self hε)


private lemma scalar_mass_h1 (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (t : K) (a b : TensorH1Compl q 0 0) :
    scalarL2MetricFamilyMass q g hb t (scalarH1ToL2 q a) (scalarH1ToL2 q b) =
      scalarMetricFamilyMass q g hb t a b := by
  rw [(scalarL2MetricFamilyMass_pair q g hb t _ _).2]
  change _ = ⟪scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) a),
    scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) b)⟫_ℝ
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(scalarH1MetricEquiv_ae q (g t) (hb t t.property) a).2,
    (scalarH1MetricEquiv_ae q (g t) (hb t t.property) b).2] with x ha hb
  simp only [Real.inner_apply, ha, hb]


omit [I.Boundaryless] in
private lemma volume_ac (q h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q h C) :
    riemannianVolumeMeasure I M h ≪ riemannianVolumeMeasure I M q :=
  Measure.absolutelyContinuous_of_le_smul (volumeMeasure_le q h
    (zero_lt_one.trans_le hb.1) (fun x v => (hb.2 x (mem_univ x) v).2))

private lemma native_forms_continuity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C : ℝ}
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
 :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let K := Icc (0 : ℝ) T
    Continuous (fun p : K × (TensorH1Compl q 0 0 × TensorH1Compl q 0 0) =>
      scalarMetricFamilyMass q g hb p.1 p.2.1 p.2.2) ∧
    Continuous (fun p : K × (TensorH1Compl q 0 0 × TensorH1Compl q 0 0) =>
      scalarMetricFamilyEnergy q g hb p.1 p.2.1 p.2.2) := by
  intro q g K
  let Drev : RealTimeInterval :=
    { carrier := {t : ℝ | c - t ∈ D.carrier}
      regular := {t : ℝ | c - t ∈ D.regular}
      initial := c - D.initial
      initial_mem := by
        change c - (c - D.initial) ∈ D.carrier
        simpa only [sub_sub_cancel] using D.initial_mem
      regular_subset := fun _ ht => D.regular_subset ht
      regular_isOpen := D.regular_isOpen.preimage (continuous_const.sub continuous_id)
      regular_mem_nhds := by
        intro t ht
        exact (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
          (D.regular_mem_nhds ht) }
  have hg : MetricFamilySmoothOn Drev g :=
    hS.smoothMetric.comp_time (contDiff_const.sub contDiff_id).contDiffOn
      (continuous_const.sub continuous_id).continuousOn
      (fun _ ht => ht) (fun _ ht => ht)
  exact scalarMetricFamilyForms_continuous q hg hreg hb


private lemma curvature_integral_lower_bound
    {Y : Type*} [MeasurableSpace Y] (μ : Measure Y) (φ f : Y → ℝ) (k : ℝ)
    (hi : Integrable (fun x => f x * f x) μ)
    (hr : Integrable (fun x => φ x * (f x * f x)) μ)
    (hb : ∀ x, -k ≤ φ x) :
    -k * (∫ x, f x * f x ∂μ) ≤ ∫ x, φ x * (f x * f x) ∂μ := by
  have hh := integral_mono (hi.const_mul (-k)) hr
    (fun x => mul_le_mul_of_nonneg_right (hb x) (mul_self_nonneg (f x)))
  rwa [integral_const_mul] at hh


private lemma time_diagonal_integrable
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T L : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    (e : Icc (0 : ℝ) T → X →L[ℝ] X →L[ℝ] ℝ)
    (hc : Continuous (fun p : Icc (0 : ℝ) T × (X × X) => e p.1 p.2.1 p.2.2))
    (hb : ∀ t a b, ‖e t a b‖ ≤ L * ‖a‖ * ‖b‖)
    (W : ℝ → X) (hW : MemLp W 2 (timeMeasure T)) :
    Integrable (fun t => e (projIcc 0 T hT.le t) (W t) (W t)) (timeMeasure T) := by
  have hec (a b : X) : Continuous (fun t => e t a b) :=
    hc.comp ((continuous_id : Continuous (fun t : Icc (0 : ℝ) T => t)).prodMk
      (continuous_const (y := (a, b))))
  have heb (t : Icc (0 : ℝ) T) : ‖e t‖ ≤ L :=
    ContinuousLinearMap.opNorm_le_bound₂ _ hL (hb t)
  exact integrable_bilinear_of_apply_aestronglyMeasurable
    (fun t => e (projIcc 0 T hT.le t))
    (fun a b => ((hec a b).comp (continuous_projIcc (h := hT.le))).aestronglyMeasurable)
    (ae_of_all _ fun t => heb (projIcc 0 T hT.le t)) hW hW

private lemma full_row_l2_curve (q₀ : SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : IsOpen J) (f : ℝ × M → ℝ)
    (hf : ContinuousOn f (J ×ˢ (univ : Set M)))
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) [SigmaCompactSpace U] {T : ℝ} (hab : Icc 0 T ⊆ J) :
    ∃ β : Icc 0 T → Lp ℝ 2 (riemannianVolumeMeasure I U (q₀.restrictOpen U)),
      Continuous β ∧ ∀ t, β t =ᵐ[riemannianVolumeMeasure I U (q₀.restrictOpen U)]
        (fun x : U => f (t, (x : M))) := by
  let : IsFiniteMeasure (riemannianVolumeMeasure I U (q₀.restrictOpen U)) :=
    finite_open_volume q₀ hK U hUK
  obtain ⟨A, _hA, ha⟩ := compact_time_value_bound hf hK hab
  obtain ⟨β, hβ, hβval⟩ := barrier_bounded_continuous hJ hf hK U hUK hab A ha
  let μ := riemannianVolumeMeasure I U (q₀.restrictOpen U)
  refine ⟨fun t => BoundedContinuousFunction.toLp 2 μ ℝ (β t),
    (BoundedContinuousFunction.toLp 2 μ ℝ).continuous.comp hβ, ?_⟩
  intro t
  filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 μ ℝ (β t)] with x hx
  exact hx.trans (hβval t x)


private lemma continuous_excess_energy (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {T C : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc 0 T, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hJc : Continuous (fun p : Icc (0 : ℝ) T ×
        (Lp ℝ 2 (riemannianVolumeMeasure I M q) × Lp ℝ 2 (riemannianVolumeMeasure I M q)) =>
      scalarL2MetricFamilyMass q g hb p.1 p.2.1 p.2.2))
    (κ : ℝ → M → ℝ) (β : Icc 0 T → Lp ℝ 2 (riemannianVolumeMeasure I M q))
    (hβc : Continuous β)
    (hβ : ∀ t, β t =ᵐ[riemannianVolumeMeasure I M q] κ t)
    (v : Icc 0 T → Lp ℝ 2 (riemannianVolumeMeasure I M q)) (hvc : Continuous v)
    (W : ℝ → TensorH1Compl q 0 0)
    (hWs : ∀ᵐ t ∂timeMeasure T, scalarH1ToL2 q (W t) =ᵐ[riemannianVolumeMeasure I M q]
      fun x => max (v (projIcc 0 T hT.le t) x - κ (projIcc 0 T hT.le t) x) 0)
    (h0 : ∀ᵐ x ∂riemannianVolumeMeasure I M q, v ⟨0, le_rfl, hT.le⟩ x ≤ κ 0 x) :
    ∃ E : Icc 0 T → ℝ, Continuous E ∧ E ⟨0, le_rfl, hT.le⟩ = 0 ∧
      (∀ t, 0 ≤ E t) ∧
      ((fun t => E (projIcc 0 T hT.le t)) =ᵐ[timeMeasure T]
        fun t => scalarMetricFamilyMass q g hb (projIcc 0 T hT.le t) (W t) (W t)) ∧
      ∀ t : Icc 0 T, E t = 0 →
        (∀ᵐ x ∂riemannianVolumeMeasure I M q, v t x ≤ κ t x) ∧
        (∀ᵐ x ∂riemannianVolumeMeasure I M (g t), v t x ≤ κ t x) := by
  let pt := projIcc 0 T hT.le
  let j := scalarH1ToL2 q
  let J := scalarL2MetricFamilyMass q g hb
  let w := fun t => Lp.posPart (v t - β t)
  have hwc : Continuous w := Lp.continuous_posPart.comp (hvc.sub hβc)
  have hwp (t : Icc 0 T) : w t =ᵐ[riemannianVolumeMeasure I M q]
      (fun x => max (v t x - κ t x) 0) := by
    filter_upwards [Lp.coeFn_posPart (v t - β t), Lp.coeFn_sub (v t) (β t), hβ t]
      with x hp hd hβx
    rw [show w t = Lp.posPart (v t - β t) from rfl, hp, hd]
    simp only [Pi.sub_apply, hβx]
  have hw0 : w ⟨0, le_rfl, hT.le⟩ = 0 := by
    apply Lp.ext
    filter_upwards [hwp ⟨0, le_rfl, hT.le⟩, h0,
      Lp.coeFn_zero ℝ 2 (riemannianVolumeMeasure I M q)] with x hwx h0x hz
    rw [hwx, max_eq_right (sub_nonpos.mpr h0x), hz]
    rfl
  let E := fun t => J t (w t) (w t)
  have hp : Continuous (fun t : Icc (0 : ℝ) T => (t, (w t, w t))) :=
    (continuous_id : Continuous (fun t : Icc (0 : ℝ) T => t)).prodMk (hwc.prodMk hwc)
  have hE : Continuous E := by
    simpa only [E, J, Function.comp_def] using hJc.comp hp
  have hE0 : E ⟨0, le_rfl, hT.le⟩ = 0 := by simp only [E, hw0, map_zero]
  have hpos (t : Icc 0 T) : 0 ≤ E t := by
    rw [show E t = J t (w t) (w t) from rfl, (scalarL2MetricFamilyMass_pair q g hb t _ _).2]
    exact integral_nonneg (fun x => mul_self_nonneg (w t x))
  let EE := fun t => scalarMetricFamilyMass q g hb (pt t) (W t) (W t)
  have hEq : (fun t => E (pt t)) =ᵐ[timeMeasure T] EE := by
    filter_upwards [hWs] with t hwt
    have he : w (pt t) = j (W t) := Lp.ext ((hwp (pt t)).trans hwt.symm)
    change J (pt t) (w (pt t)) (w (pt t)) = _
    rw [he, scalar_mass_h1]
  refine ⟨E, hE, hE0, hpos, hEq, ?_⟩
  intro t ht
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ (fun x => mul_self_nonneg (w t x)))
    (scalarL2MetricFamilyMass_pair q g hb t (w t) (w t)).1).mp
      ((scalarL2MetricFamilyMass_pair q g hb t (w t) (w t)).2.symm.trans ht)
  have hp := (volume_ac q (g t) (hb t t.property)).ae_eq (hwp t)
  have hdom : ∀ᵐ x ∂riemannianVolumeMeasure I M (g t), v t x ≤ κ t x := by
    filter_upwards [hz, hp] with x hx hp'
    rw [hp'] at hx
    have he : max (v t x - κ t x) 0 = 0 :=
      sq_eq_zero_iff.mp (by simpa only [pow_two, Pi.zero_apply] using hx)
    exact sub_nonpos.mp ((le_max_left _ _).trans_eq he)
  exact ⟨hdom.filter_mono (volume_ac (g t) q (metricUniformEquivalentOn_symm
    (hb t t.property))).ae_le, hdom⟩


private lemma comparison_of_excess (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {T C A KS : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc 0 T, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hKS : 0 ≤ KS) (hSc : ∀ t ∈ Icc 0 T, ∀ x, |metricScalarAt (g t) x| ≤ KS)
    (hEc : Continuous (fun p : Icc (0 : ℝ) T × (TensorH1Compl q 0 0 × TensorH1Compl q 0 0) =>
      scalarMetricFamilyEnergy q g hb p.1 p.2.1 p.2.2))
    (hJc : Continuous (fun p : Icc (0 : ℝ) T ×
        (Lp ℝ 2 (riemannianVolumeMeasure I M q) × Lp ℝ 2 (riemannianVolumeMeasure I M q)) =>
      scalarL2MetricFamilyMass q g hb p.1 p.2.1 p.2.2))
    (R : Icc 0 T → Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M q) →L[ℝ] ℝ)
    (hR : ∀ (t : Icc 0 T) f b,
      Integrable (fun x => metricScalarAt (g t) x * (f x * b x))
        (riemannianVolumeMeasure I M (g t)) ∧
      R t f b = ∫ x, metricScalarAt (g t) x * (f x * b x)
        ∂riemannianVolumeMeasure I M (g t))
    (hRc : Continuous (fun p : Icc (0 : ℝ) T ×
        (Lp ℝ 2 (riemannianVolumeMeasure I M q) × Lp ℝ 2 (riemannianVolumeMeasure I M q)) =>
      R p.1 p.2.1 p.2.2)) (hA : 1 ≤ A)
    (hRB : ∀ t x y, |R t x y| ≤ A * ‖x‖ * ‖y‖)
    (κ : ℝ → M → ℝ) (β : Icc 0 T → Lp ℝ 2 (riemannianVolumeMeasure I M q))
    (hβc : Continuous β)
    (hβ : ∀ t, β t =ᵐ[riemannianVolumeMeasure I M q] κ t)
    (v : Icc 0 T → Lp ℝ 2 (riemannianVolumeMeasure I M q)) (hvc : Continuous v)
    (W : ℝ → TensorH1Compl q 0 0) (hW : MemLp W 2 (timeMeasure T))
    (hWs : ∀ᵐ t ∂timeMeasure T, scalarH1ToL2 q (W t) =ᵐ[riemannianVolumeMeasure I M q]
      fun x => max (v (projIcc 0 T hT.le t) x - κ (projIcc 0 T hT.le t) x) 0)
    (h0 : ∀ᵐ x ∂riemannianVolumeMeasure I M q, v ⟨0, le_rfl, hT.le⟩ x ≤ κ 0 x)
    (hw : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
      tsupport η ⊆ Ioo 0 T → (∀ t, 0 ≤ η t) →
      (∫ t, deriv η t * scalarMetricFamilyMass q g hb (projIcc 0 T hT.le t) (W t) (W t)
        ∂timeMeasure T) =
        2 * (∫ t, η t * scalarMetricFamilyEnergy q g hb (projIcc 0 T hT.le t) (W t) (W t)
          ∂timeMeasure T) +
        (∫ t, η t * (∫ x, metricScalarAt (g (projIcc 0 T hT.le t)) x *
          (scalarH1ToL2 q (W t) x * scalarH1ToL2 q (W t) x)
            ∂riemannianVolumeMeasure I M (g (projIcc 0 T hT.le t))) ∂timeMeasure T)) :
    ∀ t : Icc 0 T,
      (∀ᵐ x ∂riemannianVolumeMeasure I M q, v t x ≤ κ t x) ∧
      (∀ᵐ x ∂riemannianVolumeMeasure I M (g t), v t x ≤ κ t x) := by
  let pt := projIcc 0 T hT.le
  let j := scalarH1ToL2 q
  let EE := fun t => scalarMetricFamilyMass q g hb (pt t) (W t) (W t)
  let d := fun t => scalarMetricFamilyEnergy q g hb (pt t) (W t) (W t)
  let r := fun t => R (pt t) (j (W t)) (j (W t))
  obtain ⟨E, hE, hE0, hpos, hEq, hdom⟩ :=
    continuous_excess_energy q g hT hb hJc κ β hβc hβ v hvc W hWs h0
  have hEE : Integrable EE (timeMeasure T) := by
    have hi : Integrable (fun t => E (pt t)) (timeMeasure T) :=
      ((hE.comp continuous_projIcc).continuousOn).integrableOn_Icc
    exact hi.congr hEq
  have hC : 0 < C := zero_lt_one.trans_le (hb 0 ⟨le_rfl, hT.le⟩).1
  have hd : Integrable d (timeMeasure T) :=
    time_diagonal_integrable hT (mul_nonneg (Real.sqrt_nonneg _) hC.le)
      (scalarMetricFamilyEnergy q g hb) hEc
      (fun t a b => (scalarMetricFamilyForms_bound q g hb t a b).2) W hW
  have hr : Integrable r (timeMeasure T) :=
    time_diagonal_integrable hT (zero_le_one.trans hA) R hRc
      (fun t a b => by simpa only [Real.norm_eq_abs] using hRB t a b)
      (fun t => j (W t)) (j.comp_memLp' hW)
  have hRate : ∀ᵐ t ∂timeMeasure T, 2 * (-d t) - r t ≤ KS * EE t := by
    filter_upwards with t
    have hh := curvature_integral_lower_bound (riemannianVolumeMeasure I M (g (pt t)))
      (metricScalarAt (g (pt t))) (j (W t)) KS
      (scalarL2MetricFamilyMass_pair q g hb (pt t) _ _).1
      (hR (pt t) (j (W t)) (j (W t))).1
      (fun x => (abs_le.mp (hSc (pt t) (pt t).property x)).1)
    rw [← (scalarL2MetricFamilyMass_pair q g hb (pt t) _ _).2,
      scalar_mass_h1, ← (hR (pt t) (j (W t)) (j (W t))).2] at hh
    have hn := (scalarMetricFamilyForms_norm q g hb (pt t) (W t)).2.1
    change -KS * EE t ≤ r t at hh
    change 0 ≤ d t at hn
    linarith
  have hweak : ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
      tsupport η ⊆ Ioo 0 T → (∀ t, 0 ≤ η t) →
      (∫ t, deriv η t * EE t ∂timeMeasure T) +
        2 * (∫ t, η t * (-d t) ∂timeMeasure T) -
          (∫ t, η t * r t ∂timeMeasure T) = 0 := by
    intro η hη hηc hηs hηn
    have hh := hw η hη hηc hηs hηn
    have heq : (fun t => η t * r t) = (fun t => η t *
        (∫ x, metricScalarAt (g (pt t)) x * (j (W t) x * j (W t) x)
          ∂riemannianVolumeMeasure I M (g (pt t)))) := by
      funext t
      rw [show r t = R (pt t) (j (W t)) (j (W t)) from rfl, (hR _ _ _).2]
    rw [heq]
    simp only [mul_neg, integral_neg]
    change (∫ t, deriv η t * EE t ∂timeMeasure T) =
      2 * (∫ t, η t * d t ∂timeMeasure T) + _ at hh
    linarith only [hh]
  have hzero := zero_excess_of_signed_identity hT hKS E EE (fun t => -d t) r
    hE hE0 hpos hEq hEE hd.neg hr hRate hweak
  exact fun t => hdom t (hzero t)

theorem exists_native_open_full_row_comparison {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := (S.family.metric c).restrictOpen U
    let g := fun t => (S.family.metric (c - t)).restrictOpen U
    let κ : ℝ → C^∞⟮I, U; ℝ⟯ := fun t =>
      ⟨fun x : U => k (c - t) (x : M), (k (c - t)).contMDiff.comp contMDiff_subtype_val⟩
    let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
    ∃ (C : ℝ) (hb : ∀ t ∈ Icc 0 T,
      MetricUniformEquivalentOn (univ : Set U) q (g t) C),
      ∀ (V : timeL2 (TensorH1Compl q 0 0) T)
        (p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T),
        (p.toFun =ᵐ[timeMeasure T] fun t => scalarMetricFamilyMass q g hb (pt t) (V t)) →
        (p.deriv =ᵐ[timeMeasure T] fun t => -scalarMetricFamilyEnergy q g hb (pt t) (V t)) →
        ∀ v : Icc 0 T → Lp ℝ 2 (riemannianVolumeMeasure I U q),
          Continuous v →
          ((fun t => v (pt t)) =ᵐ[timeMeasure T] fun t => scalarH1ToL2 q (V t)) →
          (∀ᵐ x ∂riemannianVolumeMeasure I U q, v ⟨0, le_rfl, hT.le⟩ x ≤ κ 0 x) →
          ∀ t : Icc 0 T,
            (∀ᵐ x ∂riemannianVolumeMeasure I U q, v t x ≤ κ t x) ∧
            (∀ᵐ x ∂riemannianVolumeMeasure I U (g t), v t x ≤ κ t x) := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _σ q g κ pt
  obtain ⟨C, hb, F, hF, hchain⟩ :=
    exists_native_open_full_row_weak_excess S hS k hk hpos hheat hK U hUK hT hreg
  let JT := (fun t : ℝ => c - t) '' Icc (0 : ℝ) T
  have hJT : IsCompact JT := isCompact_Icc.image (continuous_const.sub continuous_id)
  have hJD : JT ⊆ D.regular := by
    rintro s ⟨t, ht, rfl⟩
    exact hreg t ht
  obtain ⟨KS, hKS, hcurv⟩ := hS.smoothMetric.exists_uniform_open_metric_curvature_bounds
    hJT hJD hK (S.family.metric c)
  have hSc : ∀ t ∈ Icc 0 T, ∀ x : U, |metricScalarAt (g t) x| ≤ KS :=
    fun t ht x => (hcurv U hUK (c - t) ⟨t, ht, rfl⟩ x).2.2
  obtain ⟨R, hR, _hH1, hRc, _hFTC, _hd, A, hA, hAB, hLip⟩ :=
    reversed_scalarL2_mass_variation (solutionOnRestrictOpen S U)
      (isSolutionOn_restrictOpen S hS U) hT (zero_le_one.trans hKS) hreg hb hSc
  let J := scalarL2MetricFamilyMass q g hb
  have hJ : Continuous J := by
    have hl : LipschitzWith ⟨A, zero_le_one.trans hA⟩ J := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      simpa only [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs,
        NNReal.coe_mk] using! hLip t s
    exact hl.continuous
  have hJc : Continuous (fun p : Icc (0 : ℝ) T ×
      (Lp ℝ 2 (riemannianVolumeMeasure I U q) × Lp ℝ 2 (riemannianVolumeMeasure I U q)) =>
      J p.1 p.2.1 p.2.2) :=
    ((hJ.comp continuous_fst).clm_apply continuous_snd.fst).clm_apply continuous_snd.snd
  let Jrev : Set ℝ := {t | c - t ∈ D.regular}
  have hJrev : IsOpen Jrev := D.regular_isOpen.preimage (continuous_const.sub continuous_id)
  have hrev : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (c - p.1, p.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have hrow : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k (c - p.1) p.2) (Jrev ×ˢ (univ : Set M)) :=
    hk.comp hrev.contMDiffOn (fun p hp => ⟨hp.1, mem_univ _⟩)
  obtain ⟨β, hβc, hβ⟩ := full_row_l2_curve (S.family.metric c) hJrev
    (fun p : ℝ × M => k (c - p.1) p.2) hrow.continuousOn hK U hUK hreg
  refine ⟨C, hb, ?_⟩
  intro V p hp hpd v hvc hva h0
  have hW := (hchain V).1
  have hw := (hchain V).2 p hp hpd
  apply comparison_of_excess q g hT hb (zero_le_one.trans hKS) hSc
    (native_forms_continuity (solutionOnRestrictOpen S U)
      (isSolutionOn_restrictOpen S hS U) hreg hb).2 hJc R hR hRc hA
    (fun t a b => (hAB t a b).2.1) (fun t x => κ t x) β hβc hβ v hvc
    (fun t => F (pt t, V t)) hW _ h0
  · intro η hη hηc hηs hηn
    exact (hw η hη hηc hηs hηn).2.2.2
  · filter_upwards [hva] with t ht
    change scalarH1ToL2 q (F (pt t, V t)) =ᵐ[riemannianVolumeMeasure I U q]
      (fun x => max (v (pt t) x - κ (pt t) x) 0)
    rw [ht]
    exact hF (pt t) (V t)

end DifferentialGeometry.PDE.RicciFlow
