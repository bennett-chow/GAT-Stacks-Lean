/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SelfsimilarPotentialTime
import RicciFlow.Bamler.Structure.WeightedScalarTraceError
import RicciFlow.Bamler.Structure.SelfsimilarExponentialMass

/-! # Weighted ordinary time derivative of the scaled kernel potential

Bamler III, arXiv:2009.03243v2, `eq_partialt_f_W` with the exponential
weight retained. The ordinary derivative is the c=1 scalar-trace error
plus a scalar-curvature term controlled by actual static Ricci energy.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual weighted ordinary potential-time error on the original closed band,
with its explicit vanishing coefficient and homogeneous radius factor. -/
theorem IsAlmostSelfsimilar.weighted_scaled_potential_time_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r α Y : ℝ} {p : M}
    (hss : IsAlmostSelfsimilar S K T δ r p) (hst : IsAlmostStatic S K T δ r p)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 2)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p) :
    let W := pointedNashEntropy S.base.metric K (T - r ^ 2) T p
    let F := fun t => ∫ x,
      |deriv (fun s => (T - s) * (kernelPotential S.base.metric K s T p x - W)) t| *
        Real.exp (α * kernelPotential S.base.metric K t T p x)
      ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        (weightedScalarSolitonError (Module.finrank ℝ E) Y δ / ε +
          weightedTraceSolitonError (Module.finrank ℝ E) Y ε δ +
          Real.sqrt ((Module.finrank ℝ E : ℝ) * δ) *
            Real.sqrt (Real.exp ((Module.finrank ℝ E : ℝ) + 1) / ε) / ε) * r ^ 2 := by
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T p t
  let N : ℝ := Module.finrank ℝ E
  let U := r ^ 2 / ε
  let M0 := Real.exp (N + 1)
  let W := pointedNashEntropy g K (T - r ^ 2) T p
  let B := fun t x =>
    perelmanDifferentialBracket (g t) (T - t) (kernelPotential g K t T p) x - W
  let Z := fun t x => kernelSolitonTrace g K t T p x
  let R := fun t x => metricScalarAt (g t) x
  let C := fun t x => normSq0S (g t) x 2 (metricRicciAt (g t) x)
  let D := fun t x => Z t x - (T - t) * R t x - B t x
  let w := fun t x => Real.exp (α * kernelPotential g K t T p x)
  let A := fun t => ∫ x, |B t x - Z t x| * w t x ∂ν t
  let Q := fun t => ∫ x, Real.sqrt (C t x) * w t x ∂ν t
  let G := fun t => ∫ x, |D t x| * w t x ∂ν t
  let F := fun t => ∫ x, |deriv (fun q =>
    (T - q) * (kernelPotential g K q T p x - W)) t| * w t x ∂ν t
  change IntegrableOn F (Icc s d) ∧ (∫ t in s..d, F t) ≤ _
  have hδ := hss.epsilon_pos
  have hr := hss.radius_pos
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hU : 0 ≤ U := div_nonneg (sq_nonneg r) hε.1.le
  have hδε : δ < ε := by linarith only [hsmall, hε.1]
  have hs : splittingStart T δ r < s :=
    sub_lt_sub_left (mul_lt_mul_of_pos_right
      ((inv_lt_inv₀ hε.1 hδ).mpr hδε) (sq_pos_of_pos hr)) T
  have hd : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε.le (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hs.le hd
  have ho := splitting_time_order (T := T) hε.1 hε.2 hr
  have hsd : s ≤ d := ho.1.le
  have has : a ≤ s := ha.trans hs.le
  have htime : Icc s d ⊆ Ioo a T :=
    fun t ht => ⟨(ha.trans_lt hs).trans_le ht.1, ht.2.trans_lt ho.2⟩
  have htimec := htime.trans Ioo_subset_Icc_self
  have hcarrier : Icc s d ⊆ J.carrier :=
    (Icc_subset_Icc hs.le ho.2.le).trans hss.time_domain
  have hmetric := hg.contMDiffOn.mono
    (prod_mono (htimec.trans (Icc_subset_Icc le_rfl hTb)) Subset.rfl)
  have hBc : ContinuousOn (Function.uncurry B) (Icc s d ×ˢ univ) :=
    (kernelPotential_bracket_contMDiffOn_closed_band hK hg has ho.2 hTb p).continuousOn.sub
      continuousOn_const
  have hZc : ContinuousOn (Function.uncurry Z) (Icc s d ×ˢ univ) :=
    (kernelSolitonTrace_contMDiffOn_closed_band hK hg has ho.2 hTb p).continuousOn
  have hRc : ContinuousOn (Function.uncurry R) (Icc s d ×ˢ univ) :=
    (contMDiffOn_scalar_of_joint_metric_normed g hmetric).continuousOn
  have hRic : tensor0SFamilyContinuousOnSet 2 (Icc s d)
      (fun t x => metricRicciAt (g t) x) := by
    simpa only [SolutionOn.ricci, SolutionFamily.ricci_apply, SolutionFamily.ricciAt,
      SolutionOn.family] using hS.ricciCont.mono hcarrier
  have hCc : ContinuousOn (Function.uncurry C) (Icc s d ×ˢ univ) :=
    continuousOn_normSq0S_family g (fun t x => metricRicciAt (g t) x)
      (hS.smoothMetric.metricTensor_cont.mono hcarrier) hRic
  have hC0 (t : ℝ) (x : M) : 0 ≤ C t x := normSq0S_nonneg _ _ _ _
  have hDc : ContinuousOn (Function.uncurry D) (Icc s d ×ˢ univ) :=
    (hZc.sub ((continuousOn_const.sub continuousOn_fst).mul hRc)).sub hBc
  have hfc := (kernelPotential_contMDiffOn_earlier hK hTb p).continuousOn.mono
    (prod_mono (htime.trans Ioo_subset_Ico_self) Subset.rfl)
  have hwc : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hfc)
  have hw0 (t : ℝ) (x : M) : 0 ≤ w t x := (Real.exp_pos _).le
  have hderiv (t : ℝ) (ht : t ∈ Icc s d) (x : M) :
      deriv (fun q => (T - q) * (kernelPotential g K q T p x - W)) t = D t x := by
    have hf := kernelPotential_earlier_hasDerivAt S hS hflow hg hK (htime ht) hTb p x
    have hh := (((hasDerivAt_id t).const_sub T).mul (hf.sub_const W)).deriv
    change deriv (fun q => (T - q) * (kernelPotential g K q T p x - W)) t = _ at hh
    rw [hh]
    dsimp only [D, Z, R, B, g, kernelSolitonTrace, perelmanDifferentialBracket,
      sliceLaplacian, id_eq]
    field_simp [(sub_pos.mpr (htime ht).2).ne']
    ring
  have heq (t : ℝ) (ht : t ∈ Icc s d) : F t = G t := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => congrArg (fun v => |v| * w t x) (hderiv t ht x))
  have hGc : ContinuousOn G (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt ho.2))
      hTb p htimec _ (hDc.abs.mul hwc)
  have hFi : IntegrableOn F (Icc s d) :=
    IntegrableOn.congr_fun hGc.integrableOn_Icc (fun t ht => (heq t ht).symm)
      measurableSet_Icc
  have hoδ := splitting_time_order (T := T) hδ hss.epsilon_lt_one hr
  have hK' := hK.restrict hg ha (hoδ.1.trans hoδ.2) hTb
  have hg' := hg.mono ha hTb
  have hA := hss.weighted_scalar_trace_error_integrable_and_le hS hK' hg' le_rfl le_rfl
    ((Ioo_subset_Ioo ha le_rfl).trans hflow) hss.time_domain hε hsmall hα hanchor 1
  simp only [abs_one, one_mul] at hA
  change IntegrableOn A (Icc s d) ∧ r⁻¹ ^ 2 * (∫ t in Icc s d, A t) ≤
    ε⁻¹ * weightedScalarSolitonError (Module.finrank ℝ E) Y δ +
      weightedTraceSolitonError (Module.finrank ℝ E) Y ε δ at hA
  have hAb : (∫ t in s..d, A t) ≤
      (weightedScalarSolitonError (Module.finrank ℝ E) Y δ / ε +
        weightedTraceSolitonError (Module.finrank ℝ E) Y ε δ) * r ^ 2 := by
    have hh := hA.2
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hsd] at hh
    have hh' := mul_le_mul_of_nonneg_right hh (sq_nonneg r)
    convert hh' using 1 <;> field_simp [hr.ne']
  have htwoα : 2 * α ∈ Icc (0 : ℝ) (1 / 2) := by
    have hh := (le_div_iff₀ (show 0 < 5120 * (N + 2) by positivity)).mp hα.2
    refine ⟨by linarith only [hα.1], ?_⟩
    nlinarith only [hh, mul_nonneg hN hα.1]
  have hw2 (t : ℝ) (x : M) : w t x ^ 2 = Real.exp ((2 * α) * kernelPotential g K t T p x) := by
    dsimp only [w]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hmass (t : ℝ) (ht : t ∈ Icc s d) : (∫ x, w t x ^ 2 ∂ν t) ≤ M0 := by
    simp_rw [hw2]
    exact hss.integral_exp_potential_le hS hK hg ha hTb hflow hδε.le htwoα ht
  have hw2c : ContinuousOn (fun z : ℝ × M => w z.1 z.2 ^ 2) (Icc s d ×ˢ univ) :=
    hwc.pow 2
  have hVc := hK.continuousOn_conjugate_moving_integral hg
    (has.trans_lt (hsd.trans_lt ho.2)) hTb p htimec (fun (t : ℝ) (x : M) => w t x ^ 2) hw2c
  have hVi : IntervalIntegrable (fun t => ∫ x, w t x ^ 2 ∂ν t) volume s d :=
    hVc.intervalIntegrable_of_Icc (μ := volume) hsd
  have hlen : d - s ≤ U := by
    dsimp only [d, s, splittingStart, splittingEnd, U]
    rw [div_eq_mul_inv]
    nlinarith only [mul_nonneg hε.1.le (sq_nonneg r)]
  have hVb : (∫ t in s..d, ∫ x, w t x ^ 2 ∂ν t) ≤ U * M0 := by
    have hh := intervalIntegral.integral_mono_on hsd hVi (intervalIntegrable_const (c := M0)) hmass
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hlen (Real.exp_pos _).le)
  have hC := hst.ricci_energy_on_subband_le hS hK hg ha hTb hflow hsd hsub
  have hCb : (∫ t in s..d, ∫ x, C t x ∂ν t) ≤ δ / r ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by simpa only [mul_comm] using hC.2)
  have hQ := abs_product_time_integrable_and_le_sqrt_energies hK hg has hsd ho.2 hTb p
    (fun t x => Real.sqrt (C t x)) w hCc.sqrt hwc
  simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (hw0 _ _),
    Real.sq_sqrt (hC0 _ _)] at hQ
  have hQb : (∫ t in s..d, Q t) ≤ Real.sqrt δ * Real.sqrt (M0 / ε) := by
    calc
      _ ≤ Real.sqrt (∫ t in s..d, ∫ x, C t x ∂ν t) *
          Real.sqrt (∫ t in s..d, ∫ x, w t x ^ 2 ∂ν t) := hQ.2
      _ ≤ Real.sqrt (δ / r ^ 2) * Real.sqrt (U * M0) :=
        mul_le_mul (Real.sqrt_le_sqrt hCb) (Real.sqrt_le_sqrt hVb)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by
        rw [← Real.sqrt_mul (div_nonneg hδ.le (sq_nonneg r)), ← Real.sqrt_mul hδ.le]
        congr 1
        dsimp only [U]
        field_simp [hr.ne', hε.1.ne']
  have hp (t : ℝ) (ht : t ∈ Icc s d) : G t ≤ A t + U * Real.sqrt N * Q t := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (htimec ht).1 (htimec ht).2 hTb p
    have hi (u : ℝ → M → ℝ)
        (hu : ContinuousOn (Function.uncurry u) (Icc s d ×ˢ univ)) :
        Integrable (u t) (ν t) :=
      (continuousOn_univ.mp (hu.uncurry_left t ht)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hτ0 : 0 ≤ T - t := sub_nonneg.mpr (htimec ht).2
    have hτ : T - t ≤ U := by
      have hh := ht.1
      dsimp only [s, splittingStart] at hh
      dsimp only [U]
      rw [div_eq_mul_inv]
      linarith only [hh]
    have hb (x : M) : |D t x| * w t x ≤
        |B t x - Z t x| * w t x + U * Real.sqrt N * (Real.sqrt (C t x) * w t x) := by
      have hscalar : |R t x| ≤ Real.sqrt N * Real.sqrt (C t x) := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hN]
        exact Real.sqrt_le_sqrt (scalar_sq_le_dim_mul_normSq_ricci (g t) x)
      have hh := mul_le_mul hτ hscalar (abs_nonneg _) hU
      have hd : |D t x| ≤ |B t x - Z t x| + U * Real.sqrt N * Real.sqrt (C t x) := by
        calc
          _ = |-(B t x - Z t x) - (T - t) * R t x| := by congr 1; dsimp only [D]; ring
          _ ≤ |-(B t x - Z t x)| + |(T - t) * R t x| := abs_sub _ _
          _ ≤ _ := by
            rw [abs_neg, abs_mul, abs_of_nonneg hτ0]
            nlinarith only [hh]
      simpa only [add_mul, mul_assoc] using mul_le_mul_of_nonneg_right hd (hw0 t x)
    have hAi := hi (fun t x => |B t x - Z t x| * w t x) ((hBc.sub hZc).abs.mul hwc)
    have hQi := hi (fun t x => Real.sqrt (C t x) * w t x) (hCc.sqrt.mul hwc)
    have hh := integral_mono (hi (fun t x => |D t x| * w t x) (hDc.abs.mul hwc))
      (hAi.add (hQi.const_mul (U * Real.sqrt N))) hb
    change (∫ x, |D t x| * w t x ∂ν t) ≤
      ∫ x, |B t x - Z t x| * w t x + U * Real.sqrt N * (Real.sqrt (C t x) * w t x) ∂ν t at hh
    rw [integral_add hAi (hQi.const_mul (U * Real.sqrt N)), integral_const_mul] at hh
    exact hh
  have hAi : IntervalIntegrable A volume s d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hsd).mpr hA.1
  have hQi : IntervalIntegrable Q volume s d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hsd).mpr hQ.1
  have hGi : IntervalIntegrable G volume s d :=
    hGc.intervalIntegrable_of_Icc (μ := volume) hsd
  refine ⟨hFi, ?_⟩
  calc
    (∫ t in s..d, F t) = ∫ t in s..d, G t := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact heq t (by simpa only [uIcc_of_le hsd] using ht)
    _ ≤ ∫ t in s..d, A t + U * Real.sqrt N * Q t :=
      intervalIntegral.integral_mono_on hsd hGi (hAi.add (hQi.const_mul _)) hp
    _ = (∫ t in s..d, A t) + U * Real.sqrt N * (∫ t in s..d, Q t) := by
      rw [intervalIntegral.integral_add hAi (hQi.const_mul _), intervalIntegral.integral_const_mul]
    _ ≤ (weightedScalarSolitonError (Module.finrank ℝ E) Y δ / ε +
          weightedTraceSolitonError (Module.finrank ℝ E) Y ε δ) * r ^ 2 +
            U * Real.sqrt N * (Real.sqrt δ * Real.sqrt (M0 / ε)) :=
      add_le_add hAb (mul_le_mul_of_nonneg_left hQb (mul_nonneg hU (Real.sqrt_nonneg _)))
    _ = _ := by
      rw [mul_assoc U, ← mul_assoc (Real.sqrt N), ← Real.sqrt_mul hN]
      dsimp only [U, N, M0]
      ring

end RicciFlow.Bamler.Structure
