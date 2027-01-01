/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SelfsimilarTraceEnergy
import RicciFlow.Bamler.Structure.SelfsimilarBracketError
import RicciFlow.Bamler.Structure.AlmostStaticSubband
import RicciFlow.Bamler.Entropy.PointedPotentialEvolution
import RicciFlow.Analysis.Heat.Evolving.ProductEnergy
import RicciFlow.Geometry.Metric.Family.TensorNormContinuity
import RicciFlow.Geometry.Curvature.RicciHessianCoercivity

/-! # Time derivative of the scaled pointed potential

Bamler III `eq_partialt_f_W`, at every positive radius on the original
closed epsilon band. The physical earlier-time derivative is obtained
inside the original open time domain, including both epsilon faces.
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
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual time derivative of τ(f − W) has an integrable kernel mean
with an explicit r² bound, in all tangent dimensions. -/
theorem IsAlmostSelfsimilar.scaled_potential_time_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r : ℝ} {p : M}
    (hss : IsAlmostSelfsimilar S K T δ r p) (hst : IsAlmostStatic S K T δ r p)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hδε : δ ≤ ε / 2) :
    let g := S.base.metric
    let W := pointedNashEntropy g K (T - r ^ 2) T p
    let F := fun t => ∫ x, |deriv (fun s =>
      (T - s) * (kernelPotential g K s T p x - W)) t| ∂conjugateKernelMeasure g K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        (δ / ε + Real.sqrt ((Module.finrank ℝ E : ℝ) * δ) / ε +
          Real.sqrt ((Module.finrank ℝ E : ℝ) * δ / ε) / ε) * r ^ 2 := by
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let g := S.base.metric
  let ν := fun t => conjugateKernelMeasure g K T p t
  let N : ℝ := Module.finrank ℝ E
  let U := r ^ 2 / ε
  let W := pointedNashEntropy g K (T - r ^ 2) T p
  let B := fun t x =>
    perelmanDifferentialBracket (g t) (T - t) (kernelPotential g K t T p) x - W
  let Z := fun t x => kernelSolitonTrace g K t T p x
  let R := fun t x => metricScalarAt (g t) x
  let C := fun t x => normSq0S (g t) x 2 (metricRicciAt (g t) x)
  let D := fun t x => Z t x - (T - t) * R t x - B t x
  let A := fun t => ∫ x, |B t x| ∂ν t
  let V := fun t => ∫ x, |Z t x| ∂ν t
  let Q := fun t => ∫ x, Real.sqrt (C t x) ∂ν t
  let G := fun t => ∫ x, |D t x| ∂ν t
  let F := fun t => ∫ x, |deriv (fun q =>
    (T - q) * (kernelPotential g K q T p x - W)) t| ∂ν t
  change IntegrableOn F (Icc s d) ∧ (∫ t in s..d, F t) ≤ _
  have hδ := hss.epsilon_pos
  have hr := hss.radius_pos
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hU : 0 ≤ U := div_nonneg (sq_nonneg r) hε.1.le
  have hδε' : δ < ε := by linarith only [hδε, hε.1]
  have hs : splittingStart T δ r < s :=
    sub_lt_sub_left (mul_lt_mul_of_pos_right
      ((inv_lt_inv₀ hε.1 hδ).mpr hδε') (sq_pos_of_pos hr)) T
  have hd : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε'.le (sq_nonneg r)) T
  have hsub : Icc s d ⊆ Icc (splittingStart T δ r) (splittingEnd T δ r) :=
    Icc_subset_Icc hs.le hd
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
    exact Filter.Eventually.of_forall (fun x => congrArg abs (hderiv t ht x))
  have hGc : ContinuousOn G (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt ho.2))
      hTb p htimec _ hDc.abs
  have hFi : IntegrableOn F (Icc s d) :=
    IntegrableOn.congr_fun hGc.integrableOn_Icc (fun t ht => (heq t ht).symm)
      measurableSet_Icc
  have hA := hss.abs_bracket_integrable_and_le_on hK hg ha hTb hδε'.le hε.2 hsd
    (Subset.refl (Icc s d))
  have hZ := hss.trace_sq_integrable_and_le_on hS hK hg ha hTb hδε'.le hε.2 hsd
    (Subset.refl (Icc s d))
  have hC := hst.ricci_energy_on_subband_le hS hK hg ha hTb hflow hsd hsub
  have hV := abs_product_time_integrable_and_le_sqrt_energies hK hg has hsd ho.2 hTb p
    (fun _ _ => 1) Z continuousOn_const hZc
  have hQ := abs_product_time_integrable_and_le_sqrt_energies hK hg has hsd ho.2 hTb p
    (fun _ _ => 1) (fun t x => Real.sqrt (C t x)) continuousOn_const hCc.sqrt
  simp only [one_mul, one_pow] at hV hQ
  simp only [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hC0 _ _)] at hQ
  have hOne : (∫ t in s..d, ∫ _x : M, (1 : ℝ) ∂ν t) = d - s := by
    calc
      _ = ∫ _t in s..d, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have htt : t ∈ Icc s d := by simpa only [uIcc_of_le hsd] using ht
        let : IsProbabilityMeasure (ν t) :=
          hK.isProbabilityMeasure_conjugate (htimec htt).1 (htimec htt).2 hTb p
        simp
      _ = d - s := by simp
  rw [hOne] at hV hQ
  have hlen : d - s ≤ U := by
    dsimp only [d, s, splittingStart, splittingEnd, U]
    rw [div_eq_mul_inv]
    nlinarith only [mul_nonneg hε.1.le (sq_nonneg r)]
  have hZb : (∫ t in s..d, ∫ x, Z t x ^ 2 ∂ν t) ≤ N * U * δ := by
    simpa only [N, U, div_eq_mul_inv, mul_comm, Z, ν, g, SolutionOn.family] using hZ.2
  have hCb : (∫ t in s..d, ∫ x, C t x ∂ν t) ≤ δ / r ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by simpa only [mul_comm] using hC.2)
  have hVb : (∫ t in s..d, V t) ≤ U * Real.sqrt (N * δ) := by
    calc
      _ ≤ Real.sqrt (d - s) * Real.sqrt (∫ t in s..d, ∫ x, Z t x ^ 2 ∂ν t) := hV.2
      _ ≤ Real.sqrt U * Real.sqrt (N * U * δ) :=
        mul_le_mul (Real.sqrt_le_sqrt hlen) (Real.sqrt_le_sqrt hZb)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = U * Real.sqrt (N * δ) := by
        rw [← Real.sqrt_mul hU, show U * (N * U * δ) = U ^ 2 * (N * δ) by ring,
          Real.sqrt_mul (sq_nonneg U), Real.sqrt_sq hU]
  have hQb : (∫ t in s..d, Q t) ≤ Real.sqrt (δ / ε) := by
    calc
      _ ≤ Real.sqrt (d - s) * Real.sqrt (∫ t in s..d, ∫ x, C t x ∂ν t) := hQ.2
      _ ≤ Real.sqrt U * Real.sqrt (δ / r ^ 2) :=
        mul_le_mul (Real.sqrt_le_sqrt hlen) (Real.sqrt_le_sqrt hCb)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (δ / ε) := by
        rw [← Real.sqrt_mul hU]
        congr 1
        dsimp only [U]
        field_simp [hr.ne', hε.1.ne']
  have hp (t : ℝ) (ht : t ∈ Icc s d) :
      G t ≤ A t + V t + U * Real.sqrt N * Q t := by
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
    have hb (x : M) : |D t x| ≤ |B t x| + |Z t x| +
        U * Real.sqrt N * Real.sqrt (C t x) := by
      have hscalar : |R t x| ≤ Real.sqrt N * Real.sqrt (C t x) := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hN]
        exact Real.sqrt_le_sqrt (scalar_sq_le_dim_mul_normSq_ricci (g t) x)
      have hh := mul_le_mul hτ hscalar (abs_nonneg _) hU
      calc
        |D t x| ≤ |Z t x - (T - t) * R t x| + |B t x| := abs_sub _ _
        _ ≤ (|Z t x| + |(T - t) * R t x|) + |B t x| :=
          add_le_add (abs_sub _ _) le_rfl
        _ ≤ |B t x| + |Z t x| + U * Real.sqrt N * Real.sqrt (C t x) := by
          rw [abs_mul, abs_of_nonneg hτ0]
          nlinarith only [hh]
    have hBi := hi (fun t x => |B t x|) hBc.abs
    have hZi := hi (fun t x => |Z t x|) hZc.abs
    have hCi := hi (fun t x => Real.sqrt (C t x)) hCc.sqrt
    have hh := integral_mono (hi (fun t x => |D t x|) hDc.abs)
      ((hBi.add hZi).add (hCi.const_mul (U * Real.sqrt N))) hb
    change (∫ x, |D t x| ∂ν t) ≤
      ∫ x, |B t x| + |Z t x| + U * Real.sqrt N * Real.sqrt (C t x) ∂ν t at hh
    have hBiZ : Integrable (fun x => |B t x| + |Z t x|) (ν t) := hBi.add hZi
    rw [integral_add hBiZ (hCi.const_mul (U * Real.sqrt N)),
      integral_add hBi hZi,
      integral_const_mul] at hh
    exact hh
  have hAi : IntervalIntegrable A volume s d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hsd).mpr hA.1
  have hVi : IntervalIntegrable V volume s d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hsd).mpr hV.1
  have hQi : IntervalIntegrable Q volume s d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hsd).mpr hQ.1
  have hGi : IntervalIntegrable G volume s d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hsd).mpr hGc.integrableOn_Icc
  refine ⟨hFi, ?_⟩
  calc
    (∫ t in s..d, F t) = ∫ t in s..d, G t := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact heq t (by simpa only [uIcc_of_le hsd] using ht)
    _ ≤ ∫ t in s..d, A t + V t + U * Real.sqrt N * Q t :=
      intervalIntegral.integral_mono_on hsd hGi
        ((hAi.add hVi).add (hQi.const_mul _)) hp
    _ = (∫ t in s..d, A t) + (∫ t in s..d, V t) +
        U * Real.sqrt N * (∫ t in s..d, Q t) := by
      rw [intervalIntegral.integral_add (hAi.add hVi) (hQi.const_mul _),
        intervalIntegral.integral_add hAi hVi, intervalIntegral.integral_const_mul]
    _ ≤ U * δ + U * Real.sqrt (N * δ) + U * Real.sqrt N * Real.sqrt (δ / ε) :=
      add_le_add (add_le_add (by
        simpa only [U, A, B, W, ν, g, SolutionOn.family, div_eq_mul_inv, mul_comm]
          using hA.2) hVb)
        (mul_le_mul_of_nonneg_left hQb (mul_nonneg hU (Real.sqrt_nonneg _)))
    _ = (δ / ε + Real.sqrt ((Module.finrank ℝ E : ℝ) * δ) / ε +
        Real.sqrt ((Module.finrank ℝ E : ℝ) * δ / ε) / ε) * r ^ 2 := by
      rw [mul_assoc U, ← Real.sqrt_mul hN, ← mul_div_assoc]
      dsimp only [U, N]
      ring

end RicciFlow.Bamler.Structure
