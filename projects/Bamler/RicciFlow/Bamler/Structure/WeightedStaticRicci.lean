/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedRicciEnergy
import RicciFlow.Bamler.Structure.AlmostStaticSubband
import RicciFlow.Analysis.Heat.Evolving.WeightedEnergyInterpolation

/-! # Small weighted Ricci energy at an almost-static point

Actual static Ricci control and the doubled exponential energy give a
vanishing coefficient for the Ricci term in the almost-radial Hessian bound.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual weighted Ricci energy on the original target band is controlled
by a coefficient vanishing with the original selfsimilar/static accuracy. -/
theorem IsAlmostSelfsimilar.weighted_static_ricci_sq_time_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r α Y : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hst : IsAlmostStatic S K T δ r p)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 2)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p) :
    let F := fun t => ∫ x, (T - t) ^ 2 *
      normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x) *
      Real.exp (α * kernelPotential S.base.metric K t T p x)
        ∂conjugateKernelMeasure S.base.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t) ≤
        Real.sqrt (δ / ε ^ 2) *
          Real.sqrt (selfsimilarWeightedEnergyBound (Module.finrank ℝ E) Y ε / ε) * r ^ 2 := by
  let g := S.base.metric
  let s := splittingStart T ε r
  let d := splittingEnd T ε r
  let U := r ^ 2 / ε
  let C := selfsimilarWeightedEnergyBound (Module.finrank ℝ E) Y ε
  let ν := fun t => conjugateKernelMeasure g K T p t
  let R := fun t x => normSq0S (g t) x 2 (metricRicciAt (g t) x)
  let f := fun t => kernelPotential g K t T p
  let F := fun t x => (T - t) ^ 2 * R t x
  let w := fun t x => Real.exp (α * f t x)
  let A := fun (u : ℝ → M → ℝ) => ∫ t in s..d, ∫ x, u t x ∂ν t
  have hδ := h.epsilon_pos
  have hr := h.radius_pos
  have hC : 0 ≤ C := selfsimilarWeightedEnergyBound_nonneg _ _ _
  have hδε : δ ≤ ε := by linarith only [hsmall, hε.1]
  have hstart : splittingStart T δ r ≤ s :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδε) (sq_nonneg r)) T
  have hend : d ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδε (sq_nonneg r)) T
  have hsub := Icc_subset_Icc hstart hend
  have ho := splitting_time_order (T := T) hε.1 hε.2 hr
  have htime : Icc s d ⊆ Icc a T :=
    fun t ht => ⟨(ha.trans hstart).trans ht.1, ht.2.trans ho.2.le⟩
  have hcarrier : Icc s d ⊆ J.carrier :=
    (show Icc s d ⊆ Icc (splittingStart T δ r) T from
      fun t ht => ⟨hstart.trans ht.1, ht.2.trans ho.2.le⟩).trans h.time_domain
  have hRic : tensor0SFamilyContinuousOnSet 2 (Icc s d) (fun t x => metricRicciAt (g t) x) := by
    simpa only [SolutionOn.ricci, SolutionFamily.ricci_apply, SolutionFamily.ricciAt,
      SolutionOn.family] using hS.ricciCont.mono hcarrier
  have hRc : ContinuousOn (Function.uncurry R) (Icc s d ×ˢ univ) :=
    continuousOn_normSq0S_family g (fun t x => metricRicciAt (g t) x)
      (hS.smoothMetric.metricTensor_cont.mono hcarrier) hRic
  have hFc : ContinuousOn (Function.uncurry F) (Icc s d ×ˢ univ) :=
    ((continuousOn_const.sub continuousOn_fst).pow 2).mul hRc
  have hbefore : Icc s d ⊆ Ico a T := fun t ht => ⟨(htime ht).1, ht.2.trans_lt ho.2⟩
  have hf := (kernelPotential_contMDiffOn_earlier hK hTb p).mono
    (prod_mono hbefore Subset.rfl)
  have hw : ContinuousOn (Function.uncurry w) (Icc s d ×ˢ univ) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hf.continuousOn)
  have hF0 (t : ℝ) (x : M) : 0 ≤ F t x :=
    mul_nonneg (sq_nonneg _) (normSq0S_nonneg _ _ _ _)
  have hi := weighted_product_time_integrable_and_le_sqrt_energies hK hg
    (ha.trans hstart) ho.1.le ho.2 hTb p F w hFc hw
    (fun t _ x => hF0 t x) (fun _ _ _ => (Real.exp_pos _).le)
  have he (t : ℝ) (x : M) : F t x * w t x ^ 2 =
      F t x * Real.exp (2 * α * f t x) := by
    dsimp only [w]
    rw [pow_two, ← Real.exp_add]
    congr 2
    ring
  simp_rw [he] at hi
  have hR := hst.ricci_energy_on_subband_le hS hK hg ha hTb hflow ho.1.le hsub
  have hRb : A R ≤ δ / r ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by simpa only [mul_comm] using hR.2)
  have hRint := (intervalIntegrable_iff_integrableOn_Icc_of_le ho.1.le).mpr hR.1
  have hFint := (hK.continuousOn_conjugate_moving_integral hg
    ((ha.trans hstart).trans_lt (ho.1.trans ho.2)) hTb p htime F hFc).intervalIntegrable_of_Icc
      (μ := volume) ho.1.le
  have hmean (t : ℝ) (ht : t ∈ Icc s d) : (∫ x, F t x ∂ν t) ≤ U ^ 2 * ∫ x, R t x ∂ν t := by
    have hτ : 0 ≤ T - t := sub_nonneg.mpr (ht.2.trans ho.2.le)
    have hτU : T - t ≤ U := by
      have hh := ht.1
      dsimp only [s, splittingStart, U] at hh ⊢
      rw [div_eq_mul_inv]
      linarith only [hh]
    dsimp only [F]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hτ hτU 2)
      (integral_nonneg (fun x => normSq0S_nonneg _ _ _ _))
  have hU0 : A F ≤ (δ / ε ^ 2) * r ^ 2 := by
    have hb := intervalIntegral.integral_mono_on (μ := volume) ho.1.le hFint
      (hRint.const_mul (U ^ 2)) hmean
    rw [intervalIntegral.integral_const_mul] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_left hRb (sq_nonneg U)).trans_eq
      (by dsimp only [U]; field_simp [hr.ne']))
  have htwo := h.weighted_ricci_sq_time_on_subband hS hK hg ha hTb hflow hε hsmall hα
    hanchor ho.1.le (Subset.refl _)
  have hU2 : A (fun t x => F t x * Real.exp (2 * α * f t x)) ≤ (C / ε) * r ^ 2 :=
    htwo.2.trans_eq (by dsimp only [s, splittingStart, C]; ring)
  refine ⟨hi.1, hi.2.trans ?_⟩
  calc
    _ ≤ Real.sqrt ((δ / ε ^ 2) * r ^ 2) * Real.sqrt ((C / ε) * r ^ 2) :=
      mul_le_mul (Real.sqrt_le_sqrt hU0) (Real.sqrt_le_sqrt hU2)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul (div_nonneg hδ.le (sq_nonneg ε)), Real.sqrt_sq hr.le,
        Real.sqrt_mul (div_nonneg hC hε.1.le), Real.sqrt_sq hr.le]
      ring

end RicciFlow.Bamler.Structure
