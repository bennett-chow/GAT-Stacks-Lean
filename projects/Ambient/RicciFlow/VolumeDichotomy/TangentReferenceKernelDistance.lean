/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentKernelMoments
import RicciFlow.Bamler.MetricFlow.TransportMixture
import RicciFlow.Bamler.MetricFlow.MeasureConvergenceWithin

/-! Kernel-chart reference distances for different terminal poles. The tangent
kernel is based at the singular candidate (z,b); the reference kernel may be
based at the actual original future pole (p,T). Concentration supplies all
moments and integrability; native primal contraction supplies their comparison. -/
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure Metric Bamler Bamler.MetricFlow
open scoped Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- Two true backward kernels, with different terminal times, contract to the
actual transport cost at the earlier terminal time. -/
theorem wassersteinOnePrimal_two_terminal_kernels_le
    {I : Set ℝ} (F : MetricFlow.{u} I) (s b T : I) (hsb : s ≤ b) (hbT : b ≤ T)
    (z : F.Slice b) (p : F.Slice T) :
    wassersteinOnePrimal (F.kernelProbability s b hsb z)
      (F.kernelProbability s T (hsb.trans hbT) p) ≤
        wassersteinOnePrimal (Measure.dirac z).toProbabilityMeasure
          (F.kernelProbability b T hbT p) := by
  let J := I ∩ Iic (b : ℝ)
  let hJI : J ⊆ I := inter_subset_left
  let μ := F.kernelFlowFrom b z hJI (fun _ h => mem_Iic.mp h.2)
  let ν := F.kernelFlowFrom T p hJI (fun _ h => (mem_Iic.mp h.2).trans hbT)
  have h := ConjugateHeatFlow.wassersteinOnePrimal_le (F.restrict hJI) μ ν
    ⟨s,s.property,mem_Iic.mpr hsb⟩ ⟨b,b.property,mem_Iic.mpr le_rfl⟩ hsb
  change wassersteinOnePrimal (F.kernelProbability s b hsb z)
    (F.kernelProbability s T (hsb.trans hbT) p) ≤
      wassersteinOnePrimal (F.kernelProbability b b le_rfl z) (F.kernelProbability b T hbT p) at h
  have hrefl : F.kernelProbability b b le_rfl z = (Measure.dirac z).toProbabilityMeasure := by
    apply Subtype.ext
    change F.kernel b b le_rfl z = Measure.dirac z
    rw [F.kernel_refl]
    rfl
  rwa [hrefl] at h

/-- A fixed positive reference-kernel mass and the actual tangent-kernel mass
bound the physical source-center distance uniformly on a bounded old-time
window. The comparison constant and all H-center witnesses are constructed.
In particular the caller supplies no first/second-moment integrability. -/
theorem exists_reference_distance_bound_of_two_terminal_masses
    {I : Set ℝ} (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (b T : I) (hbT : b ≤ T) (z : F.Slice b) (p : F.Slice T)
    (a R r : ℝ) (hab : a ≤ (b : ℝ)) (hR : 0 ≤ R) (hr : 0 ≤ r)
    {bx byy : ℝ} (hbx : 0 < bx) (hby : 0 < byy) :
    ∃ D : ℝ, 0 < D ∧ ∀ (s : I), a ≤ (s : ℝ) → ∀ hsb : s ≤ b,
      ∀ (x y : F.Slice s) (rx : ℝ), rx ≤ R →
      bx ≤ (F.kernel s b hsb z).real (ball x rx) →
      byy ≤ (F.kernel s T (hsb.trans hbT) p).real (ball y r) → dist x y ≤ D := by
  let V := (H : ℝ)*((T : ℝ)-a)
  have hV : 0 ≤ V := mul_nonneg H.coe_nonneg (sub_nonneg.mpr (hab.trans hbT))
  let C := wassersteinOnePrimal (Measure.dirac z).toProbabilityMeasure
    (F.kernelProbability b T hbT p)
  have hC : C ≠ ∞ := F.wassersteinOnePrimal_dirac_kernelProbability_ne_top hF b T hbT p z
  let Bx := R + Real.sqrt (V/bx) + Real.sqrt V
  let By := r + Real.sqrt (V/byy) + Real.sqrt V
  have hBx : 0 ≤ Bx := by dsimp [Bx]; positivity
  have hBy : 0 ≤ By := by dsimp [By]; positivity
  refine ⟨Bx + C.toReal + By + 1, by positivity, ?_⟩
  intro s has hsb x y rx hrx hmx hmy
  obtain ⟨cx,hcx⟩ := F.exists_isHCenter hF s b hsb z
  obtain ⟨cy,hcy⟩ := F.exists_isHCenter hF s T (hsb.trans hbT) p
  have hcx' : metricVariance (Measure.dirac cx) (F.kernel s b hsb z) ≤ ENNReal.ofReal V :=
    hcx.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (sub_le_sub hbT has) H.coe_nonneg))
  have hcy' : metricVariance (Measure.dirac cy) (F.kernel s T (hsb.trans hbT) p) ≤
      ENNReal.ofReal V := hcy.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (sub_le_sub_left has _) H.coe_nonneg))
  obtain ⟨hix,hVx⟩ := second_moment_integrable_and_le_of_metricVariance_dirac_le _ cx hV hcx'
  obtain ⟨hiy,hVy⟩ := second_moment_integrable_and_le_of_metricVariance_dirac_le _ cy hV hcy'
  have hx : (∫ w, dist x w ∂F.kernel s b hsb z) ≤ Bx :=
    (kernel_center_first_transport_moment_le _ x cx hbx hmx hix hVx).trans
      (by dsimp [Bx]; linarith)
  have hy : (∫ w, dist y w ∂F.kernel s T (hsb.trans hbT) p) ≤ By :=
    kernel_center_first_transport_moment_le _ y cy hby hmy hiy hVy
  have hd := edist_le_of_two_first_moment_bounds
    (F.kernelProbability s b hsb z) (F.kernelProbability s T (hsb.trans hbT) p) x y
    (integrable_dist_of_integrable_center_dist_sq _ x cx hix)
    (integrable_dist_of_integrable_center_dist_sq _ y cy hiy) hx hy
    (wassersteinOnePrimal_two_terminal_kernels_le F s b T hsb hbT z p)
  have he : edist x y ≤ ENNReal.ofReal (Bx + C.toReal + By + 1) := by
    apply hd.trans
    rw [ENNReal.ofReal_add (by positivity : 0 ≤ Bx+C.toReal+By) zero_le_one,
      ENNReal.ofReal_add (by positivity : 0 ≤ Bx+C.toReal) hBy,
      ENNReal.ofReal_add hBx ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hC]
    exact le_add_of_nonneg_right bot_le
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ Bx+C.toReal+By+1)).mp
    (by simpa only [edist_dist] using he)

end RicciFlow.VolumeDichotomy
