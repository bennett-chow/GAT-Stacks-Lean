/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedPerelmanEndpoints
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.EnergySquare
import RicciFlow.Analysis.Calculus.Riccati
import RicciFlow.Geometry.Operator.IntrinsicHessian
/-! # Sharp target energy and variance of the actual pointed kernel

Perelman dissipation, the actual Ricci-Hessian square and a positive-time
Riccati bound supply the target energy previously retained as an input.
Earliest-time endpoints are included through within-interval derivatives.
No zero-scale entropy limit or additional kernel existence theorem is used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
omit [I.Boundaryless] in
/-- The density energy is exactly the earlier-variable kernel expectation. -/
theorem densityPerelmanEnergy_eq_kernelPotential_energy
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (x : M) :
    densityPerelmanEnergy (g s) (t - s) (fun y => K x t y s) =
      ∫ y, (g s).inner y (gradientFun (g s) (kernelPotential g K s t x) y)
        (gradientFun (g s) (kernelPotential g K s t x) y) + metricScalarAt (g s) y
        ∂conjugateKernelMeasure g K t x s := by
  unfold densityPerelmanEnergy
  rw [perelmanPotential_eq_kernelPotential hK has hst htb x]
  have hk : Continuous (fun y => K x t y s) :=
    (hK.smooth.contMDiff_spatial has hst htb).continuous.comp
      (continuous_const.prodMk continuous_id)
  rw [conjugateKernelMeasure_of_lt g K hst,
    integral_withDensity_eq_integral_toReal_smul hk.measurable.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (hK.positive s t has hst htb x _).le, smul_eq_mul]
  rfl

/-- The sharp dimensional bound for actual pointed Perelman energy, including
one-sided earliest-time endpoints, with no zero-scale entropy limit assumed. -/
theorem pointedPerelmanEnergy_le
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b T tau : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ D.regular) (hcarrier : Icc a T ⊆ D.carrier)
    (htau : tau ∈ Ioc 0 (T - a)) (hn : 0 < Module.finrank ℝ E) (x : M) :
    densityPerelmanEnergy (S.family.metric (T - tau)) tau
      (fun y => K x T y (T - tau)) ≤ (Module.finrank ℝ E : ℝ) / (2 * tau) := by
  let g := S.family.metric
  let F (r : ℝ) := densityPerelmanEnergy (g (T - r)) r (fun y => K x T y (T - r))
  let Q (r : ℝ) := ∫ y, K x T y (T - r) * normSq0S (g (T - r)) y 2
    (metricRicciAt (g (T - r)) y + hessTensorAt (g (T - r))
      (perelmanPotential (Module.finrank ℝ E) r (fun y => K x T y (T - r))) y)
    ∂riemannianVolumeMeasure I M (g (T - r))
  let n : ℝ := Module.finrank ℝ E
  have hnpos : 0 < n := by dsimp [n]; exact_mod_cast hn
  have hd (r : ℝ) (hr : r ∈ Ioc 0 tau) :
      HasDerivWithinAt F (-2 * Q r) (Ioc 0 tau) r := by
    have h := pointedPerelmanEnergy_hasDerivWithinAt_scale S hS hK hg hTb hflow hcarrier
      (show r ∈ Ioc 0 (T - a) from ⟨hr.1,hr.2.trans htau.2⟩) x
    dsimp only at h
    simp only [hessianSec_eq_hessTensorAt] at h
    exact h.mono (Ioc_subset_Ioc_right htau.2)
  have hsq (r : ℝ) (hr : r ∈ Ioc 0 tau) : F r ^ 2 ≤ n * Q r := by
    have has : a ≤ T - r := by linarith [hr.2,htau.2]
    have hst : T - r < T := by linarith [hr.1]
    have hu : ContMDiff I 𝓘(ℝ) ∞ (fun y => K x T y (T - r)) :=
      (hK.smooth.contMDiff_spatial has hst hTb).comp (contMDiff_const.prodMk contMDiff_id)
    have h := densityPerelmanEnergy_sq_le_ricciHessian (g (T - r)) hr.1 hu
      (hK.positive (T - r) T has hst hTb x) hn (hK.mass (T - r) T has hst hTb x)
    dsimp only at h
    simpa only [hessianSec_eq_hessTensorAt] using h
  have hi (r : ℝ) (hr : r ∈ Ioo 0 tau) : -2 * Q r ≤ -(2 / n) * F r ^ 2 := by
    have hh := hsq r ⟨hr.1,hr.2.le⟩
    have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 / n by positivity)
    have he : (2 / n) * (n * Q r) = 2 * Q r := by
      field_simp
    rw [he] at hm
    nlinarith
  have hbound := RicciFlow.Analysis.Calculus.le_inv_mul_of_riccati htau.1
    (show 0 < 2 / n by positivity) hd hi
  change F tau ≤ n / (2 * tau)
  convert hbound using 1
  field_simp

/-- The previously explicit target-energy input follows from the actual Ricci
flow and the same kernel, including both physical time endpoints. -/
theorem kernelPotential_target_energy_le
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b s t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hflow : Ioo a t ⊆ D.regular) (hcarrier : Icc a t ⊆ D.carrier)
    (hn : 0 < Module.finrank ℝ E) (x : M) :
    (t - s) * (∫ y, (S.family.metric s).inner y
      (gradientFun (S.family.metric s) (kernelPotential S.family.metric K s t x) y)
      (gradientFun (S.family.metric s) (kernelPotential S.family.metric K s t x) y) +
      metricScalarAt (S.family.metric s) y
      ∂conjugateKernelMeasure S.family.metric K t x s) ≤ (Module.finrank ℝ E : ℝ) / 2 := by
  have hh := pointedPerelmanEnergy_le S hS hK hg htb hflow hcarrier
    (show t - s ∈ Ioc 0 (t - a) from ⟨sub_pos.mpr hst,by linarith⟩) hn x
  rw [sub_sub_cancel, densityPerelmanEnergy_eq_kernelPotential_energy hK has hst htb] at hh
  have hm := mul_le_mul_of_nonneg_left hh (sub_pos.mpr hst).le
  have he : (t - s) * ((Module.finrank ℝ E : ℝ) / (2 * (t - s))) =
      (Module.finrank ℝ E : ℝ) / 2 := by field_simp [sub_ne_zero.mpr hst.ne']
  rw [he] at hm
  exact hm

/-- The actual potential variance bound on Ricci flow has no free target-energy
hypothesis. The scalar lower bound is only imposed at the earlier slice. -/
theorem kernelPotential_variance_le
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b s t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hflow : Ioo a t ⊆ D.regular) (hcarrier : Icc a t ⊆ D.carrier)
    (hn : 0 < Module.finrank ℝ E) (x : M) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y) :
    ProbabilityTheory.variance (kernelPotential S.family.metric K s t x)
      (conjugateKernelMeasure S.family.metric K t x s) ≤
        (Module.finrank ℝ E : ℝ) - 2 * (t - s) * Rmin := by
  have hSR (r : ℝ) (hr : r ∈ Ioo s t) (y : M) (v : TangentSpace I y) :
      -2 * ricciTensor (S.family.metric r) y v v ≤
        deriv (fun q => (S.family.metric q).inner y v v) r := by
    have h := metricDerivAt S hS ⟨r,hflow ⟨has.trans_lt hr.1,hr.2⟩⟩ y v v
    change HasDerivAt _ (-2 * metricRicciAt (S.family.metric r) y (vec2 v v)) r at h
    simpa only [DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor] using h.deriv.ge
  exact kernelPotential_variance_le_of_target_energy hK has hst htb hg hSR x Rmin hR
    (kernelPotential_target_energy_le S hS hK hg has hst htb hflow hcarrier hn x)

end RicciFlow.Bamler.Entropy
