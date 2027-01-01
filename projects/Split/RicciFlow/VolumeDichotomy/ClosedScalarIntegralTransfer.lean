/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound
import RicciFlow.Geometry.Flow.RicciFlow.ScalarExpectation

/-! # Control of the scalar curvature outside a compact kernel test -/

noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.VolumeDichotomy
variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The spacetime scalar second moment on a compact four-dimensional flow
is bounded by twice the difference between the pole scalar and a spatial
lower bound at the initial slice. No pointwise upper bound away from the
pole is required. -/
theorem closed_scalar_square_integral_le
    {J : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) J) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 4) {a u v T : ℝ} (p : N) {K : KernelFunction N}
    (hK : IsEvolvingHeatKernel S.base.metric a T K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a T) (hflow : Ioo a T ⊆ J.regular)
    (hau : a ≤ u) (huv : u ≤ v) (hvT : v < T) (hc : Icc u T ⊆ J.carrier)
    {L : ℝ} (hL : ∀ x, L ≤ S.scalar u x) :
    (∫ t in u..v, ∫ x, S.scalar t x ^ 2 ∂conjugateKernelMeasure S.base.metric K T p t)
        ≤ 2 * (S.scalar T p - L) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let ν := conjugateKernelMeasure S.base.metric K T p
  let e := fun t => ∫ x, normSq0S (S.base.metric t) x 2 (S.ricci t x) ∂ν t
  let m := fun t => ∫ x, S.scalar t x ∂ν t
  have hc' : Icc u v ⊆ J.carrier := (Icc_subset_Icc le_rfl hvT.le).trans hc
  obtain ⟨he, hid⟩ := integral_conjugate_ricciSq_integrable_and_eq S hS hflow hg hK
    hau huv hvT.le le_rfl hc' p
  change 2 * (∫ t in u..v, e t) = m v - m u at hid
  have hmt := integral_conjugate_scalar_mono S hS hflow hg hK (hau.trans huv)
    hvT.le le_rfl le_rfl ((Icc_subset_Icc huv le_rfl).trans hc) p
  rw [conjugateKernelMeasure_self, integral_dirac] at hmt
  change m v ≤ S.scalar T p at hmt
  have hm₀ : L ≤ m u := by
    let : IsProbabilityMeasure (ν u) :=
      hK.isProbabilityMeasure_conjugate hau (huv.trans hvT.le) le_rfl p
    have hi := (metricScalar_smooth (S.base.metric u)).continuous.integrable_of_hasCompactSupport
      (μ := ν u) (HasCompactSupport.of_compactSpace _)
    change L ≤ ∫ x, S.scalar u x ∂ν u
    change Integrable (S.scalar u) (ν u) at hi
    simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using
      integral_mono (integrable_const L) hi hL
  have hsq : ContinuousOn (fun t => ∫ x, S.scalar t x ^ 2 ∂ν t) (Icc u v) :=
    hK.continuousOn_conjugate_moving_integral hg ((hau.trans huv).trans_lt hvT) le_rfl p
      (fun _ ht => ⟨hau.trans ht.1, ht.2.trans hvT.le⟩) _
      ((hS.scalarCont.mono (prod_mono hc' Subset.rfl)).pow 2)
  have hsqi := (show ContinuousOn _ (uIcc u v) by
    simpa only [uIcc_of_le huv] using hsq).intervalIntegrable
    (μ := volume)
  have hle := intervalIntegral.integral_mono_on huv hsqi (he.const_mul 4) (fun t ht => by
    let : IsProbabilityMeasure (ν t) := hK.isProbabilityMeasure_conjugate (hau.trans ht.1)
      (ht.2.trans hvT.le) le_rfl p
    change (∫ x, S.scalar t x ^ 2 ∂ν t) ≤ 4 * e t
    dsimp only [e]
    rw [← integral_const_mul]
    apply integral_mono
    · have hs := (metricScalar_smooth (S.base.metric t)).continuous.pow 2
      exact hs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · have hr : Continuous (fun x => normSq0S (S.base.metric t) x 2 (S.ricci t x)) :=
        (Tensor.RSTensor.normSq0S_smooth (S.base.metric t)
          (metricRicci (S.base.metric t))).continuous
      exact (continuous_const.mul hr).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · intro x
      have hh := scalar_sq_div_finrank_le_ricciNormSq S t x
      rw [hdim] at hh
      change (1/4 : ℝ) * S.scalar t x ^ 2 ≤ normSq0S (S.family.metric t) x 2 (S.ricci t x) at hh
      change S.scalar t x ^ 2 ≤ 4 * normSq0S (S.family.metric t) x 2 (S.ricci t x)
      linarith only [hh])
  change (∫ t in u..v, ∫ x, S.scalar t x ^ 2 ∂ν t) ≤ ∫ t in u..v, 4 * e t at hle
  rw [intervalIntegral.integral_const_mul] at hle
  linarith only [hle,hid,hm₀,hmt]

end RicciFlow.VolumeDichotomy
