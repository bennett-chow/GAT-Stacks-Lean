/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedSolitonEnergy
import RicciFlow.MeasureTheory.Integral.WeightedInterpolation

/-! # Interpolation of the actual tensor soliton energy over space and time -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual space-time tensor energies satisfy a tunable interpolation
bound. All spatial and time integrability is derived from the flow/kernel;
the exponent is arbitrary and no entropy or selfsimilarity is assumed. -/
theorem integral_exp_kernelPotential_soliton_energy_le_young
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s d T η : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (has : a ≤ s) (hsd : s < d) (hdT : d < T) (hTb : T ≤ b)
    (hcarrier : Icc s d ⊆ J.carrier) (p : M) (α : ℝ) (hη : 0 < η) :
    (∫ t in Icc s d, ∫ x, (T - t) * kernelSolitonDefectSq S.family.metric K t T p x *
      Real.exp (α * kernelPotential S.family.metric K t T p x)
        ∂conjugateKernelMeasure S.family.metric K T p t) ≤
      η * (∫ t in Icc s d, ∫ x, (T - t) * kernelSolitonDefectSq S.family.metric K t T p x *
        Real.exp (2 * α * kernelPotential S.family.metric K t T p x)
          ∂conjugateKernelMeasure S.family.metric K T p t) +
      (∫ t in Icc s d, ∫ x, (T - t) * kernelSolitonDefectSq S.family.metric K t T p x
        ∂conjugateKernelMeasure S.family.metric K T p t) / (4 * η) := by
  let ν := fun t => conjugateKernelMeasure S.family.metric K T p t
  let X := fun t x => (T - t) * kernelSolitonDefectSq S.family.metric K t T p x
  let f := fun t => kernelPotential S.family.metric K t T p
  let G := fun β t => ∫ x, X t x * Real.exp (β * f t x) ∂ν t
  have hGc (β : ℝ) : ContinuousOn (G β) (Icc s d) :=
    integral_exp_kernelPotential_soliton_energy_continuousOn S hS hK hg has hsd hdT hTb
      hcarrier p β
  have hGi (β : ℝ) : IntegrableOn (G β) (Icc s d) := (hGc β).integrableOn_Icc
  have hspatial (t : ℝ) (ht : t ∈ Icc s d) (β : ℝ) :
      Integrable (fun x => X t x * Real.exp (β * f t x)) (ν t) := by
    let : IsProbabilityMeasure (ν t) :=
      hK.isProbabilityMeasure_conjugate (has.trans ht.1) (ht.2.trans hdT.le) hTb p
    have hc : ContinuousOn (Function.uncurry (fun t x => X t x * Real.exp (β * f t x)))
        (Icc s d ×ˢ univ) :=
      exp_kernelPotential_soliton_energy_continuousOn S hS hK hg has hsd hdT hTb hcarrier p β
    have hcont : Continuous (fun x => X t x * Real.exp (β * f t x)) :=
      continuousOn_univ.mp (ContinuousOn.uncurry_left t ht hc)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpoint (t : ℝ) (ht : t ∈ Icc s d) : G α t ≤ η * G (2 * α) t + (4 * η)⁻¹ * G 0 t := by
    have h0 : Integrable (X t) (ν t) := by
      simpa only [zero_mul, Real.exp_zero, mul_one] using hspatial t ht 0
    have hX (x : M) : 0 ≤ X t x := mul_nonneg
      (sub_nonneg.mpr (ht.2.trans hdT.le)) (kernelSolitonDefectSq_nonneg _ _ _ _ _ _)
    have hh := (integrable_exp_weight_and_integral_le_young α h0 (hspatial t ht (2 * α))
      hX hη).2
    simpa only [G, zero_mul, Real.exp_zero, mul_one, div_eq_inv_mul] using hh
  have hb : (∫ t in Icc s d, G α t) ≤
      η * (∫ t in Icc s d, G (2 * α) t) + (4 * η)⁻¹ * (∫ t in Icc s d, G 0 t) := by
    calc
      _ ≤ ∫ t in Icc s d, η * G (2 * α) t + (4 * η)⁻¹ * G 0 t := by
        apply integral_mono_ae (hGi α) (((hGi (2 * α)).const_mul η).add
          ((hGi 0).const_mul (4 * η)⁻¹))
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact hpoint t ht
      _ = _ := by
        rw [integral_add ((hGi (2 * α)).const_mul η) ((hGi 0).const_mul (4 * η)⁻¹),
          integral_const_mul, integral_const_mul]
  simpa only [G, zero_mul, Real.exp_zero, mul_one, div_eq_inv_mul] using hb

end RicciFlow.Bamler.Entropy
