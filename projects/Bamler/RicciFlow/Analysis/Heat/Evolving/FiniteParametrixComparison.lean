/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ParametrixPairingDerivative
import RicciFlow.Analysis.Integration.Integral.PowerBound

/-!
# Signed finite parametrix comparison with the original numerical constant

The same actual kernel, candidate parametrix, residual and evolving measures
occur throughout. Both endpoint limits and the moving-volume derivative give
the negative Duhamel sign. The supplied A is integrated without enlargement.
The natural comparison only needs an integrable residual power; the original
Revision 48 headline is obtained with its unchanged hypotheses.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry
open RicciFlow.Analysis.Integration.Integral
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An integrable pointwise residual power gives the exact signed Duhamel law
and its numerical estimate. The exponent need only exceed minus one. -/
theorem finiteRemainderLaw_of_residualBound
    {g : ℝ → SmoothRiemannianMetric I M} {K P : KernelFunction M}
    {a b : ℝ} {N : ℕ} {A h₀ : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (hK : IsEvolvingHeatKernel g a b K)
    (hP : KernelSmoothOn (I := I) P a b) (hδ : SignedApproximateIdentity g P a b)
    (hN : -1 < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)
    (hR : ResidualBound g P a b N A h₀) : FiniteRemainderLaw g K P a b N A h₀ := by
  intro s t has hst htb hcap x y
  let D (r : ℝ) := ∫ z, K x t z r * forwardResidual g P b z r y s ∂sliceVolume g r
  have hspace (r : ℝ) (hr : r ∈ Ioo s t) :
      Integrable (fun z => K x t z r * forwardResidual g P b z r y s) (sliceVolume g r) := by
    have hc := (continuousOn_forwardResidual_of_kernelSmoothOn hP hg has y).comp_continuous
      (f := fun z : M => (r, z)) (continuous_const.prodMk continuous_id)
      (fun z => ⟨⟨hr.1, hr.2.trans_le htb⟩, mem_univ z⟩)
    exact hK.integrableEarlier r t (has.trans hr.1.le) hr.2 htb x _ hc
  have hb (r : ℝ) (hr : r ∈ Ioo s t) :
      |D r| ≤ A * (r - s) ^ ((N : ℝ) - (Module.finrank ℝ E : ℝ) / 2) := by
    have hi : Integrable (fun z => K x t z r) (sliceVolume g r) := by
      simpa only [mul_one] using hK.integrableEarlier r t (has.trans hr.1.le) hr.2 htb x
        (fun _ => 1) continuous_const
    have hbound : ∀ z : M, ‖K x t z r * forwardResidual g P b z r y s‖ ≤
        K x t z r * (A * (r - s) ^ ((N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)) := by
      intro z
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hK.positive r t
        (has.trans hr.1.le) hr.2 htb x z), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hR s r has hr.1 (hr.2.le.trans htb)
        (by linarith [hr.2]) z y)
        (hK.positive r t (has.trans hr.1.le) hr.2 htb x z).le
    have hn := norm_integral_le_of_norm_le
      (hi.mul_const (A * (r - s) ^ ((N : ℝ) - (Module.finrank ℝ E : ℝ) / 2)))
      (Eventually.of_forall hbound)
    simpa only [D, Real.norm_eq_abs, integral_mul_const,
      hK.mass r t (has.trans hr.1.le) hr.2 htb x, one_mul] using hn
  have hc : ContinuousOn D (Ioo s t) :=
    kernel_parametrix_residual_pairing_continuousOn hg hK.smooth hP has htb x y
  obtain ⟨hi, hbound⟩ := integrableOn_and_abs_integral_le_of_power_bound hst.le hN
    (hc.aestronglyMeasurable measurableSet_Ioo) hb
  have hder (r : ℝ) (hr : r ∈ Ioo s t) :
      HasDerivAt (fun q => ∫ z, K x t z q * P z q y s ∂sliceVolume g q) (D r) r :=
    kernel_parametrix_pairing_hasDerivAt hg hK hP has htb hr x y
  have hleft := signed_parametrix_pairing_tendsto_initial hK.smooth hδ has hst htb x y
  have hright := kernel_parametrix_pairing_tendsto_terminal hK hP has hst htb x y
  rw [nhdsWithin_Ioo_eq_nhdsGT hst] at hleft
  rw [nhdsWithin_Ioo_eq_nhdsLT hst] at hright
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hst hder
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).mpr hi) hleft hright
  rw [intervalIntegral.integral_of_le hst.le, integral_Ioc_eq_integral_Ioo] at hFTC
  have he : K x t y s - P x t y s = -(∫ r in Ioo s t, D r) := by linarith only [hFTC]
  refine ⟨hspace, hi, he, ?_⟩
  rw [he, abs_neg]
  have hexp : (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 + 1 =
      (N : ℝ) + 1 - (Module.finrank ℝ E : ℝ) / 2 := by ring
  simpa only [hexp] using hbound

/-- The exact original Revision 48 comparison headline, with arbitrary signed
parametrix, original endpoint domains and the same caller-supplied A. -/
theorem finite_parametrix_comparison
    (g : ℝ → SmoothRiemannianMetric I M) (K P : KernelFunction M)
    (a b : ℝ) (N : ℕ) (A h₀ : ℝ) :
    finiteParametrixComparisonStatement g K P a b N A h₀ := by
  intro _ hg hK hP hδ hN _ _ hR
  exact finiteRemainderLaw_of_residualBound hg hK hP hδ (by linarith) hR

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
