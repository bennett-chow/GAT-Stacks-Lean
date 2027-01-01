/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.FixedPolePairingDerivative
import RicciFlow.Analysis.Integration.Integral.PowerBound

/-!
# Fixed-pole signed Duhamel comparison with the exact coefficient

The actual signed residual may have any real exponent greater than minus
one. The exact caller-supplied coefficient is retained at both endpoints.
Only later time/space regularity at this one earlier pole is required.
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

/-- Actual signed Duhamel comparison for every real residual exponent
strictly greater than minus one. Both endpoint limits, genuine spatial
and time integrability, the negative sign and the exact coefficient follow. -/
theorem fixedPole_signedDuhamel_of_realPowerBound
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {u : ℝ → M → ℝ} {y : M}
    {a b s A h₀ α : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (hK : IsEvolvingHeatKernel g a b K)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioc s b ×ˢ univ))
    (hδ : FixedPoleSignedApproximateIdentity g u s b y) (has : a ≤ s)
    (hα : -1 < α)
    (hR : ∀ t : ℝ, s < t → t ≤ b → t - s ≤ h₀ → ∀ x : M,
      |fixedPoleResidual g u s b x t| ≤ A * (t - s) ^ α) :
    ∀ t : ℝ, s < t → t ≤ b → t - s ≤ h₀ → ∀ x : M,
      (∀ r ∈ Ioo s t, Integrable
        (fun z => K x t z r * fixedPoleResidual g u s b z r) (sliceVolume g r)) ∧
      IntegrableOn (fun r => ∫ z, K x t z r * fixedPoleResidual g u s b z r
        ∂sliceVolume g r) (Ioo s t) ∧
      K x t y s - u t x =
        -(∫ r in Ioo s t, ∫ z, K x t z r * fixedPoleResidual g u s b z r ∂sliceVolume g r) ∧
      |K x t y s - u t x| ≤ A / (α + 1) * (t - s) ^ (α + 1) := by
  intro t hst htb hcap x
  let D (r : ℝ) := ∫ z, K x t z r * fixedPoleResidual g u s b z r ∂sliceVolume g r
  have hspace (r : ℝ) (hr : r ∈ Ioo s t) :
      Integrable (fun z => K x t z r * fixedPoleResidual g u s b z r) (sliceVolume g r) := by
    have hc := (continuousOn_fixedPoleResidual hu hg has).comp_continuous
      (f := fun z : M => (r, z)) (continuous_const.prodMk continuous_id)
      (fun z => ⟨⟨hr.1, hr.2.trans_le htb⟩, mem_univ z⟩)
    exact hK.integrableEarlier r t (has.trans hr.1.le) hr.2 htb x _ hc
  have hb (r : ℝ) (hr : r ∈ Ioo s t) :
      |D r| ≤ A * (r - s) ^ α := by
    have hi : Integrable (fun z => K x t z r) (sliceVolume g r) := by
      simpa only [mul_one] using hK.integrableEarlier r t (has.trans hr.1.le) hr.2 htb x
        (fun _ => 1) continuous_const
    have hbound : ∀ z : M, ‖K x t z r * fixedPoleResidual g u s b z r‖ ≤
        K x t z r * (A * (r - s) ^ α) := by
      intro z
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hK.positive r t
        (has.trans hr.1.le) hr.2 htb x z), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hR r hr.1 (hr.2.le.trans htb)
        (by linarith [hr.2]) z)
        (hK.positive r t (has.trans hr.1.le) hr.2 htb x z).le
    have hn := norm_integral_le_of_norm_le
      (hi.mul_const (A * (r - s) ^ α))
      (Eventually.of_forall hbound)
    simpa only [D, Real.norm_eq_abs, integral_mul_const,
      hK.mass r t (has.trans hr.1.le) hr.2 htb x, one_mul] using hn
  have hc : ContinuousOn D (Ioo s t) :=
    fixedPole_residual_pairing_continuousOn hg hK.smooth hu has htb x
  obtain ⟨hi, hbound⟩ := integrableOn_and_abs_integral_le_of_power_bound hst.le hα
    (hc.aestronglyMeasurable measurableSet_Ioo) hb
  have hder (r : ℝ) (hr : r ∈ Ioo s t) :
      HasDerivAt (fun q => ∫ z, K x t z q * u q z ∂sliceVolume g q) (D r) r :=
    fixedPole_pairing_hasDerivAt hg hK hu has htb hr x
  have hleft := fixedPole_pairing_tendsto_initial hK.smooth hδ has hst htb x
  have hright := fixedPole_pairing_tendsto_terminal hK hu.continuousOn has hst htb x
  rw [nhdsWithin_Ioo_eq_nhdsGT hst] at hleft
  rw [nhdsWithin_Ioo_eq_nhdsLT hst] at hright
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hst hder
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).mpr hi) hleft hright
  rw [intervalIntegral.integral_of_le hst.le, integral_Ioc_eq_integral_Ioo] at hFTC
  have he : K x t y s - u t x = -(∫ r in Ioo s t, D r) := by linarith only [hFTC]
  refine ⟨hspace, hi, he, ?_⟩
  rw [he, abs_neg]
  exact hbound

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
