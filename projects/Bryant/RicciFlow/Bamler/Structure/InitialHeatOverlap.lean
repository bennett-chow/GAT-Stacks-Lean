/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.DistanceExpansionRegularity
import RicciFlow.Analysis.Inequalities.ExponentialPowerComparison
import RicciFlow.MeasureTheory.Integral.ExponentialOverlap

/-! # Initial heat-test overlap from kernel power comparison

Jensen under the first conjugate probability replaces the measurable-set
argument in the proof of Bamler III `Prop_dist_expansion_almost_ss`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow.Entropy DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Structure

/-- The positive Jensen lower overlap, with both scales, entropy anchor,
power-comparison coefficient, and actual Nash entropy retained. -/
def selfsimilarHeatOverlapLower (n : ℕ) (σ τ W C l N : ℝ) : ℝ :=
  (perelmanDensityPrefactor n σ * Real.exp ((τ / σ) * W) *
    Real.exp ((Real.log (perelmanDensityPrefactor n τ) - Real.log C) / l) /
      perelmanDensityPrefactor n τ) *
    Real.exp (-(τ / σ + l⁻¹ - 1) * (N + (n : ℝ) / 2))

theorem selfsimilarHeatOverlapLower_pos (n : ℕ) {σ τ W C l N : ℝ}
    (hσ : 0 < σ) (hτ : 0 < τ) : 0 < selfsimilarHeatOverlapLower n σ τ W C l N := by
  exact mul_pos (div_pos (mul_pos (mul_pos (prefactor_pos n hσ) (Real.exp_pos _))
    (Real.exp_pos _)) (prefactor_pos n hτ)) (Real.exp_pos _)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : ℝ → SmoothRiemannianMetric I M) (s : ℝ) :
    IsFiniteMeasure (sliceVolume g s) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)

/-- A power comparison of the actual kernels gives an explicit positive
heat-test overlap. No measurable-set construction or flow equation is
assumed; compactness supplies all integrability needed by Jensen. -/
theorem integral_selfsimilarHeatTest_ge_of_kernel_power_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t T₀ T₁ W C l : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hat : a ≤ t)
    (ht₀ : t < T₀) (h₀b : T₀ ≤ b) (ht₁ : t < T₁) (h₁b : T₁ ≤ b)
    (hst : s < t) (hC : 0 < C) (hl : 0 < l) (p q : M)
    (hpow : ∀ x, K p T₀ x t ≤ C * (K q T₁ x t) ^ l) :
    selfsimilarHeatOverlapLower (Module.finrank ℝ E) (t - s) (T₀ - t) W C l
      (pointedNashEntropy g K t T₀ p) ≤
        ∫ x, selfsimilarHeatTest g K T₀ s p W t x ∂conjugateKernelMeasure g K T₁ q t := by
  let n := Module.finrank ℝ E
  let f := kernelPotential g K t T₀ p
  let μ := sliceVolume g t
  let ν := μ.withDensity (fun x => ENNReal.ofReal (K p T₀ x t))
  let c₀ := perelmanDensityPrefactor n (T₀ - t)
  let c₁ := Real.exp ((Real.log c₀ - Real.log C) / l)
  let α := (T₀ - t) / (t - s)
  let c₂ := perelmanDensityPrefactor n (t - s) * Real.exp (α * W)
  have hc₀ : 0 < c₀ := prefactor_pos n (sub_pos.mpr ht₀)
  have hc₁ : 0 ≤ c₁ := (Real.exp_pos _).le
  have hc₂ : 0 ≤ c₂ := (mul_pos (prefactor_pos n (sub_pos.mpr hst)) (Real.exp_pos _)).le
  have hν : ν = conjugateKernelMeasure g K T₀ p t :=
    (conjugateKernelMeasure_of_lt g K ht₀ p).symm
  let : IsProbabilityMeasure ν := by
    rw [hν]
    exact hK.isProbabilityMeasure_conjugate hat ht₀.le h₀b p
  have hf := kernelPotential_contMDiff hK hat ht₀ h₀b p
  have hu : Continuous (fun x => K p T₀ x t) :=
    (hK.smooth.contMDiff_spatial hat ht₀ h₀b).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hv : Continuous (fun x => K q T₁ x t) :=
    (hK.smooth.contMDiff_spatial hat ht₁ h₁b).continuous.comp
      (continuous_const.prodMk continuous_id)
  have heq (x : M) : K p T₀ x t = c₀ * Real.exp (-f x) := by
    have hd := density_potential n (fun y => K p T₀ y t) (sub_pos.mpr ht₀)
      (hK.positive t T₀ hat ht₀ h₀b p)
    rw [perelmanPotential_eq_kernelPotential hK hat ht₀ h₀b p] at hd
    exact (congrFun hd x).symm
  have hvlower (x : M) : c₁ * Real.exp (-l⁻¹ * f x) ≤ K q T₁ x t := by
    apply Real.exp_lower_of_density_power_comparison hc₀ hC hl
      (hK.positive t T₁ hat ht₁ h₁b q x)
    rw [← heq]
    exact hpow x
  have htest (x : M) : c₂ * Real.exp (-α * f x) = selfsimilarHeatTest g K T₀ s p W t x := by
    dsimp only [c₂, α, f, selfsimilarHeatTest, perelmanDensity]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hfi : Integrable f ν :=
    hf.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hei : Integrable (fun x => Real.exp (-(α + l⁻¹ - 1) * f x)) ν :=
    (Real.continuous_exp.comp (continuous_const.mul hf.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hii : Integrable (fun x => (c₂ * Real.exp (-α * f x)) * K q T₁ x t) μ :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul hf.continuous))).mul hv).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hh := exponential_overlap_lower_bound hc₀ hc₁ hc₂ hu.aemeasurable
    (Eventually.of_forall heq) (Eventually.of_forall hvlower) hfi hei hii
  have hmean : (∫ x, f x ∂ν) = pointedNashEntropy g K t T₀ p + (n : ℝ) / 2 := by
    rw [hν, pointedNashEntropy_eq_integral_potential hK hat ht₀ h₀b p]
    ring
  rw [hmean] at hh
  change selfsimilarHeatOverlapLower n (t - s) (T₀ - t) W C l
    (pointedNashEntropy g K t T₀ p) ≤ _ at hh
  apply hh.trans_eq
  rw [conjugateKernelMeasure_of_lt g K ht₁,
    integral_withDensity_ofReal hv.aemeasurable
      (Eventually.of_forall fun x => (hK.positive t T₁ hat ht₁ h₁b q x).le)]
  apply integral_congr_ae
  filter_upwards with x
  rw [htest]
  ring

end RicciFlow.Bamler.Structure
