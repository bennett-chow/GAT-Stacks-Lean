/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialSeparationMass

/-! # Transferring the three actual separation errors to their own measures -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Restricted-measure comparisons transfer the scalar and gradient errors
in the spatial mass-overlap theorem to their original pole measures. All
spatial integrability is derived from the actual kernel potentials. -/
theorem kernel_mass_overlap_of_transferred_separation_errors
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s T U V r ρ Y Z B c C : ℝ} {A : Set M}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hsT : s < T)
    (hTb : T ≤ b) (hUb : U ≤ b) (p q z : M)
    (hρ : ρ ∈ Ioc (0 : ℝ) 1) (hτj : ρ ≤ V - s) (horder : V ≤ U)
    (hτi : U - s ≤ 2 * ρ) (hA : MeasurableSet A)
    (hR : ∀ x ∈ A, -1 ≤ metricScalarAt (g s) x)
    (hWi : -Y ≤ pointedNashEntropy g K (U - r ^ 2) U q)
    (hWj : pointedNashEntropy g K (V - r ^ 2) V z ≤ 0)
    (hflo : ∀ x ∈ A, -B ≤ kernelPotential g K s U q x)
    (hfhi : ∀ x ∈ A, kernelPotential g K s U q x ≤ Z) (hc : c ≤ 2 * ρ)
    (hC : 0 ≤ C)
    (htransj : (conjugateKernelMeasure g K U q s).restrict A ≤
      ENNReal.ofReal C • conjugateKernelMeasure g K V z s)
    (htrans0 : (conjugateKernelMeasure g K U q s).restrict A ≤
      ENNReal.ofReal C • conjugateKernelMeasure g K T p s) :
    let fi := kernelPotential g K s U q
    let fj := kernelPotential g K s V z
    let ei := fun x => |-(U - s) * (normGradSqFun (g s) fi x + metricScalarAt (g s) x) +
      fi x - pointedNashEntropy g K (U - r ^ 2) U q|
    let ej := fun x => |-(V - s) * (normGradSqFun (g s) fj x + metricScalarAt (g s) x) +
      fj x - pointedNashEntropy g K (V - r ^ 2) V z|
    let eg := fun x => |normGradSqFun (g s) (fun y => (U - s) * fi y - (V - s) * fj y) x - c|
    (conjugateKernelMeasure g K U q s).real A -
      ((∫ x, ei x ∂conjugateKernelMeasure g K U q s) +
        C * (∫ x, ej x ∂conjugateKernelMeasure g K V z s) +
        (C / ρ) * (∫ x, eg x ∂conjugateKernelMeasure g K T p s)) ≤
      Real.exp (22 * (1 + |Y| + |Z|) + B) * (conjugateKernelMeasure g K V z s).real A := by
  dsimp only
  let fi := kernelPotential g K s U q
  let fj := kernelPotential g K s V z
  let ei := fun x => |-(U - s) * (normGradSqFun (g s) fi x + metricScalarAt (g s) x) +
    fi x - pointedNashEntropy g K (U - r ^ 2) U q|
  let ej := fun x => |-(V - s) * (normGradSqFun (g s) fj x + metricScalarAt (g s) x) +
    fj x - pointedNashEntropy g K (V - r ^ 2) V z|
  let eg := fun x => |normGradSqFun (g s) (fun y => (U - s) * fi y - (V - s) * fj y) x - c|
  let μ := conjugateKernelMeasure g K U q s
  let ν := conjugateKernelMeasure g K V z s
  let ν₀ := conjugateKernelMeasure g K T p s
  have hsV : s < V := sub_pos.mp (hρ.1.trans_le hτj)
  have hsU : s < U := hsV.trans_le horder
  let : IsProbabilityMeasure μ := hK.isProbabilityMeasure_conjugate has hsU.le hUb q
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate has hsV.le (horder.trans hUb) z
  let : IsProbabilityMeasure ν₀ := hK.isProbabilityMeasure_conjugate has hsT.le hTb p
  have hfi := kernelPotential_contMDiff hK has hsU hUb q
  have hfj := kernelPotential_contMDiff hK has hsV (horder.trans hUb) z
  have hRc := (metricScalar_smooth (g s)).continuous
  have heic : Continuous ei :=
    (((continuous_const.mul ((normGradSqFun_contMDiff (g s) hfi).continuous.add hRc)).add
      hfi.continuous).sub continuous_const).abs
  have hejc : Continuous ej :=
    (((continuous_const.mul ((normGradSqFun_contMDiff (g s) hfj).continuous.add hRc)).add
      hfj.continuous).sub continuous_const).abs
  have hd : ContMDiff I 𝓘(ℝ) ∞ (fun y => (U - s) * fi y - (V - s) * fj y) :=
    (contMDiff_const.mul hfi).sub (contMDiff_const.mul hfj)
  have hegc : Continuous eg := ((normGradSqFun_contMDiff (g s) hd).continuous.sub
    continuous_const).abs
  have hii : Integrable ei μ :=
    heic.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hji : Integrable ej ν :=
    hejc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgi : Integrable eg ν₀ :=
    hegc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hja : IntegrableOn ej A μ :=
    (hji.smul_measure ENNReal.ofReal_ne_top).mono_measure htransj
  have hga : IntegrableOn eg A μ :=
    (hgi.smul_measure ENNReal.ofReal_ne_top).mono_measure htrans0
  have hbi : (∫ x in A, ei x ∂μ) ≤ ∫ x, ei x ∂μ :=
    integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall (fun x => abs_nonneg _)) hii
  have hbj : (∫ x in A, ej x ∂μ) ≤ C * ∫ x, ej x ∂ν := by
    have hh := integral_mono_measure htransj
      (Filter.Eventually.of_forall (fun x => abs_nonneg _))
      (hji.smul_measure ENNReal.ofReal_ne_top)
    simpa only [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul] using hh
  have hbg : (∫ x in A, eg x ∂μ) ≤ C * ∫ x, eg x ∂ν₀ := by
    have hh := integral_mono_measure htrans0
      (Filter.Eventually.of_forall (fun x => abs_nonneg _))
      (hgi.smul_measure ENNReal.ofReal_ne_top)
    simpa only [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul] using hh
  have he : (∫ x in A, ei x + ej x + eg x / ρ ∂μ) ≤
      (∫ x, ei x ∂μ) + C * (∫ x, ej x ∂ν) + (C / ρ) * (∫ x, eg x ∂ν₀) := by
    have hija : IntegrableOn (fun x => ei x + ej x) A μ := hii.integrableOn.add hja
    rw [integral_add hija (hga.div_const ρ),
      integral_add hii.integrableOn hja, integral_div]
    have hh := add_le_add (add_le_add hbi hbj) (div_le_div_of_nonneg_right hbg hρ.1.le)
    convert hh using 1
    ring
  have hm := kernel_mass_overlap_of_integrated_separation_errors hK has hUb q z
    hρ hτj horder hτi hA hR hWi hWj hflo hfhi hc
  exact (sub_le_sub_left he _).trans hm

end RicciFlow.Bamler.Structure
