/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ImproveCoordinateSupport
import RicciFlow.Analysis.Heat.Evolving.MeanVariation
import RicciFlow.Analysis.Heat.Evolving.MomentComparison

/-! # The spacetime Gaussian tail of an almost linear coordinate

Bamler III, proof of `Lem_improve_coordinate`, the estimate `eq_int_T_theta_1_exp`.
At each time the coordinate is recentred by its conjugate mean, which differs from
the normalized mean by at most the heat residual. At times where the gradient
defect is at most `√δ` the almost linear Gaussian tail (Lemma 12.4) applies; at
the other times the tail is at most `δ^{-1/2}` times the defect. The tail is
measured by a continuous weight `ψ ≤ 1` supported where `|u| ≥ Z/2 - κ`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The spacetime tail of a coordinate with small heat residual and gradient defect,
given the one-time Gaussian tail `hL` at threshold `Z₀ √(b - t)`. -/
theorem improveCoordinate_tail_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s d t₀ T₀ Z κ δb δ₁ Z₀ c₀ : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsd : s ≤ d) (hdb : d < b) (hT₀ : b - s ≤ T₀) (x : M)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hres : (∫ t in s..d, ∫ z,
      |derivWithin (fun q => u q z) (Icc s d) t -
        laplacian (LeviCivita (g t)) (g t) (u t) z| ∂conjugateKernelMeasure g K b x t) ≤ δb)
    (hdef : (∫ t in s..d, ∫ z, |normGradSqFun (g t) (u t) z - 1|
      ∂conjugateKernelMeasure g K b x t) ≤ δb)
    (ht₀ : t₀ ∈ Icc s d) (hmean : (∫ z, u t₀ z ∂conjugateKernelMeasure g K b x t₀) = 0)
    (hδb : 0 < δb) (hδκ : δb ≤ κ) (hδ₁ : Real.sqrt δb ≤ δ₁) (hc₀ : 0 ≤ c₀)
    (hZ₀ : 0 ≤ Z₀) (hZ₀κ : Z₀ * Real.sqrt T₀ ≤ Z / 2 - 2 * κ)
    (hL : ∀ (t δ' : ℝ) (w : M → ℝ), a ≤ t → t < b → ContMDiff I 𝓘(ℝ) ∞ w →
      (∫⁻ z, ENNReal.ofReal |normGradSqFun (g t) w z - 1|
        ∂conjugateKernelMeasure g K b x t) ≤ ENNReal.ofReal δ' →
      δ' ≤ δ₁ → (∫ z, w z ∂conjugateKernelMeasure g K b x t) = 0 →
      conjugateKernelMeasure g K b x t {z | Z₀ * Real.sqrt (b - t) ≤ |w z|} ≤
        ENNReal.ofReal c₀)
    {ψ : ℝ → ℝ} (hψc : Continuous ψ) (hψ1 : ∀ r, ψ r ≤ 1)
    (hψs : ∀ r, ψ r ≠ 0 → Z / 2 - κ ≤ |r|) :
    (∫ t in s..d, ∫ z, ψ (u t z) ∂conjugateKernelMeasure g K b x t) ≤
      Real.sqrt δb + (d - s) * c₀ := by
  let ν := fun t => conjugateKernelMeasure g K b x t
  have htime : Icc s d ⊆ Icc a b := fun t ht => ⟨has.trans ht.1, ht.2.trans hdb.le⟩
  have hmetric := hg.contMDiffOn.mono (prod_mono htime Subset.rfl)
  have hslice (t : ℝ) (ht : t ∈ Icc s d) : ContMDiff I 𝓘(ℝ) ∞ (u t) :=
    contMDiffOn_univ.mp (hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨ht, mem_univ _⟩))
  have hsq : 0 < Real.sqrt δb := Real.sqrt_pos.mpr hδb
  let D := fun t => ∫ z, |normGradSqFun (g t) (u t) z - 1| ∂ν t
  have hDc : ContinuousOn (Function.uncurry fun t z => |normGradSqFun (g t) (u t) z - 1|)
      (Icc s d ×ˢ univ) :=
    ((gradient_norm_sq_continuousOn_family g hmetric u hu).sub continuousOn_const).abs
  -- The recentring constant is small.
  have hμ (t : ℝ) (ht : t ∈ Icc s d) : |∫ z, u t z ∂ν t| ≤ δb := by
    have hh := abs_conjugate_integral_sub_le_heat_residual hK hg has hdb le_rfl x u hu ht ht₀
    dsimp only at hh
    rw [hmean, sub_zero] at hh
    exact hh.trans hres
  -- The bound at one time.
  have hpt (t : ℝ) (ht : t ∈ Icc s d) :
      (∫ z, ψ (u t z) ∂ν t) ≤ D t / Real.sqrt δb + c₀ := by
    have hprob := hK.isProbabilityMeasure_conjugate (htime ht).1 (htime ht).2 le_rfl x
    have hD0 : 0 ≤ D t := integral_nonneg (fun z => abs_nonneg _)
    have hψi : Integrable (fun z => ψ (u t z)) (ν t) :=
      (hψc.comp (hslice t ht).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    by_cases hD : D t ≤ Real.sqrt δb
    · obtain ⟨μ, hμ_def⟩ : ∃ μ, μ = ∫ z, u t z ∂ν t := ⟨_, rfl⟩
      have hut := hslice t ht
      have hw : ContMDiff I 𝓘(ℝ) ∞ (fun z => u t z - μ) := hut.sub contMDiff_const
      have hDi : Integrable (fun z => |normGradSqFun (g t) (u t) z - 1|) (ν t) :=
        (continuousOn_univ.mp (ContinuousOn.uncurry_left t ht hDc)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hlint : (∫⁻ z, ENNReal.ofReal |normGradSqFun (g t) (fun z => u t z - μ) z - 1|
          ∂ν t) ≤ ENNReal.ofReal (Real.sqrt δb) := by
        have hcongr : (∫⁻ z, ENNReal.ofReal |normGradSqFun (g t) (fun z => u t z - μ) z - 1|
            ∂ν t) = ∫⁻ z, ENNReal.ofReal |normGradSqFun (g t) (u t) z - 1| ∂ν t := by
          apply lintegral_congr
          intro z
          rw [normGradSqFun_sub_const (g t) (hut.mdifferentiableAt (by simp)) μ]
        rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hDi
          (Filter.Eventually.of_forall (fun z => abs_nonneg _))]
        exact ENNReal.ofReal_le_ofReal hD
      have huti : Integrable (u t) (ν t) :=
        hut.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hwmean : (∫ z, (u t z - μ) ∂ν t) = 0 := by
        rw [integral_sub huti (integrable_const μ), integral_const, ← hμ_def]
        simp
      have hset := hL t (Real.sqrt δb) (fun z => u t z - μ) (htime ht).1
        (ht.2.trans_lt hdb) hw hlint hδ₁ hwmean
      let Sset := {z : M | Z₀ * Real.sqrt (b - t) ≤ |u t z - μ|}
      have hSm : MeasurableSet Sset :=
        (isClosed_le continuous_const (continuous_abs.comp hw.continuous)).measurableSet
      have hle : ∀ z, ψ (u t z) ≤ Sset.indicator (1 : M → ℝ) z := by
        intro z
        by_cases hz : ψ (u t z) = 0
        · rw [hz]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) z
        have hbig := hψs _ hz
        have hmem : z ∈ Sset := by
          have hμt := hμ t ht
          rw [← hμ_def] at hμt
          have hroot : Z₀ * Real.sqrt (b - t) ≤ Z₀ * Real.sqrt T₀ :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [ht.1])) hZ₀
          have htri : |u t z| - |μ| ≤ |u t z - μ| := abs_sub_abs_le_abs_sub _ _
          change Z₀ * Real.sqrt (b - t) ≤ |u t z - μ|
          linarith only [hroot, hZ₀κ, hbig, htri, hμt, hδκ]
        rw [Set.indicator_of_mem hmem, Pi.one_apply]
        exact hψ1 _
      have hint : (∫ z, ψ (u t z) ∂ν t) ≤ ∫ z, Sset.indicator (1 : M → ℝ) z ∂ν t :=
        integral_mono hψi ((integrable_const (1 : ℝ)).indicator hSm) hle
      rw [integral_indicator_one hSm] at hint
      have hreal : (ν t).real Sset ≤ c₀ :=
        ENNReal.toReal_le_of_le_ofReal hc₀ hset
      have hq : 0 ≤ D t / Real.sqrt δb := div_nonneg hD0 hsq.le
      linarith only [hint, hreal, hq]
    · have hone : (∫ z, ψ (u t z) ∂ν t) ≤ 1 := by
        have hh := integral_mono hψi (integrable_const (1 : ℝ)) (fun z => hψ1 (u t z))
        simpa using hh
      have hgt : 1 ≤ D t / Real.sqrt δb := by
        rw [le_div_iff₀ hsq, one_mul]
        exact (not_le.mp hD).le
      linarith only [hone, hgt, hc₀]
  -- Integration in time.
  have hfc : ContinuousOn (fun t => ∫ z, ψ (u t z) ∂ν t) (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt hdb)) le_rfl x
      htime (fun t z => ψ (u t z)) (hψc.comp_continuousOn hu.continuousOn)
  have hDcont : ContinuousOn D (Icc s d) :=
    hK.continuousOn_conjugate_moving_integral hg (has.trans_lt (hsd.trans_lt hdb)) le_rfl x
      htime _ hDc
  have hDint : IntervalIntegrable D volume s d := hDcont.intervalIntegrable_of_Icc hsd
  have hmono := intervalIntegral.integral_mono_on hsd (hfc.intervalIntegrable_of_Icc hsd)
    ((hDint.div_const (Real.sqrt δb)).add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_add (hDint.div_const _) intervalIntegrable_const,
    intervalIntegral.integral_div, intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hDle : (∫ t in s..d, D t) / Real.sqrt δb ≤ Real.sqrt δb := by
    rw [div_le_iff₀ hsq, Real.mul_self_sqrt hδb.le]
    exact hdef
  linarith only [hmono, hDle]

end RicciFlow.Bamler.Structure
