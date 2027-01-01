/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ImproveCoordinateSupport
import RicciFlow.Analysis.Heat.Evolving.KernelEvolutionApproximation
import RicciFlow.Analysis.Heat.Evolving.GradientEnergyTriangle
import RicciFlow.Analysis.Heat.Evolving.HeatResidualRestriction

/-! # The heat evolution of a truncated coordinate

The analytic step of Bamler III, proof of `Lem_improve_coordinate`, after the claim.
For `ỹ = φ ∘ u` with `|φ| ≤ Z` and `y'` the heat evolution of `ỹ` from time `s`, the
spacetime closeness of `y'` to `u` on a later band is bounded by the heat residual
`R = ∫∫ |□ ỹ|` and the truncation error `Q = ∫∫ ((u - ỹ)² + |∇(u - ỹ)|²)`.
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

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- The pointwise triangle inequality for value and gradient squares. -/
theorem sq_add_normGradSq_sub_le_two (g₀ : SmoothRiemannianMetric I M) {f h k : M → ℝ}
    {z : M} (hf : MDifferentiableAt I 𝓘(ℝ) f z) (hh : MDifferentiableAt I 𝓘(ℝ) h z)
    (hk : MDifferentiableAt I 𝓘(ℝ) k z) :
    (f z - h z) ^ 2 + normGradSqFun g₀ (fun w => f w - h w) z ≤
      2 * (((f z - k z) ^ 2 + normGradSqFun g₀ (fun w => f w - k w) z) +
        ((h z - k z) ^ 2 + normGradSqFun g₀ (fun w => h w - k w) z)) := by
  have hp := normGradSqFun_add_add_sub g₀ (f := fun w => f w - k w) (h := fun w => h w - k w)
    (hf.sub hk) (hh.sub hk)
  have hsame : (fun w => (f w - k w) - (h w - k w)) = fun w => f w - h w := by
    funext w; ring
  rw [hsame] at hp
  have hn := normGradSqFun_nonneg g₀ (fun w => (f w - k w) + (h w - k w)) z
  nlinarith only [hp, hn, sq_nonneg (f z - k z + (h z - k z))]

/-- The spacetime closeness of the heat evolution of a bounded truncation. -/
theorem improveCoordinate_closeness_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s s' d Z : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hss' : s ≤ s') (hs'd : s' ≤ d) (hdb : d < b) (x : M)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφZ : ∀ r, |φ r| ≤ Z) :
    let ν := fun t => conjugateKernelMeasure g K b x t
    let q := fun t z => φ (u t z)
    let v := kernelEvolution g K s (q s)
    let R := ∫ t in s..d, ∫ z,
      |derivWithin (fun r => q r z) (Icc s d) t -
        laplacian (LeviCivita (g t)) (g t) (q t) z| ∂ν t
    let Q := ∫ t in s..d, ∫ z,
      (u t z - q t z) ^ 2 + normGradSqFun (g t) (fun w => u t w - q t w) z ∂ν t
    (∫ t in s'..d, ∫ z,
      (v t z - u t z) ^ 2 + normGradSqFun (g t) (fun w => v t w - u t w) z ∂ν t) ≤
      2 * ((d - s) * (4 * Z * R) + 2 * Z * R + Q) := by
  intro ν q v R Q
  have hsd : s ≤ d := hss'.trans hs'd
  have hsb : s < b := hsd.trans_lt hdb
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans (hφZ 0)
  have htime : Icc s d ⊆ Icc a b := fun t ht => ⟨has.trans ht.1, ht.2.trans hdb.le⟩
  have hmetric := hg.contMDiffOn.mono (prod_mono htime Subset.rfl)
  have hslice (f : ℝ → M → ℝ)
      (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f) (Icc s d ×ˢ univ))
      (t : ℝ) (ht : t ∈ Icc s d) : ContMDiff I 𝓘(ℝ) ∞ (f t) :=
    contMDiffOn_univ.mp (hf.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨ht, mem_univ _⟩))
  have hq : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry q) (Icc s d ×ˢ univ) :=
    hφ.contMDiff.comp_contMDiffOn hu
  have hq₀ : ContMDiff I 𝓘(ℝ) ∞ (q s) := hslice q hq s ⟨le_rfl, hsd⟩
  have hv : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry v) (Icc s d ×ˢ univ) :=
    (hK.smoothInitial s ⟨has, hsb⟩ (q s) hq₀).mono
      (prod_mono (Icc_subset_Icc le_rfl hdb.le) Subset.rfl)
  -- The energy estimate on `[s, t]`.
  have hR0 : 0 ≤ R := intervalIntegral.integral_nonneg hsd
    (fun t _ => integral_nonneg (fun z => abs_nonneg _))
  have henergy (t : ℝ) (ht : t ∈ Icc s d) :
      (∫ z, (v t z - q t z) ^ 2 ∂ν t) +
        2 * (∫ r in s..t, ∫ z, normGradSqFun (g r) (fun w => v r w - q r w) z ∂ν r) ≤
      4 * Z * R := by
    have he := kernelEvolution_square_energy_error_le hK hg has ht.1 (ht.2.trans_lt hdb)
      le_rfl x q (hq.mono (prod_mono (Icc_subset_Icc le_rfl ht.2) Subset.rfl))
      (fun r _ z => hφZ _)
    have hmono := integral_abs_heat_residualWithin_mono_subband hK hg has le_rfl ht.1 ht.2
      hdb le_rfl x q hq
    have hm := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 4 * Z)
    exact he.trans hm
  have hpt (t : ℝ) (ht : t ∈ Icc s d) : (∫ z, (v t z - q t z) ^ 2 ∂ν t) ≤ 4 * Z * R := by
    have h0 : 0 ≤ ∫ r in s..t, ∫ z, normGradSqFun (g r) (fun w => v r w - q r w) z ∂ν r :=
      intervalIntegral.integral_nonneg ht.1
        (fun r _ => integral_nonneg (fun z => normGradSqFun_nonneg _ _ _))
    linarith only [henergy t ht, h0]
  have hgrad : (∫ t in s..d, ∫ z, normGradSqFun (g t) (fun w => v t w - q t w) z ∂ν t) ≤
      2 * Z * R := by
    have h0 : 0 ≤ ∫ z, (v d z - q d z) ^ 2 ∂ν d := integral_nonneg (fun z => sq_nonneg _)
    linarith only [henergy d ⟨hsd, le_rfl⟩, h0]
  have hsqc (f : ℝ → M → ℝ)
      (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f) (Icc s d ×ˢ univ)) :
      ContinuousOn (Function.uncurry fun t z => f t z ^ 2) (Icc s d ×ˢ univ) :=
    hf.continuousOn.pow 2
  have hsq : (∫ t in s..d, ∫ z, (v t z - q t z) ^ 2 ∂ν t) ≤ (d - s) * (4 * Z * R) := by
    have hint : IntervalIntegrable (fun t => ∫ z, (v t z - q t z) ^ 2 ∂ν t) volume s d :=
      (hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hsb) le_rfl x htime
        (fun t z => (v t z - q t z) ^ 2)
        (hsqc (fun t z => v t z - q t z) (hv.sub hq))).intervalIntegrable_of_Icc hsd
    have hh := intervalIntegral.integral_mono_on hsd hint intervalIntegrable_const hpt
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hh
  -- Continuity of the integrands.
  have hc (f : ℝ → M → ℝ)
      (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f) (Icc s d ×ˢ univ)) :
      ContinuousOn (Function.uncurry fun t z => f t z ^ 2 + normGradSqFun (g t) (f t) z)
        (Icc s d ×ˢ univ) :=
    (hf.continuousOn.pow 2).add (gradient_norm_sq_continuousOn_family g hmetric f hf)
  have hvu := hv.sub hu
  have hvq := hv.sub hq
  have huq := hu.sub hq
  -- Restriction to the later band.
  have hFi : IntervalIntegrable (fun t => ∫ z,
      (v t z - u t z) ^ 2 + normGradSqFun (g t) (fun w => v t w - u t w) z ∂ν t) volume s d :=
    (hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hsb) le_rfl x htime _
      (hc (fun t z => v t z - u t z) hvu)).intervalIntegrable_of_Icc hsd
  have hsub := intervalIntegral.integral_mono_interval hss' hs'd le_rfl
    (Filter.Eventually.of_forall (fun t => integral_nonneg (fun z =>
      add_nonneg (sq_nonneg _) (normGradSqFun_nonneg _ _ _)))) hFi
  -- The pointwise triangle inequality.
  have htri := moving_integral_le_const_mul_add hK hg has hsd hdb le_rfl x
    (fun t z => (v t z - u t z) ^ 2 + normGradSqFun (g t) (fun w => v t w - u t w) z)
    (fun t z => (v t z - q t z) ^ 2 + normGradSqFun (g t) (fun w => v t w - q t w) z)
    (fun t z => (u t z - q t z) ^ 2 + normGradSqFun (g t) (fun w => u t w - q t w) z)
    (hc (fun t z => v t z - u t z) hvu) (hc (fun t z => v t z - q t z) hvq)
    (hc (fun t z => u t z - q t z) huq) 2 (fun t ht z =>
      sq_add_normGradSq_sub_le_two (g t)
        ((hslice v hv t ht).mdifferentiableAt (by simp))
        ((hslice u hu t ht).mdifferentiableAt (by simp))
        ((hslice q hq t ht).mdifferentiableAt (by simp)))
  -- Splitting the evolution error.
  have hsplit := moving_integral_le_const_mul_add hK hg has hsd hdb le_rfl x
    (fun t z => (v t z - q t z) ^ 2 + normGradSqFun (g t) (fun w => v t w - q t w) z)
    (fun t z => (v t z - q t z) ^ 2)
    (fun t z => normGradSqFun (g t) (fun w => v t w - q t w) z)
    (hc (fun t z => v t z - q t z) hvq) (hsqc _ hvq)
    (gradient_norm_sq_continuousOn_family g hmetric (fun t z => v t z - q t z) hvq) 1
    (fun t _ z => (one_mul _).symm.le)
  rw [one_mul] at hsplit
  have hfin := mul_le_mul_of_nonneg_left
    (show (∫ t in s..d, ∫ z, (v t z - q t z) ^ 2 +
        normGradSqFun (g t) (fun w => v t w - q t w) z ∂ν t) + Q ≤
      (d - s) * (4 * Z * R) + 2 * Z * R + Q by linarith only [hsplit, hsq, hgrad])
    (by norm_num : (0 : ℝ) ≤ 2)
  exact hsub.trans (htri.trans hfin)

end RicciFlow.Bamler.Structure
