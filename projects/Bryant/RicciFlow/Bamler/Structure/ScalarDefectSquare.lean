/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedInnerSlab
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.WeightedSquares

/-! # Scalar soliton defect squared on the actual inner slab -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An actual scalar defect square is controlled by the actual Hessian/Ricci
energy and the outer Nash bound. The anchor `W` is arbitrary. -/
theorem integral_scalar_defect_sq_le_curvature_on_inner_slab
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T r Y : ℝ} (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ha : a ≤ T - 2 * r ^ 2) (hr : 0 < r) (hTb : T ≤ b)
    (ht : t ∈ Ico (T - (19 / 10) * r ^ 2) T) (p : M) (W : ℝ)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - 2 * r ^ 2) T p) :
    let f := kernelPotential S.base.metric K t T p
    let w := perelmanDifferentialBracket (S.base.metric t) (T - t) f
    (∫ x, (w x - W) ^ 2 ∂conjugateKernelMeasure S.base.metric K T p t) ≤
      10 * (weightedPotentialLowerConstant (Module.finrank ℝ E) Y) ^ 2 +
        50 * (Module.finrank ℝ E : ℝ) ^ 2 + 2 * W ^ 2 +
        400 * ((Module.finrank ℝ E : ℝ) + 2) * (T - t) ^ 2 *
          ∫ x, normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) f x) +
            normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
            ∂conjugateKernelMeasure S.base.metric K T p t := by
  let n : ℝ := Module.finrank ℝ E
  let B := weightedPotentialLowerConstant (Module.finrank ℝ E) Y
  let f := kernelPotential S.base.metric K t T p
  let w := perelmanDifferentialBracket (S.base.metric t) (T - t) f
  let Hsq := fun x => normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) f x)
  let Asq := fun x => normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x)
  let ν := conjugateKernelMeasure S.base.metric K T p t
  let μ := riemannianVolumeMeasure (I := I) (M := M) (S.base.metric t)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hr2 := sq_pos_of_pos hr
  have hat : a < t := by linarith only [ha, ht.1, hr2]
  have hτ : 0 < T - t := sub_pos.mpr ht.2
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate hat.le ht.2.le hTb p
  have hf := kernelPotential_contMDiff hK hat.le ht.2 hTb p
  have hu : ContMDiff I 𝓘(ℝ) ∞ (fun x => K p T x t) :=
    (hK.smooth.contMDiff_spatial hat.le ht.2 hTb).comp (contMDiff_const.prodMk contMDiff_id)
  have hpos := hK.positive t T hat.le ht.2 hTb p
  have hcanon := perelmanPotential_eq_kernelPotential hK hat.le ht.2 hTb p
  have hw : Continuous w :=
    (perelmanDifferentialBracket_contMDiff (S.base.metric t) (T - t) hf).continuous
  have hH : Continuous Hsq := (normSq_hessTensorAt_contMDiff (S.base.metric t) hf).continuous
  have hA : Continuous Asq := by
    simpa only [metricRicci_apply] using
      (Tensor.RSTensor.normSq0S_smooth (S.base.metric t) (metricRicci (S.base.metric t))).continuous
  have hi {v : M → ℝ} (hc : Continuous v) : Integrable v ν :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hconvert (v : M → ℝ) : (∫ x, v x ∂ν) = ∫ x, K p T x t * v x ∂μ := by
    dsimp only [ν, μ]
    rw [conjugateKernelMeasure_of_lt S.base.metric K ht.2,
      integral_withDensity_eq_integral_toReal_smul
        hu.continuous.measurable.ennreal_ofReal (by simp)]
    simp only [sliceVolume, ENNReal.toReal_ofReal (hpos _).le, smul_eq_mul]
  have hpot := kernelPotential_ge_on_inner_slab S hS hflow hcarrier hg hK ha hr hTb ht p hN
  have hv (x : M) :=
    kernel_perelmanDifferentialBracket_nonpos S hS hflow hg hK hat.le ht.2 hTb p x
  have hb := integral_density_exp_bracket_sq_le (α := 0) (B := B) (S.base.metric t)
    hτ hu hpos (by norm_num) (le_max_left _ _)
    (fun x => by rw [hcanon]; exact hpot x) (fun x => by rw [hcanon]; exact hv x)
  dsimp only at hb
  rw [hcanon] at hb
  simp only [zero_mul, Real.exp_zero, mul_one] at hb
  have hmass : (∫ x, K p T x t ∂μ) = 1 := by
    have hh := hconvert (fun _ => 1)
    simpa using hh.symm
  dsimp only [μ] at hmass
  have hbase : (∫ x, w x ^ 2 ∂ν) ≤ 5 * B ^ 2 + 25 * n ^ 2 +
      (200 * (n + 2) * (T - t) ^ 2) * (∫ x, Hsq x ∂ν) +
      (25 * n * (T - t) ^ 2) * (∫ x, Asq x ∂ν) := by
    rw [hconvert, hconvert Hsq, hconvert Asq]
    simpa only [hmass, mul_one] using hb
  have hsum : (∫ x, Hsq x + Asq x ∂ν) = (∫ x, Hsq x ∂ν) + ∫ x, Asq x ∂ν :=
    integral_add (hi hH) (hi hA)
  have hAsq : 0 ≤ ∫ x, Asq x ∂ν := integral_nonneg (fun x => normSq0S_nonneg _ _ _ _)
  have hcoeff : (25 * n * (T - t) ^ 2) * (∫ x, Asq x ∂ν) ≤
      (200 * (n + 2) * (T - t) ^ 2) * (∫ x, Asq x ∂ν) := by
    apply mul_le_mul_of_nonneg_right _ hAsq
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith only [hn]
  have hdefect : (∫ x, (w x - W) ^ 2 ∂ν) ≤ 2 * (∫ x, w x ^ 2 ∂ν) + 2 * W ^ 2 := by
    have hh := integral_mono (hi ((hw.sub continuous_const).pow 2))
      (hi ((continuous_const.mul (hw.pow 2)).add continuous_const))
      (fun x => show (w x - W) ^ 2 ≤ 2 * w x ^ 2 + 2 * W ^ 2 by
        nlinarith only [sq_nonneg (w x + W)])
    erw [integral_add ((hi (hw.pow 2)).const_mul 2) (integrable_const _),
      integral_const_mul, integral_const] at hh
    simpa using hh
  change (∫ x, (w x - W) ^ 2 ∂ν) ≤
    10 * B ^ 2 + 50 * n ^ 2 + 2 * W ^ 2 +
      400 * (n + 2) * (T - t) ^ 2 * (∫ x, Hsq x + Asq x ∂ν)
  rw [hsum]
  nlinarith only [hbase, hcoeff, hdefect]

end RicciFlow.Bamler.Structure
