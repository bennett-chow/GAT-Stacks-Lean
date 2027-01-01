/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.CrossSolitonErrorTransfer
import RicciFlow.Bamler.Entropy.CrossPotentialEvolution
import RicciFlow.Analysis.Calculus.IntegralMeanValue

/-! # A small first-pole scalar mean at a good time -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A later-pole scalar-soliton error controls scalar curvature averaged
against the first-pole measure. Nonnegativity of |∇f|² is the only
pointwise inequality; all spatial integrability is derived. -/
theorem integral_later_tau_scalar_le_of_cross_error_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b t T U W A Y η : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hat : a ≤ t) (htT : t ≤ T) (htU : t < U)
    (hTb : T ≤ b) (hUb : U ≤ b) (p q : M)
    (hmean : (∫ x, kernelPotential g K t U q x ∂conjugateKernelMeasure g K T p t) ≤ A)
    (hW : -Y ≤ W)
    (herror : (∫ x, |perelmanDifferentialBracket (g t) (U - t)
      (kernelPotential g K t U q) x - W - 2 * kernelSolitonTrace g K t U q x|
        ∂conjugateKernelMeasure g K T p t) ≤ η) :
    (U - t) * (∫ x, metricScalarAt (g t) x ∂conjugateKernelMeasure g K T p t) ≤
      A + Y + η := by
  let f := kernelPotential g K t U q
  let B := kernelSolitonTrace g K t U q
  let E := fun x => perelmanDifferentialBracket (g t) (U - t) f x - W - 2 * B x
  let ν := conjugateKernelMeasure g K T p t
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate hat htT hTb p
  have hf := kernelPotential_contMDiff hK hat htU hUb q
  have hB : Continuous B :=
    (continuous_const.mul ((metricScalar_smooth (g t)).continuous.add
      (contMDiff_laplacian_leviCivita (g t) hf).continuous)).sub continuous_const
  have hE : Continuous E :=
    ((perelmanDifferentialBracket_contMDiff (g t) (U - t) hf).continuous.sub
      continuous_const).sub (continuous_const.mul hB)
  have hi {v : M → ℝ} (hv : Continuous v) : Integrable v ν :=
    hv.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfi := hi hf.continuous
  have hEi := hi hE.abs
  have hRi := hi (metricScalar_smooth (g t)).continuous
  have hp (x : M) : (U - t) * metricScalarAt (g t) x ≤ f x - W + |E x| := by
    have hg := mul_nonneg (sub_pos.mpr htU).le (normGradSqFun_nonneg (g t) f x)
    have he : E x = -(U - t) * (normGradSqFun (g t) f x + metricScalarAt (g t) x) + f x - W := by
      dsimp only [E, B, kernelSolitonTrace, perelmanDifferentialBracket, f]
      ring
    have hh := neg_le_abs (E x)
    rw [he] at hh ⊢
    nlinarith only [hh, hg]
  have hh : (∫ x, (U - t) * metricScalarAt (g t) x ∂ν) ≤
      ∫ x, (f x - W) + |E x| ∂ν := by
    apply integral_mono (hRi.const_mul (U - t)) ((hfi.sub (integrable_const W)).add hEi)
    intro x
    exact hp x
  erw [integral_const_mul, integral_add (hfi.sub (integrable_const W)) hEi,
    integral_sub hfi (integrable_const W)] at hh
  simp only [integral_const, probReal_univ, one_smul] at hh
  change (U - t) * (∫ x, metricScalarAt (g t) x ∂ν) ≤ A + Y + η
  linarith only [hh, hmean, hW, herror]

/-- A small time-integrated cross-pole scalar error gives a good slice
where the first backward-time scalar expectation is O(θ). The coefficient
uses only the potential-mean and entropy budgets and positive pole separation. -/
theorem exists_good_time_tau_scalar_le_of_cross_error_le
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b T U W A Y β θ : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a < T - 2 * θ) (hTb : T ≤ b) (hUb : U ≤ b)
    (hcarrier : Ioo a U ⊆ J.carrier) (hθ : 0 < θ) (hβ : 0 < β)
    (hsep : β ≤ U - T) (hA : 0 ≤ A) (hY : 0 ≤ Y) (hW : -Y ≤ W) (p q : M)
    (hmean : ∀ t ∈ Icc (T - 2 * θ) (T - θ),
      (∫ x, kernelPotential S.base.metric K t U q x
        ∂conjugateKernelMeasure S.base.metric K T p t) ≤ A)
    (herror : (∫ t in (T - 2 * θ)..(T - θ), ∫ x,
      |perelmanDifferentialBracket (S.base.metric t) (U - t)
        (kernelPotential S.base.metric K t U q) x - W -
          2 * kernelSolitonTrace S.base.metric K t U q x|
            ∂conjugateKernelMeasure S.base.metric K T p t) ≤ θ) :
    ∃ t ∈ Icc (T - 2 * θ) (T - θ),
      (∫ x, (T - t) * metricScalarAt (S.base.metric t) x
        ∂conjugateKernelMeasure S.base.metric K T p t) ≤ (2 * (A + Y + 1) / β) * θ := by
  let G := fun t => ∫ x,
    |perelmanDifferentialBracket (S.base.metric t) (U - t)
      (kernelPotential S.base.metric K t U q) x - W -
        2 * kernelSolitonTrace S.base.metric K t U q x|
          ∂conjugateKernelMeasure S.base.metric K T p t
  have hTU : T < U := sub_pos.mp (hβ.trans_le hsep)
  have ht (t : ℝ) (hh : t ∈ Icc (T - 2 * θ) (T - θ)) : t ∈ Ioo a (min T U) :=
    ⟨ha.trans_le hh.1, lt_min (hh.2.trans_lt (sub_lt_self T hθ))
      ((hh.2.trans_lt (sub_lt_self T hθ)).trans hTU)⟩
  have hGc : ContinuousOn G (Icc (T - 2 * θ) (T - θ)) := by
    have hc := (integral_exp_cross_potential_scalar_soliton_error_continuousOn S hS hK hg
      hTb hUb hcarrier p q W 2 0).mono (fun t hh => ht t hh)
    simpa only [zero_mul, Real.exp_zero, mul_one] using hc
  obtain ⟨t, htt, hGt⟩ := exists_time_le_of_integral_le_mul
    (by linarith only [hθ] : T - 2 * θ < T - θ) hGc
    (C := 1) (by convert herror using 1; ring)
  have htT : t < T := (ht t htt).2.trans_le (min_le_left _ _)
  have htU : t < U := htT.trans hTU
  have hb := integral_later_tau_scalar_le_of_cross_error_le hK (ht t htt).1.le htT.le htU
    hTb hUb p q (hmean t htt) hW hGt
  have hB : 0 ≤ A + Y + 1 := by positivity
  have hβτ : β ≤ U - t := by linarith only [hsep, htT]
  have hR : (∫ x, metricScalarAt (S.base.metric t) x
      ∂conjugateKernelMeasure S.base.metric K T p t) ≤ (A + Y + 1) / β := by
    have hh : (∫ x, metricScalarAt (S.base.metric t) x
        ∂conjugateKernelMeasure S.base.metric K T p t) ≤ (A + Y + 1) / (U - t) := by
      apply (le_div_iff₀ (sub_pos.mpr htU)).mpr
      simpa only [mul_comm] using hb
    exact hh.trans (div_le_div_of_nonneg_left hB hβ hβτ)
  refine ⟨t, htt, ?_⟩
  calc
    _ = (T - t) * (∫ x, metricScalarAt (S.base.metric t) x
      ∂conjugateKernelMeasure S.base.metric K T p t) := integral_const_mul _ _
    _ ≤ (T - t) * ((A + Y + 1) / β) :=
      mul_le_mul_of_nonneg_left hR (sub_pos.mpr htT).le
    _ ≤ (2 * θ) * ((A + Y + 1) / β) := mul_le_mul_of_nonneg_right
      (by linarith only [htt.1]) (div_nonneg hB hβ.le)
    _ = _ := by ring

end RicciFlow.Bamler.Structure
