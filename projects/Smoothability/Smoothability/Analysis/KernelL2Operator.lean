/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Analysis.FirstOrderCancellationL2
public import Smoothability.Analysis.FirstOrderCancellation
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Actual L2 kernel operators and first-order two-term convergence. Kernel
linearity and representative independence are derived from actual integrals;
all uniform estimates in the final consumer come from the proved kernels.
The generic statements use mathlib's total Bochner integral. For incomplete W
that integral is defined to be zero; a nontrivial integral interpretation
therefore requires a complete target, as in both actual chiral spinor consumers.
Separate row integrability alone does not remove this completeness caveat. -/
public section
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ContDiff
namespace Smoothability.KernelL2Operator
open Smoothability.FirstOrderKernelMoment Smoothability.FirstOrderCancellationL2
  Smoothability.FirstOrderCancellation
variable {X Y V W : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (μ : Measure X) (ν : Measure Y)

/-- A fixed genuine kernel satisfying the separately proved Schur output gives
an actual continuous-linear map of L2 classes, with no chosen-representative law
assumed. The later first-order consumer supplies every estimate internally. -/
theorem exists_integralKernelCLM (K : X × Y → V →L[ℝ] W) (L : ℝ≥0)
    (h : ∀ u : Y → V, MemLp u 2 ν →
      (∀ᵐ x ∂μ, Integrable (fun y => K (x, y) (u y)) ν) ∧
      MemLp (fun x => ∫ y, K (x, y) (u y) ∂ν) 2 μ ∧
      eLpNorm (fun x => ∫ y, K (x, y) (u y) ∂ν) 2 μ ^ 2 ≤
        (L : ℝ≥0∞)^2 * eLpNorm u 2 ν ^ 2) :
    ∃ T : Lp V 2 ν →L[ℝ] Lp W 2 μ, ‖T‖ ≤ L ∧
      ∀ u : Y → V, ∀ hu : MemLp u 2 ν,
        ⇑(T (hu.toLp u)) =ᵐ[μ] (fun x => ∫ y, K (x, y) (u y) ∂ν) := by
  let F : (Y → V) → X → W := fun u x => ∫ y, K (x, y) (u y) ∂ν
  have hcongr {u v : Y → V} (huv : u =ᵐ[ν] v) : F u = F v := by
    funext x
    apply integral_congr_ae
    exact huv.mono fun y hy => by change K (x, y) (u y) = K (x, y) (v y); rw [hy]
  let Tlin : Lp V 2 ν →ₗ[ℝ] Lp W 2 μ :=
    { toFun := fun u => (h u (Lp.memLp u)).2.1.toLp (F u)
      map_add' := by
        intro u v
        apply Lp.ext
        have hleft := (h (⇑(u+v)) (Lp.memLp (u+v))).2.1.coeFn_toLp
        have hright := Lp.coeFn_add ((h u (Lp.memLp u)).2.1.toLp (F u))
          ((h v (Lp.memLp v)).2.1.toLp (F v))
        filter_upwards [hleft, hright, (h u (Lp.memLp u)).2.1.coeFn_toLp,
          (h v (Lp.memLp v)).2.1.coeFn_toLp, (h u (Lp.memLp u)).1,
          (h v (Lp.memLp v)).1] with x hx hy hux hvx hiu hiv
        rw [hx, hy, Pi.add_apply]
        change F (⇑(u+v)) x = _
        change _ = F u x at hux
        change _ = F v x at hvx
        rw [hux, hvx]
        rw [hcongr (Lp.coeFn_add u v)]
        dsimp [F]
        simp_rw [map_add]
        exact integral_add hiu hiv
      map_smul' := by
        intro c u
        apply Lp.ext
        have hleft := (h (⇑(c • u)) (Lp.memLp (c • u))).2.1.coeFn_toLp
        have hright := Lp.coeFn_smul c ((h u (Lp.memLp u)).2.1.toLp (F u))
        filter_upwards [hleft, hright, (h u (Lp.memLp u)).2.1.coeFn_toLp] with x hx hy hux
        change _ = ⇑(c • (h u (Lp.memLp u)).2.1.toLp (F u)) x
        rw [hx, hy, Pi.smul_apply]
        change _ = F u x at hux
        rw [hux]
        change F (⇑(c • u)) x = c • F u x
        rw [hcongr (Lp.coeFn_smul c u)]
        dsimp [F]
        simp_rw [map_smul]
        exact integral_smul c _ }
  have hb (u : Lp V 2 ν) : ‖Tlin u‖ ≤ (L : ℝ) * ‖u‖ := by
    have he : eLpNorm (F u) 2 μ ≤ (L : ℝ≥0∞) * eLpNorm u 2 ν := by
      apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2)).mp
      simpa only [ENNReal.rpow_ofNat, mul_pow] using (h u (Lp.memLp u)).2.2
    change ‖(h u (Lp.memLp u)).2.1.toLp (F u)‖ ≤ _
    rw [Lp.norm_toLp, Lp.norm_def]
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top u)) he
  refine ⟨Tlin.mkContinuous L hb, Tlin.mkContinuous_norm_le L.coe_nonneg hb, ?_⟩
  intro u hu
  change ⇑((h (hu.toLp u) (Lp.memLp (hu.toLp u))).2.1.toLp (F (hu.toLp u))) =ᵐ[μ] F u
  exact (h (hu.toLp u) (Lp.memLp (hu.toLp u))).2.1.coeFn_toLp.trans
    (Eventually.of_forall fun x => congrFun (hcongr hu.coeFn_toLp) x)

end Smoothability.KernelL2Operator

namespace Smoothability.KernelL2Operator
open Smoothability.FirstOrderKernelMoment Smoothability.FirstOrderCancellationL2
  Smoothability.FirstOrderCancellation
variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- The actual signed two-term expression, with its necessary plus sign. -/
@[expose] def twoTerm (a : E → V →L[ℝ] W) (ρ : E → ℝ) (ε : ℝ) (v : E)
    (u : E → V) (x : E) : W :=
  (∫ y, coefficientDerivativeKernel a ρ ε v (x, y) (u y) ∂μ) +
    (∫ y, derivativeCoefficientKernel a ρ ε v (x, y) (u y) ∂μ)

/-- The canonical two-term kernels produce an actual uniformly bounded L2
linear family, and the family converges to zero on EVERY L2 class. Bounds,
smooth-input cancellation and density are all supplied by proved producers. -/
theorem exists_twoTerm_family_tendsto_zero
    {ρ : E → ℝ} (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ)
    {a : E → V →L[ℝ] W} (ha : ContDiff ℝ 1 a)
    {C : ℝ≥0} (hlip : LipschitzWith C a) (v : E) :
    ∃ B : ℝ≥0, ∃ T : ℝ → Lp V 2 μ →L[ℝ] Lp W 2 μ,
      (∀ ε, ‖T ε‖ ≤ B) ∧
      (∀ ε, 0 < ε → ∀ u : E → V, ∀ hu : MemLp u 2 μ,
        ⇑(T ε (hu.toLp u)) =ᵐ[μ] twoTerm μ a ρ ε v u) ∧
      ∀ u : Lp V 2 μ, Tendsto (fun ε => T ε u) (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  classical
  obtain ⟨L₁, hL₁⟩ := exists_uniform_coefficient_derivative_kernel_bound μ hρ hc hlip v
  obtain ⟨L₂, hL₂⟩ :=
    exists_derivative_coefficient_kernel_uniform_bound μ hρ.continuous hc ha hlip v
  have hex (ε : ℝ) : ∃ T : Lp V 2 μ →L[ℝ] Lp W 2 μ,
      ‖T‖ ≤ (L₁+L₂ : ℝ≥0) ∧
      (0 < ε → ∀ u : E → V, ∀ hu : MemLp u 2 μ,
        ⇑(T (hu.toLp u)) =ᵐ[μ] twoTerm μ a ρ ε v u) := by
    by_cases hε : 0 < ε
    · obtain ⟨T₁, hT₁, he₁⟩ := exists_integralKernelCLM μ μ
        (coefficientDerivativeKernel a ρ ε v) L₁ (hL₁ ε hε)
      obtain ⟨T₂, hT₂, he₂⟩ := exists_integralKernelCLM μ μ
        (derivativeCoefficientKernel a ρ ε v) L₂ (hL₂ ε hε)
      refine ⟨T₁+T₂, (norm_add_le T₁ T₂).trans (add_le_add hT₁ hT₂), ?_⟩
      intro _ u hu
      exact (Lp.coeFn_add (T₁ (hu.toLp u)) (T₂ (hu.toLp u))).trans
        ((he₁ u hu).add (he₂ u hu))
    · exact ⟨0, by simp only [norm_zero]; positivity, fun h => (hε h).elim⟩
  choose T hT he using hex
  refine ⟨L₁+L₂, T, hT, he, ?_⟩
  apply tendsto_zero_of_uniform_bound_of_smooth μ T hT
  intro g hgc hgs hg
  let du : E → V := fun y => fderiv ℝ g y v
  have hdu : MemLp du 2 μ :=
    ((hgs.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hgc.fderiv_apply ℝ v)
  have hcancel (ε : ℝ) (x : E) : twoTerm μ a ρ ε v g x =
      ∫ y, coefficientKernel a ρ ε (x, y) (du y) ∂μ := by
    have hdρ : ContDiff ℝ 1 (dilateKernel ρ ε) := by
      change ContDiff ℝ 1 (fun y : E => ε⁻¹ ^ Module.finrank ℝ E * ρ (ε⁻¹ • y))
      exact contDiff_const.mul (hρ.comp (by fun_prop))
    simpa only [twoTerm, coefficientDerivativeKernel, derivativeCoefficientKernel,
      coefficientKernel, _root_.smul_apply, du] using
      two_term_cancellation μ hdρ ha (hgs.of_le (by simp)) hgc x v
  apply tendsto_zero_iff_enorm_tendsto_zero.mpr
  have hz := tendsto_coefficient_kernel_eLpNorm_zero μ hρ.continuous hc hlip du hdu
  apply hz.congr'
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  rw [Lp.enorm_def]
  exact (eLpNorm_congr_ae ((he ε hε g hg).trans
    (Eventually.of_forall fun x => hcancel ε x))).symm

/-- Literal arbitrary-L2 first-order Friedrichs cancellation: the actual sum
of both integral terms tends to zero in L2, without weak partial derivatives of u. -/
theorem tendsto_twoTerm_eLpNorm_zero
    {ρ : E → ℝ} (hρ : ContDiff ℝ 1 ρ) (hc : HasCompactSupport ρ)
    {a : E → V →L[ℝ] W} (ha : ContDiff ℝ 1 a)
    {C : ℝ≥0} (hlip : LipschitzWith C a) (v : E)
    (u : E → V) (hu : MemLp u 2 μ) :
    Tendsto (fun ε => eLpNorm (twoTerm μ a ρ ε v u) 2 μ)
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  obtain ⟨_, T, _, he, hlim⟩ := exists_twoTerm_family_tendsto_zero μ hρ hc ha hlip v
  have ht := tendsto_zero_iff_enorm_tendsto_zero.mp (hlim (hu.toLp u))
  apply ht.congr'
  filter_upwards [eventually_mem_nhdsWithin] with ε hε
  rw [Lp.enorm_def]
  exact eLpNorm_congr_ae (he ε hε u hu)

end Smoothability.KernelL2Operator
