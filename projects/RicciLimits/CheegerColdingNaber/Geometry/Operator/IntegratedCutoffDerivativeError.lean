/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Operator.CutoffDerivativeError
import CheegerColdingNaber.Geometry.Metric.GradientGramDerivative
import CheegerColdingNaber.Geometry.Operator.GradientEnergySupport
import Mathlib.MeasureTheory.Integral.Bochner.Set
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-! Collar bounds for actual gradient differences on compact domains. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual gradient difference of a cutoff product is controlled by scalar
square mass and gradient energy on the collar where the cutoff may change. -/
theorem integral_gradient_cutoff_mul_sub_le_collar
    (g : SmoothRiemannianMetric I M) {K U V : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hV : IsOpen V) (hKU : K ⊆ U)
    (μ : Measure K) [IsFiniteMeasure μ] {f χ : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hχ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ U)
    (hχ01 : ∀ x ∈ K, χ x ∈ Icc 0 1) (hχV : EqOn χ (fun _ => 1) V)
    {C : ℝ} (hχC : ∀ x ∈ K, normGradSqFun g χ x ≤ C) :
    (∫ x : K, g.inner x
      (gradFun g (fun y => χ y * f y) x - gradFun g f x)
      (gradFun g (fun y => χ y * f y) x - gradFun g f x) ∂μ) ≤
        2 * (∫ x : K in {x | (x : M) ∉ V}, normGradSqFun g f x ∂μ) +
        2 * C * (∫ x : K in {x | (x : M) ∉ V}, (f x) ^ 2 ∂μ) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let w := fun y => χ y * f y - f y
  let S : Set K := {x | (x : M) ∉ V}
  have hS : MeasurableSet S := hV.measurableSet.compl.preimage measurable_subtype_coe
  have hw : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ w U := (hχ.mul hf).sub hf
  have hfC : Continuous (fun x : K => f x) := (hf.continuousOn.mono hKU).domRestrict
  have hEC : Continuous (fun x : K => normGradSqFun g f x) :=
    ((contMDiffOn_inner_gradFun g hU hf hf).continuousOn.mono hKU).domRestrict
  have hwC : Continuous (fun x : K => normGradSqFun g w x) :=
    ((contMDiffOn_inner_gradFun g hU hw hw).continuousOn.mono hKU).domRestrict
  have hfi : Integrable (fun x : K => (f x) ^ 2) μ :=
    (hfC.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hEi : Integrable (fun x : K => normGradSqFun g f x) μ :=
    hEC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hwi : Integrable (fun x : K => normGradSqFun g w x) μ :=
    hwC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgrad (x : K) : gradFun g w x =
      gradFun g (fun y => χ y * f y) x - gradFun g f x :=
    Geometry.Connection.gradFun_sub g
      (((hχ.mul hf).contMDiffAt (hU.mem_nhds (hKU x.property))).mdifferentiableAt (by simp))
      ((hf.contMDiffAt (hU.mem_nhds (hKU x.property))).mdifferentiableAt (by simp))
  have hbound : Integrable (fun x : K =>
      2 * normGradSqFun g f x + 2 * C * (f x) ^ 2) μ :=
    (hEi.const_mul 2).add (hfi.const_mul (2 * C))
  have hle : (∫ x : K, normGradSqFun g w x ∂μ) ≤
      ∫ x : K, S.indicator (fun x =>
        2 * normGradSqFun g f x + 2 * C * (f x) ^ 2) x ∂μ := by
    apply integral_mono hwi (hbound.indicator hS)
    intro x
    by_cases hxV : (x : M) ∈ V
    · rw [indicator_of_notMem (show x ∉ S from fun hx => hx hxV)]
      have heq : w =ᶠ[𝓝 (x : M)] fun _ => (0 : ℝ) := by
        filter_upwards [hV.mem_nhds hxV] with y hy
        dsimp only [w]
        rw [hχV hy, one_mul, sub_self]
      have hz : gradFun g w x = 0 := gradFun_eq_zero_of_eventuallyEq_zero g heq
      change normGradSqFun g w x ≤ 0
      rw [normGradSqFun_def, hz, map_zero]
    · rw [indicator_of_mem (show x ∈ S from hxV)]
      change normGradSqFun g w x ≤ _
      rw [normGradSqFun_def, hgrad]
      exact inner_gradFun_cutoff_mul_sub_le g
        ((hf.contMDiffAt (hU.mem_nhds (hKU x.property))).mdifferentiableAt (by simp))
        ((hχ.contMDiffAt (hU.mem_nhds (hKU x.property))).mdifferentiableAt (by simp))
        (hχ01 x x.property) (hχC x x.property)
  rw [integral_indicator hS,
    integral_add ((hEi.const_mul 2).integrableOn) ((hfi.const_mul (2 * C)).integrableOn),
    integral_const_mul, integral_const_mul] at hle
  simpa only [normGradSqFun_def, hgrad] using hle
/-- On a compact domain with any finite measure, cutting off inside an open
set where the cutoff equals one costs only scalar, gradient and Laplacian mass
on its complement. The actual source Laplacians occur on both sides. -/
theorem integral_laplacian_cutoff_mul_sub_sq_le_collar
    (g : SmoothRiemannianMetric I M) {K U V : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hV : IsOpen V) (hKU : K ⊆ U)
    (μ : Measure K) [IsFiniteMeasure μ] {f χ : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hχ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ χ U)
    (hχ01 : ∀ x ∈ K, χ x ∈ Icc 0 1) (hχV : EqOn χ (fun _ => 1) V)
    {C : ℝ} (hχC : ∀ x ∈ K, normGradSqFun g χ x ≤ C)
    (hχLap : ∀ x ∈ K, |laplacian (LeviCivita g) g χ x| ≤ C) :
    (∫ x : K, (laplacian (LeviCivita g) g (fun y => χ y * f y) x -
      laplacian (LeviCivita g) g f x) ^ 2 ∂μ) ≤
        4 * (∫ x : K in {x | (x : M) ∉ V}, (laplacian (LeviCivita g) g f x) ^ 2 ∂μ) +
        4 * C ^ 2 * (∫ x : K in {x | (x : M) ∉ V}, (f x) ^ 2 ∂μ) +
        8 * C * (∫ x : K in {x | (x : M) ∉ V}, normGradSqFun g f x ∂μ) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let L := laplacian (LeviCivita g) g f
  let A := laplacian (LeviCivita g) g (fun y => χ y * f y)
  let S : Set K := {x | (x : M) ∉ V}
  have hS : MeasurableSet S := hV.measurableSet.compl.preimage measurable_subtype_coe
  have hfC : Continuous (fun x : K => f x) := (hf.continuousOn.mono hKU).domRestrict
  have hLC : Continuous (fun x : K => L x) :=
    ((contMDiffOn_laplacian_leviCivita g hU hf).continuousOn.mono hKU).domRestrict
  have hAC : Continuous (fun x : K => A x) :=
    ((contMDiffOn_laplacian_leviCivita g hU (hχ.mul hf)).continuousOn.mono hKU).domRestrict
  have hEC : Continuous (fun x : K => normGradSqFun g f x) :=
    ((contMDiffOn_inner_gradFun g hU hf hf).continuousOn.mono hKU).domRestrict
  have hfi : Integrable (fun x : K => (f x) ^ 2) μ :=
    (hfC.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hLi : Integrable (fun x : K => (L x) ^ 2) μ :=
    (hLC.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hEi : Integrable (fun x : K => normGradSqFun g f x) μ :=
    hEC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have herror : Integrable (fun x : K => (A x - L x) ^ 2) μ :=
    ((hAC.sub hLC).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hbound : Integrable (fun x : K =>
      4 * (L x) ^ 2 + 4 * C ^ 2 * (f x) ^ 2 + 8 * C * normGradSqFun g f x) μ :=
    ((hLi.const_mul 4).add (hfi.const_mul (4 * C ^ 2))).add (hEi.const_mul (8 * C))
  have hle : (∫ x : K, (A x - L x) ^ 2 ∂μ) ≤
      ∫ x : K, S.indicator (fun x =>
        4 * (L x) ^ 2 + 4 * C ^ 2 * (f x) ^ 2 + 8 * C * normGradSqFun g f x) x ∂μ := by
    apply integral_mono herror (hbound.indicator hS)
    intro x
    by_cases hxV : (x : M) ∈ V
    · rw [indicator_of_notMem (show x ∉ S from fun hx => hx hxV)]
      have heq : (fun y => χ y * f y) =ᶠ[𝓝 (x : M)] f := by
        filter_upwards [hV.mem_nhds hxV] with y hy
        rw [hχV hy, one_mul]
      have hsame := laplacian_congr_of_eventuallyEq (LeviCivita g) g
        ((hχ.mul hf).contMDiffAt (hU.mem_nhds (hKU x.property)))
        (hf.contMDiffAt (hU.mem_nhds (hKU x.property))) heq
      change (A x - L x) ^ 2 ≤ 0
      change A x = L x at hsame
      rw [hsame, sub_self, zero_pow (by decide : 2 ≠ 0)]
    · rw [indicator_of_mem (show x ∈ S from hxV)]
      exact laplacian_cutoff_mul_sub_sq_le g hU (hKU x.property)
        hf hχ (hχ01 x x.property) (hχC x x.property) (hχLap x x.property)
  have hpairI : Integrable (fun x : K => 4 * (L x) ^ 2 + 4 * C ^ 2 * (f x) ^ 2)
      (μ.restrict S) := by
    simpa only [IntegrableOn, Pi.add_apply] using!
      (((hLi.const_mul 4).add (hfi.const_mul (4 * C ^ 2))).integrableOn (s := S))
  rw [integral_indicator hS, integral_add hpairI ((hEi.const_mul (8 * C)).integrableOn),
    integral_add ((hLi.const_mul 4).integrableOn) ((hfi.const_mul (4 * C ^ 2)).integrableOn),
    integral_const_mul, integral_const_mul, integral_const_mul] at hle
  exact hle

end DifferentialGeometry
