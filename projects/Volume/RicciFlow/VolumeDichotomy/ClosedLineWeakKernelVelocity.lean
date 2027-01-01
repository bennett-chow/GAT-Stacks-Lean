/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.ProjIcc

/-! # Recovering the variation of a kernel along later-pole trajectories

The compact tests see a continuous candidate velocity in the earlier variable.
This determines the increments of the actual kernel pointwise, without a
prior differentiability hypothesis on its later pole.
-/
noncomputable section
open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
  [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Along any compact trajectory segment, the weak velocity against all compact
smooth tests determines the change of the kernel at each earlier point. -/
theorem closedLine_tested_kernel_increment (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    [SFinite μ] [μ.IsOpenPosMeasure] {a b : ℝ} (hab : a ≤ b)
    (K A : ℝ → M → ℝ)
    (hK : ContinuousOn (uncurry K) (Icc a b ×ˢ univ))
    (hA : ContinuousOn (uncurry A) (Icc a b ×ˢ univ))
    (hweak : ∀ ψ : M → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ ψ → HasCompactSupport ψ →
      ∀ t ∈ Icc a b, HasDerivAt (fun s => ∫ y, ψ y * K s y ∂μ) (∫ y, ψ y * A t y ∂μ) t) :
    ∀ y, K b y - K a y = ∫ t in a..b, A t y := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡 d)
  let : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin d)) M
  let A₁ (y : M) (t : ℝ) := A (projIcc a b hab t) y
  have hA₁ : Continuous (uncurry A₁) := hA.comp_continuous
    (f := fun p : M × ℝ => ((projIcc a b hab p.2 : ℝ), p.1))
    ((continuous_subtype_val.comp ((continuous_projIcc (h := hab)).comp continuous_snd)).prodMk
      continuous_fst)
    (fun p => ⟨(projIcc a b hab p.2).property,mem_univ _⟩)
  have hi : Continuous (fun y => ∫ t in a..b, A t y) := by
    apply (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hA₁ a b).congr
    intro y
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only [A₁]
    rw [projIcc_of_mem hab (uIcc_of_le hab ▸ ht)]
  have hslice (t : ℝ) (ht : t ∈ Icc a b) : Continuous (K t) :=
    hK.comp_continuous (continuous_const.prodMk continuous_id) fun y => ⟨ht,mem_univ y⟩
  have ha := hslice a (left_mem_Icc.mpr hab)
  have hb := hslice b (right_mem_Icc.mpr hab)
  have heq : (fun y => K b y - K a y) =ᵐ[μ] (fun y => ∫ t in a..b, A t y) := by
    apply ae_eq_of_integral_contMDiff_smul_eq (𝓡 d) (hb.sub ha).locallyIntegrable
      hi.locallyIntegrable
    intro ψ hψ hc
    let C := tsupport ψ
    have support (f : M → ℝ) : (∫ y in C, ψ y * f y ∂μ) = ∫ y, ψ y * f y ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    let G (t : ℝ) (y : M) := ψ y * A t y
    have hprod : Integrable (uncurry G) ((volume.restrict (uIoc a b)).prod (μ.restrict C)) := by
      rw [Measure.prod_restrict]
      have hcont : ContinuousOn (uncurry G) (Icc a b ×ˢ C) :=
        ((hψ.continuous.comp continuous_snd).continuousOn.mul hA).mono
          (prod_mono Subset.rfl (subset_univ C))
      apply (hcont.integrableOn_compact (μ := volume.prod μ) (isCompact_Icc.prod hc)).mono_set
      rw [uIoc_of_le hab]
      exact prod_mono Ioc_subset_Icc_self Subset.rfl
    have hInt : IntervalIntegrable (fun t => ∫ y, ψ y * A t y ∂μ) volume a b := by
      simpa only [G,uncurry_apply_pair,support] using
        intervalIntegrable_iff.mpr hprod.integral_prod_left
    have ft := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hweak ψ hψ hc t (uIcc_of_le hab ▸ ht)) hInt
    have sw := intervalIntegral_integral_swap hprod
    simp only [G, support] at sw
    simp_rw [intervalIntegral.integral_const_mul] at sw
    rw [support] at sw
    change (∫ y, ψ y * (K b y - K a y) ∂μ) = ∫ y, ψ y * (∫ t in a..b, A t y) ∂μ
    simp_rw [mul_sub]
    rw [integral_sub (f := fun y => ψ y * K b y) (g := fun y => ψ y * K a y)
      ((hψ.continuous.mul hb).integrable_of_hasCompactSupport hc.mul_right)
      ((hψ.continuous.mul ha).integrable_of_hasCompactSupport hc.mul_right)]
    exact ft.symm.trans sw
  exact fun y => congrFun (Measure.eq_of_ae_eq heq (hb.sub ha) hi) y

end RicciFlow.VolumeDichotomy
