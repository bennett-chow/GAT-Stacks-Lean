/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.IntegralKernel.ContinuousKernelAction
import RicciFlow.Analysis.IntegralKernel.ContinuousPairing

/-!
# Continuous kernel reciprocity from actual integral duality

The two measures are retained separately. Compact continuity supplies genuine
Fubini integrability; full open support turns both continuous test pairings
into pointwise equality of the actual densities.
-/

set_option autoImplicit false
noncomputable section
open Set
namespace MeasureTheory
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace X] [CompactSpace Y] [T2Space X] [T2Space Y] [MeasurableSpace X] [MeasurableSpace Y]
  [BorelSpace X] [BorelSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y]

/-- Actual duality on all continuous test data determines the pointwise
transpose relation between two continuous kernels. -/
theorem kernel_eq_of_continuous_dual_actions (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure]
    (K : X × Y → ℝ) (L : Y × X → ℝ) (hK : Continuous K) (hL : Continuous L)
    (h : ∀ (φ : X → ℝ) (ψ : Y → ℝ), Continuous φ → Continuous ψ →
      (∫ x, (∫ y, K (y, x) * φ y ∂μ) * ψ x ∂ν) =
        ∫ y, φ y * (∫ x, L (x, y) * ψ x ∂ν) ∂μ) :
    ∀ y x, K (y, x) = L (x, y) := by
  have hpaired (ψ : Y → ℝ) (hψ : Continuous ψ) :
      (fun y => ∫ x, K (y, x) * ψ x ∂ν) =
        fun y => ∫ x, L (x, y) * ψ x ∂ν := by
    have hck : Continuous (fun y => ∫ x, K (y, x) * ψ x ∂ν) := by
      apply continuousOn_univ.mp
      exact continuousOn_integral_of_compact_support isCompact_univ
        (hK.mul (hψ.comp continuous_snd)).continuousOn
        (fun _ x _ hx => False.elim (hx (mem_univ x)))
    have hcl : Continuous (fun y => ∫ x, L (x, y) * ψ x ∂ν) := by
      apply continuousOn_univ.mp
      exact continuousOn_integral_of_compact_support isCompact_univ
        ((hL.comp continuous_swap).mul (hψ.comp continuous_snd)).continuousOn
        (fun _ x _ hx => False.elim (hx (mem_univ x)))
    apply eq_of_continuous_pairings μ hck hcl
    intro φ hφ
    have hswap := integral_continuous_kernel_action_swap μ ν ψ
      (fun p : Y × X => K (p.2, p.1)) φ hψ (hK.comp continuous_swap) hφ
    calc
      _ = ∫ y, φ y * (∫ x, ψ x * K (y, x) ∂ν) ∂μ := by simp only [mul_comm]
      _ = ∫ x, ψ x * (∫ y, φ y * K (y, x) ∂μ) ∂ν := hswap.symm
      _ = ∫ x, (∫ y, K (y, x) * φ y ∂μ) * ψ x ∂ν := by simp only [mul_comm]
      _ = _ := h φ ψ hφ hψ
      _ = _ := by simp only [mul_comm]
  intro y x
  apply congrFun (eq_of_continuous_pairings ν
    (hK.comp (continuous_const.prodMk continuous_id))
    (hL.comp (continuous_id.prodMk continuous_const)) ?_) x
  intro ψ hψ
  exact congrFun (hpaired ψ hψ) y

end MeasureTheory
