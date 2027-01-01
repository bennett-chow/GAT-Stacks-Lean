/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Volume.TransportSliceKernelMass

/-! # Continuous dependence of the common transport-slice mass coefficient -/

set_option autoImplicit false
noncomputable section
open Set
open RicciFlow.Bamler.HeatKernelBootstrap
namespace RicciFlow.Bamler.Volume

/-- The common coefficient varies continuously with all its geometric budgets.
The waiting time, terminal gap and relative past buffer stay positive; no
uniform positive margin needs to be supplied for this continuity statement. -/
theorem continuous_transportSliceKernelMassConstant {X : Type*} [TopologicalSpace X]
    {n : ℕ} (hn : 0 < n) {Y L δ m A Tminus Tplus α : X → ℝ}
    (hY : Continuous Y) (hL : Continuous L) (hδ : Continuous δ) (hm : Continuous m)
    (hA : Continuous A) (hTm : Continuous Tminus) (hTp : Continuous Tplus)
    (hα : Continuous α) (hL0 : ∀ x, 0 ≤ L x) (hδ0 : ∀ x, 0 < δ x)
    (hm0 : ∀ x, 0 < m x) (hα0 : ∀ x, 0 < α x) :
    Continuous (fun x => transportSliceKernelMassConstant n
      (Y x) (L x) (δ x) (m x) (A x) (Tminus x) (Tplus x) (α x)) := by
  have hκ : Continuous (fun x => (n : ℝ) * L x / (2 * δ x)) :=
    (continuous_const.mul hL).div (continuous_const.mul hδ)
      (fun x => (mul_pos (by norm_num : (0 : ℝ) < 2) (hδ0 x)).ne')
  have hk : Continuous (fun x => kernelBound n ((n : ℝ) * L x / (2 * δ x))) :=
    (continuousOn_kernelBound hn).comp_continuous hκ (fun x =>
      div_nonneg (mul_nonneg (Nat.cast_nonneg n) (hL0 x))
        (mul_pos (by norm_num : (0 : ℝ) < 2) (hδ0 x)).le)
  have hp : Continuous (fun x => m x ^ ((n : ℝ) / 2)) :=
    hm.rpow_const (fun x => Or.inl (hm0 x).ne')
  have hparams : Continuous (fun x => (A x, Tminus x, Tplus x, α x)) :=
    hA.prodMk (hTm.prodMk (hTp.prodMk hα))
  have hv := (continuousOn_transportSliceVolumeConstant n).comp_continuous
    hparams (fun x => hα0 x)
  exact ((hk.div hp (fun x => (Real.rpow_pos_of_pos (hm0 x) _).ne')).mul hY.rexp).mul hv

end RicciFlow.Bamler.Volume
