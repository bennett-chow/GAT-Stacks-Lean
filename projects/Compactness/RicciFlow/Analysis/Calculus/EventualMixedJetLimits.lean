/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.MixedJetLimitTime
import RicciFlow.Analysis.Calculus.MixedJetLimitSpace

/-! # Mixed-jet derivative identification after a local finite prefix -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Calculus
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Eventual smoothness on a fixed cylinder suffices to identify the original
closed-time derivative of its uniform mixed-jet limit. -/
theorem hasDerivWithinAt_mixed_jet_limit_of_eventually
    {a b : ℝ} (hab : a < b) {U V : Set E} (hU : IsOpen U) (hVU : V ⊆ U)
    {f : ℕ → ℝ → E → F}
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (Function.uncurry (f n)) (Icc a b ×ˢ U))
    (k m : ℕ) {g g' : ℝ × E → E [×m]→L[ℝ] F}
    (hconv : TendstoUniformlyOn
      (fun n p => iteratedFDeriv ℝ m
        (fun y => iteratedDerivWithin k (fun s => f n s y) (Icc a b) p.1) p.2)
      g atTop (Icc a b ×ˢ V))
    (hconv' : TendstoUniformlyOn
      (fun n p => iteratedFDeriv ℝ m
        (fun y => iteratedDerivWithin (k + 1) (fun s => f n s y) (Icc a b) p.1) p.2)
      g' atTop (Icc a b ×ˢ V))
    {t : ℝ} (ht : t ∈ Icc a b) {x : E} (hx : x ∈ V) :
    HasDerivWithinAt (fun s => g (s, x)) (g' (t, x)) (Icc a b) t := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hf
  exact hasDerivWithinAt_mixed_jet_limit hab hU hVU
    (fun n => hN (n + N) (Nat.le_add_left _ _)) k m
    (hconv.seq_tendstoUniformlyOn (fun n => n + N) (tendsto_add_atTop_nat N))
    (hconv'.seq_tendstoUniformlyOn (fun n => n + N) (tendsto_add_atTop_nat N)) ht hx

/-- Eventual smoothness on a fixed cylinder suffices to identify the actual
spatial derivative of its uniform mixed-jet limit on an open spatial subset. -/
theorem hasFDerivAt_mixed_jet_limit_of_eventually
    {J : Set ℝ} {U V : Set E} (hJ : UniqueDiffOn ℝ J)
    (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    {f : ℕ → ℝ → E → F}
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (Function.uncurry (f n)) (J ×ˢ U))
    (k m : ℕ) {g : ℝ × E → E [×m]→L[ℝ] F}
    {g' : ℝ × E → E [×(m + 1)]→L[ℝ] F}
    (hconv : TendstoUniformlyOn
      (fun n p => iteratedFDeriv ℝ m
        (fun y => iteratedDerivWithin k (fun s => f n s y) J p.1) p.2)
      g atTop (J ×ˢ V))
    (hconv' : TendstoUniformlyOn
      (fun n p => iteratedFDeriv ℝ (m + 1)
        (fun y => iteratedDerivWithin k (fun s => f n s y) J p.1) p.2)
      g' atTop (J ×ˢ V))
    {t : ℝ} (ht : t ∈ J) {x : E} (hx : x ∈ V) :
    HasFDerivAt (fun y => g (t, y))
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F (g' (t, x))) x := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hf
  exact hasFDerivAt_mixed_jet_limit hJ hU hV hVU
    (fun n => hN (n + N) (Nat.le_add_left _ _)) k m
    (hconv.seq_tendstoUniformlyOn (fun n => n + N) (tendsto_add_atTop_nat N))
    (hconv'.seq_tendstoUniformlyOn (fun n => n + N) (tendsto_add_atTop_nat N)) ht hx

end RicciFlow.Analysis.Calculus
