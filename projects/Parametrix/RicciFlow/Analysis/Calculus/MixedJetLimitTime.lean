/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.ClosedIntervalDerivativeLimit
import RicciFlow.Analysis.Calculus.MixedJetLipschitz

/-! # Actual time derivatives of uniformly convergent mixed jets -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Calculus
open DifferentialGeometry.Analysis
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Limits of consecutive actual time jets are the actual derivative pair on
the original closed interval, also at its top and bottom endpoints. Uniform
convergence concerns the same sequence and the same spatial subset. -/
theorem hasDerivWithinAt_mixed_jet_limit
    {a b : ℝ} (hab : a < b) {U V : Set E} (hU : IsOpen U) (hVU : V ⊆ U)
    {f : ℕ → ℝ → E → F}
    (hf : ∀ n, ContDiffOn ℝ ∞ (Function.uncurry (f n)) (Icc a b ×ˢ U))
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
  have hJ := uniqueDiffOn_Icc hab
  have hacc : Icc a b ⊆ closure (interior (Icc a b)) := by
    rw [closure_interior_Icc hab.ne]
  have hc (n l : ℕ) : ContDiffOn ℝ ∞
      (fun s => iteratedFDeriv ℝ m
        (fun y => iteratedDerivWithin l (fun r => f n r y) (Icc a b) s) x)
      (Icc a b) := by
    have hj := spatial_iteratedFDeriv_contDiffOn
      (G := fun s y => iteratedDerivWithin l (fun r => f n r y) (Icc a b) s) hU
      (time_iteratedDerivWithin_contDiffOn hJ hU (hf n) l) m
    exact hj.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun s hs => ⟨hs, hVU hx⟩)
  apply hasDerivWithinAt_Icc_of_uniform_limits
    (g := fun s => g (s, x)) (g' := fun s => g' (s, x))
    (fun n => (hc n k).continuousOn) (fun n => (hc n (k + 1)).continuousOn)
  · intro n s hs
    rw [← derivWithin_mixed_jet hJ hacc hU (hf n) k m hs (hVU hx)]
    exact ((hc n k).differentiableOn (by simp) s hs).hasDerivWithinAt
  · exact (hconv.comp (fun s => (s, x))).mono (fun s hs => ⟨hs, hx⟩)
  · exact (hconv'.comp (fun s => (s, x))).mono (fun s hs => ⟨hs, hx⟩)
  · exact ht

end RicciFlow.Analysis.Calculus
