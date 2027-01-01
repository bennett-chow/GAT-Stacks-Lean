/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.MixedJetLipschitz
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # Actual spatial derivatives of uniformly convergent mixed jets -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Calculus
open DifferentialGeometry.Analysis
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Consecutive actual spatial jet limits are a genuine Fréchet derivative
pair on the open spatial domain, at every available time. The canonical curry
map identifies the multilinear successor with the linear derivative. -/
theorem hasFDerivAt_mixed_jet_limit
    {J : Set ℝ} {U V : Set E} (hJ : UniqueDiffOn ℝ J)
    (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U)
    {f : ℕ → ℝ → E → F}
    (hf : ∀ n, ContDiffOn ℝ ∞ (Function.uncurry (f n)) (J ×ˢ U))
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
  let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E) F
  have hc (n : ℕ) : ContDiffOn ℝ ∞
      (fun y => iteratedDerivWithin k (fun s => f n s y) J t) U :=
    (time_iteratedDerivWithin_contDiffOn hJ hU (hf n) k).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun y hy => ⟨ht, hy⟩)
  have hderiv (n : ℕ) (y : E) (hy : y ∈ V) :
      HasFDerivAt
        (fun z => iteratedFDeriv ℝ m
          (fun w => iteratedDerivWithin k (fun s => f n s w) J t) z)
        (e (iteratedFDeriv ℝ (m + 1)
          (fun w => iteratedDerivWithin k (fun s => f n s w) J t) y)) y := by
    rw [iteratedFDeriv_succ_eq_comp_left]
    simp only [Function.comp_apply, e, LinearIsometryEquiv.apply_symm_apply]
    exact (((hc n).contDiffAt (hU.mem_nhds (hVU hy))).differentiableAt_iteratedFDeriv (m := m)
      (by exact_mod_cast ENat.natCast_lt_top m)).hasFDerivAt
  apply hasFDerivAt_of_tendstoUniformlyOn
    (l := atTop) (g := fun y => g (t, y)) (g' := fun y => e (g' (t, y))) hV
    ((e.isometry.uniformContinuous.comp_tendstoUniformlyOn hconv').comp (fun y => (t, y)) |>.mono
      (fun y hy => ⟨ht, hy⟩)) hderiv
  · intro y hy
    exact hconv.tendsto_at ⟨ht, hy⟩
  · exact hx

end RicciFlow.Analysis.Calculus
