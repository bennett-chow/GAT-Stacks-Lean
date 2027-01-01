/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.CylinderDifferential
import RicciFlow.Analysis.Calculus.LinearDerivativeRecursion
import Mathlib.Topology.Algebra.UniformConvergence
import Mathlib.Topology.UniformSpace.UniformConvergence

/-! # All mixed jets control all full spacetime jets, including closed times -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RicciFlow.Analysis.Calculus.Compactness
open DifferentialGeometry.Analysis
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform convergence of every actual mixed time/spatial jet implies uniform
convergence of every full spacetime derivative within the same cylinder. The
spatial dimension is arbitrary and the original time endpoints are retained. -/
theorem tendstoUniformlyOn_full_jets_of_mixed_jets
    {J : Set ℝ} {U : Set E} (hJ : UniqueDiffOn ℝ J)
    (hacc : J ⊆ closure (interior J)) (hU : IsOpen U)
    (f : ℕ → ℝ → E → F) (g : ℝ → E → F)
    (hf : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (Function.uncurry (f n)) (J ×ˢ U))
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (J ×ˢ U))
    (hlim : ∀ k j, TendstoUniformlyOn
      (fun n p => iteratedFDeriv ℝ j
        (fun y => iteratedDerivWithin k (fun t => f n t y) J p.1) p.2)
      (fun p => iteratedFDeriv ℝ j
        (fun y => iteratedDerivWithin k (fun t => g t y) J p.1) p.2)
      atTop (J ×ˢ U)) (n : ℕ) :
    TendstoUniformlyOn
      (fun i => iteratedFDerivWithin ℝ n (Function.uncurry (f i)) (J ×ˢ U))
      (iteratedFDerivWithin ℝ n (Function.uncurry g) (J ×ˢ U)) atTop (J ×ˢ U) := by
  let H (v : ℝ → E → F) (k j : ℕ) (p : ℝ × E) :=
    iteratedFDeriv ℝ j (fun y => iteratedDerivWithin k (fun t => v t y) J p.1) p.2
  let (j : ℕ) : NormedAddCommGroup ((ℝ × E) →L[ℝ] (E [×j]→L[ℝ] F)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let (j : ℕ) : NormedSpace ℝ ((ℝ × E) →L[ℝ] (E [×j]→L[ℝ] F)) :=
    ContinuousLinearMap.toNormedSpace
  let T (j : ℕ) : (E [×j]→L[ℝ] F) →L[ℝ] ((ℝ × E) →L[ℝ] (E [×j]→L[ℝ] F)) :=
    ContinuousLinearMap.smulRightL ℝ (ℝ × E) (E [×j]→L[ℝ] F)
      (ContinuousLinearMap.fst ℝ ℝ E)
  let X (j : ℕ) : (E [×j + 1]→L[ℝ] F) →L[ℝ] ((ℝ × E) →L[ℝ] (E [×j]→L[ℝ] F)) :=
    ((ContinuousLinearMap.compL ℝ (ℝ × E) E (E [×j]→L[ℝ] F)).flip
      (ContinuousLinearMap.snd ℝ ℝ E)).comp
      (continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (j + 1) => E) F).toContinuousLinearEquiv.toContinuousLinearMap
  have hu : UniqueDiffOn ℝ (J ×ˢ U) := hJ.prod hU.uniqueDiffOn
  have hs (v : ℝ → E → F) (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (J ×ˢ U))
      (k j : ℕ) : ContDiffOn ℝ ∞ (H v k j) (J ×ˢ U) :=
    spatial_iteratedFDeriv_contDiffOn
      (G := fun t y => iteratedDerivWithin k (fun s => v s y) J t) hU
      (time_iteratedDerivWithin_contDiffOn hJ hU hv k) j
  have hd (v : ℝ → E → F) (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (J ×ˢ U))
      (k j : ℕ) : EqOn (fderivWithin ℝ (H v k j) (J ×ˢ U))
      (fun p => T j (H v (k + 1) j p) + X j (H v k (j + 1) p)) (J ×ˢ U) := by
    intro p hp
    exact fderivWithin_mixed_jet hJ hacc hU hv k j hp
  have hsucc (v : ℝ → E → F) (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (J ×ˢ U))
      (m k j : ℕ) (p : ℝ × E) (hp : p ∈ J ×ˢ U) :
      iteratedFDerivWithin ℝ (m + 1) (H v k j) (J ×ˢ U) p =
        (continuousMultilinearCurryRightEquiv' ℝ m (ℝ × E) (E [×j]→L[ℝ] F)).symm
          ((T j).compContinuousMultilinearMap
            (iteratedFDerivWithin ℝ m (H v (k + 1) j) (J ×ˢ U) p) +
          (X j).compContinuousMultilinearMap
            (iteratedFDerivWithin ℝ m (H v k (j + 1)) (J ×ˢ U) p)) := by
    exact iteratedFDerivWithin_succ_of_linear_decomposition hu (H v k j)
      (H v (k + 1) j) (H v k (j + 1)) (T j) (X j) m hp
      ((hs v hv (k + 1) j p hp).of_le (by exact_mod_cast le_top))
      ((hs v hv k (j + 1) p hp).of_le (by exact_mod_cast le_top)) (hd v hv k j)
  have hall (m : ℕ) : ∀ k j, TendstoUniformlyOn
      (fun i => iteratedFDerivWithin ℝ m (H (f i) k j) (J ×ˢ U))
      (iteratedFDerivWithin ℝ m (H g k j) (J ×ˢ U)) atTop (J ×ˢ U) := by
    induction m with
    | zero =>
      intro k j
      exact (continuousMultilinearCurryFin0 ℝ (ℝ × E)
        (E [×j]→L[ℝ] F)).symm.isometry.uniformContinuous.comp_tendstoUniformlyOn (hlim k j)
    | succ m ih =>
      intro k j
      have ht := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
        (fun _ : Fin m => ℝ × E) _ _ (T j)).lipschitzWith.uniformContinuous.comp_tendstoUniformlyOn
        (ih (k + 1) j)
      have hx := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
        (fun _ : Fin m => ℝ × E) _ _ (X j)).lipschitzWith.uniformContinuous.comp_tendstoUniformlyOn
        (ih k (j + 1))
      have hsum : TendstoUniformlyOn
          (fun i p => (T j).compContinuousMultilinearMap
            (iteratedFDerivWithin ℝ m (H (f i) (k + 1) j) (J ×ˢ U) p) +
            (X j).compContinuousMultilinearMap
              (iteratedFDerivWithin ℝ m (H (f i) k (j + 1)) (J ×ˢ U) p))
          (fun p => (T j).compContinuousMultilinearMap
            (iteratedFDerivWithin ℝ m (H g (k + 1) j) (J ×ˢ U) p) +
            (X j).compContinuousMultilinearMap
              (iteratedFDerivWithin ℝ m (H g k (j + 1)) (J ×ˢ U) p)) atTop (J ×ˢ U) :=
        ht.add hx
      have hc := (continuousMultilinearCurryRightEquiv' ℝ m (ℝ × E)
        (E [×j]→L[ℝ] F)).symm.isometry.uniformContinuous.comp_tendstoUniformlyOn hsum
      refine (hc.congr ?_).congr_right ?_
      · filter_upwards [hf] with i hi p hp
        exact (hsucc (f i) hi m k j p hp).symm
      · intro p hp
        exact (hsucc g hg m k j p hp).symm
  let L : (E [×0]→L[ℝ] F) →L[ℝ] F :=
    (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv.toContinuousLinearMap
  have hfinal := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin n => ℝ × E) _ _ L).lipschitzWith.uniformContinuous.comp_tendstoUniformlyOn
      (hall n 0 0)
  refine (hfinal.congr ?_).congr_right ?_
  · filter_upwards [hf] with i hi p hp
    change L.compContinuousMultilinearMap _ = _
    rw [← L.iteratedFDerivWithin_comp_left
      ((hs (f i) hi 0 0 p hp).of_le (by exact_mod_cast le_top)) hu hp le_rfl]
    rfl
  · intro p hp
    change L.compContinuousMultilinearMap _ = _
    rw [← L.iteratedFDerivWithin_comp_left
      ((hs g hg 0 0 p hp).of_le (by exact_mod_cast le_top)) hu hp le_rfl]
    rfl

end RicciFlow.Analysis.Calculus.Compactness
