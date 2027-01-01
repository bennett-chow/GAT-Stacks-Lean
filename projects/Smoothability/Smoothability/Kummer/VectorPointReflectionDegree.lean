/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.AntipodalLocalHomology
public import Smoothability.Topology.LocalHomologyIdentity
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # The original vector point reflection has local degree plus one -/

public section
noncomputable section

open Set Topology DifferentialGeometry.Topology

namespace Smoothability.Kummer

/-- Affine reflection about the specified point of the original complex two-space. -/
@[expose] def vectorPointReflection (c : ℂ × ℂ) : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) where
  toFun z := 2 • c - z
  invFun z := 2 • c - z
  left_inv z := sub_sub_cancel (2 • c) z
  right_inv z := sub_sub_cancel (2 • c) z
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem vectorPointReflection_fixed (c : ℂ × ℂ) : vectorPointReflection c c = c := by
  change 2 • c - c = c
  abel

theorem vectorPointReflection_involutive (c : ℂ × ℂ) :
    Function.Involutive (vectorPointReflection c) := (vectorPointReflection c).left_inv

/-- The origin calculation is transported from the actual real inner-product model. -/
theorem localHomologyHomeomorphMap_vectorPointReflection_zero
    (a : integralRelativeHomology 4 ({0}ᶜ : Set (ℂ × ℂ))) :
    localHomologyHomeomorphMap 4 (vectorPointReflection 0) 0
      (vectorPointReflection_fixed 0) a = a := by
  let E := WithLp 2 (ℂ × ℂ)
  let f : C(E, ℂ × ℂ) := ContinuousMap.ofClass (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ)
  let r : E ≃ₜ E := Homeomorph.neg E
  have hd : Module.finrank ℝ E = 4 :=
    (WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).finrank_eq.trans (by simp [Module.finrank_prod])
  have hr : r 0 = 0 := neg_zero
  have hs : vectorPointReflection 0 (f 0) = f 0 := vectorPointReflection_fixed 0
  have hc : f.comp (ContinuousMap.ofClass r) =
      (ContinuousMap.ofClass (vectorPointReflection 0)).comp f := by
    apply ContinuousMap.ext
    intro z
    change WithLp.ofLp (-z) = 2 • (0 : ℂ × ℂ) - WithLp.ofLp z
    simp only [smul_zero, zero_sub]
    exact (WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).map_neg z
  have hn := (localHomologyHomeomorphMap_id_iff_of_openEmbedding 4 f
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).toHomeomorph.isOpenEmbedding
    r (vectorPointReflection 0) 0 hr hs hc).mp
      (fun b => integralLocalHomologyMap_negation hd b)
  exact hn a

/-- Translation of the centre leaves the actual local degree equal to plus one. -/
theorem localHomologyHomeomorphMap_vectorPointReflection (c : ℂ × ℂ)
    (a : integralRelativeHomology 4 ({c}ᶜ : Set (ℂ × ℂ))) :
    localHomologyHomeomorphMap 4 (vectorPointReflection c) c
      (vectorPointReflection_fixed c) a = a := by
  let f : C(ℂ × ℂ, ℂ × ℂ) := ContinuousMap.ofClass (Homeomorph.addLeft c)
  have hf0 : f 0 = c := add_zero c
  have hs : vectorPointReflection c (f 0) = f 0 := by
    rw [hf0]
    exact vectorPointReflection_fixed c
  have hc : f.comp (ContinuousMap.ofClass (vectorPointReflection 0)) =
      (ContinuousMap.ofClass (vectorPointReflection c)).comp f := by
    apply ContinuousMap.ext
    intro z
    change c + (2 • (0 : ℂ × ℂ) - z) = 2 • c - (c + z)
    abel
  have hn := (localHomologyHomeomorphMap_id_iff_of_openEmbedding 4 f
    (Homeomorph.addLeft c).isOpenEmbedding (vectorPointReflection 0) (vectorPointReflection c)
    0 (vectorPointReflection_fixed 0) hs hc).mp
      localHomologyHomeomorphMap_vectorPointReflection_zero
  exact localHomologyHomeomorphMap_id_of_eq 4 (vectorPointReflection c)
    hf0 hs (vectorPointReflection_fixed c) hn a

end Smoothability.Kummer
