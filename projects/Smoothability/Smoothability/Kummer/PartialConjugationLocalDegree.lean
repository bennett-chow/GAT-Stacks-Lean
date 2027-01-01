/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.PartialConjugation
public import Smoothability.Topology.LocalHomologySymmetry
public import Smoothability.Topology.ReflectionHomology
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! # The actual local degree of partial complex conjugation -/

public section
noncomputable section

open Set Topology DifferentialGeometry.Topology

namespace Smoothability.Kummer

/-- In the genuine real inner-product model, partial conjugation is a hyperplane reflection. -/
theorem vectorPartialConjugation_reflection (z : ℂ × ℂ) :
    WithLp.ofLp ((ℝ ∙ (WithLp.toLp 2 (Complex.I, (0 : ℂ))))ᗮ.reflection
      (WithLp.toLp 2 z)) = vectorPartialConjugation z := by
  let v : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (Complex.I, 0)
  let w : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 ((z.1.re : ℂ), z.2)
  have hw : w ∈ (ℝ ∙ v)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    change (Complex.I * star (z.1.re : ℂ)).re + (0 * star z.2).re = 0
    simp
  have hz : WithLp.toLp 2 z = w + z.1.im • v := by
    apply (WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).injective
    ext <;> simp [w, v, Complex.real_smul]
  change WithLp.ofLp ((ℝ ∙ v)ᗮ.reflection (WithLp.toLp 2 z)) = _
  rw [hz, map_add, map_smul, Submodule.reflection_mem_subspace_eq_self hw,
    Submodule.reflection_orthogonalComplement_singleton_eq_neg]
  apply Prod.ext
  · change (z.1.re : ℂ) + z.1.im • (-Complex.I) = star z.1
    apply Complex.ext <;> simp [Complex.real_smul]
  · change z.2 + z.1.im • (-(0 : ℂ)) = z.2
    simp

/-- Partial conjugation negates every original integral local four-class at the origin. -/
theorem localHomologyHomeomorphMap_vectorPartialConjugation
    (a : integralRelativeHomology 4 ({0}ᶜ : Set (ℂ × ℂ))) :
    localHomologyHomeomorphMap 4 vectorPartialConjugation 0
      (by ext <;> simp [vectorPartialConjugation]) a = -a := by
  let E := WithLp 2 (ℂ × ℂ)
  let v : E := WithLp.toLp 2 (Complex.I, 0)
  let f : C(E, ℂ × ℂ) := ContinuousMap.ofClass (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ)
  let r : E ≃ₜ E := (ℝ ∙ v)ᗮ.reflection.toHomeomorph
  have hv : v ≠ 0 := by
    intro h
    have he := congrArg (fun z : E => (WithLp.ofLp z).1.im) h
    norm_num [v] at he
  have hd : Module.finrank ℝ E = 4 :=
    (WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).finrank_eq.trans (by simp [Module.finrank_prod])
  have hr : r 0 = 0 := map_zero (ℝ ∙ v)ᗮ.reflection
  have hs : vectorPartialConjugation (f 0) = f 0 := by
    change vectorPartialConjugation 0 = 0
    ext <;> simp [vectorPartialConjugation]
  have hc : f.comp (ContinuousMap.ofClass r) =
      (ContinuousMap.ofClass vectorPartialConjugation).comp f := by
    apply ContinuousMap.ext
    intro z
    exact vectorPartialConjugation_reflection (WithLp.ofLp z)
  have hn := (localHomologyHomeomorphMap_neg_iff_of_openEmbedding 4 f
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).toHomeomorph.isOpenEmbedding
    r vectorPartialConjugation 0 hr hs hc).mp
      (fun b => integralLocalHomologyMap_reflection hd hv b)
  exact hn a

/-- Translating a fixed point preserves the same actual local degree. -/
theorem localHomologyHomeomorphMap_vectorPartialConjugation_fixed
    (z : ℂ × ℂ) (hz : vectorPartialConjugation z = z)
    (a : integralRelativeHomology 4 ({z}ᶜ : Set (ℂ × ℂ))) :
    localHomologyHomeomorphMap 4 vectorPartialConjugation z hz a = -a := by
  let f : C(ℂ × ℂ, ℂ × ℂ) := ContinuousMap.ofClass (Homeomorph.addLeft z)
  have h0 : vectorPartialConjugation 0 = 0 := by ext <;> simp [vectorPartialConjugation]
  have hf0 : f 0 = z := add_zero z
  have hf : vectorPartialConjugation (f 0) = f 0 := by rw [hf0]; exact hz
  have hc : f.comp (ContinuousMap.ofClass vectorPartialConjugation) =
      (ContinuousMap.ofClass vectorPartialConjugation).comp f := by
    apply ContinuousMap.ext
    intro w
    change z + vectorPartialConjugation w = vectorPartialConjugation (z + w)
    have hzw : vectorPartialConjugation (z + w) =
        vectorPartialConjugation z + vectorPartialConjugation w := by
      ext <;> simp [vectorPartialConjugation]
    rw [hzw, hz]
  have hn := (localHomologyHomeomorphMap_neg_iff_of_openEmbedding 4 f
    (Homeomorph.addLeft z).isOpenEmbedding vectorPartialConjugation vectorPartialConjugation
    0 h0 hf hc).mp localHomologyHomeomorphMap_vectorPartialConjugation
  exact localHomologyHomeomorphMap_neg_of_eq 4 vectorPartialConjugation hf0 hf hz hn a

end Smoothability.Kummer
