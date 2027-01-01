/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu connected-fiber argument.
-/
import ChartNormalization

/-! # The scheme point determined by a normalized tuple -/

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

namespace MMPCheck

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R ι K : Type} [CommRing R] [Field K]
    (φ : R →+* K) (u : ι → K) (f : MvPolynomial ι R)
    (hf : eval₂Hom φ u f = 1) (hf' : f ∈ homogeneousSubmodule ι R 1)

/-- The image of the field-valued point on the chart where f takes value one. -/
def chartPoint : Spec (CommRingCat.of K) ⟶ Proj (homogeneousSubmodule ι R) :=
  Spec.map (CommRingCat.ofHom (chartEvaluation φ u f hf)) ≫
    Proj.awayι (homogeneousSubmodule ι R) f hf' Nat.one_pos

theorem chartPoint_base :
    chartPoint φ u f hf hf' ≫ relativeBase ι R = Spec.map (CommRingCat.ofHom φ) := by
  rw [chartPoint, relativeBase, Category.assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext r
  exact chartEvaluation_C φ u f hf r

/-- Multiply p by the nonvanishing denominator before taking its basic open.
This handles degree zero as well as positive degrees. -/
theorem chartPoint_mem {n : ℕ} {p : MvPolynomial ι R} (hp : p.IsHomogeneous n) :
    p ∈ (chartPoint φ u f hf hf' (IsLocalRing.closedPoint K)).asHomogeneousIdeal ↔
      p.eval₂ φ u = 0 := by
  let δ := chartEvaluation φ u f hf
  let j := Proj.awayι (homogeneousSubmodule ι R) f hf' Nat.one_pos
  let t := Spec.map (CommRingCat.ofHom δ) (IsLocalRing.closedPoint K)
  have hn : f ∉ (j t).asHomogeneousIdeal := by
    have h : j t ∈ j.opensRange := Set.mem_range_self t
    rw [show j.opensRange = _ from Proj.opensRange_awayι
      (homogeneousSubmodule ι R) f hf' Nat.one_pos] at h
    exact h
  have hg : p * f ∈ homogeneousSubmodule ι R (n + 1) := hp.mul hf'
  have h : t ∈ j ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule ι R) (p * f) ↔
      δ (Away.isLocalizationElem hf' hg) ∉ IsLocalRing.maximalIdeal K := by
    unfold j
    rw [Proj.awayι_preimage_basicOpen (𝒜 := homogeneousSubmodule ι R)
      hf' Nat.one_pos hg (Nat.succ_pos n)]
    rfl
  rw [Scheme.Hom.mem_preimage, Proj.mem_basicOpen] at h
  have e : p * f ∈ (j t).asHomogeneousIdeal ↔ p ∈ (j t).asHomogeneousIdeal :=
    (j t).isPrime.mul_mem_iff_mem_or_mem.trans (or_iff_left hn)
  refine e.symm.trans ((not_iff_not.mp h).trans ?_)
  unfold δ Away.isLocalizationElem
  rw [chartEvaluation_mk, pow_one, map_mul, hf, mul_one,
    IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot]
  rfl

end MMPCheck

end
