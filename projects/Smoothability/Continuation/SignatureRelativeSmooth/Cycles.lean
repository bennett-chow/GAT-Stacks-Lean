import Continuation.SignatureRelativeSmooth.Quotient
import Continuation.SignatureSmoothSubdivision.GenericHomology

/-! Quotient chains represent relative cycles and boundaries on the original complex. -/

noncomputable section

open Manifold DifferentialGeometry CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

namespace IndexTheory.DeRham
universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
theorem mk_mem_relCycles_succ {A : Set M} {k : ℕ} (c : SmoothChain I M (k + 1)) :
    (Submodule.Quotient.mk c : RelChain I M A (k + 1)) ∈
        complexCycles (relChainComplex I M A) (k + 1) ↔
      smoothBoundary k c ∈ chainsIn I A k := by
  have h := mem_complexCycles_succ (relChainComplex I M A)
    (c := (Submodule.Quotient.mk c : RelChain I M A (k + 1)))
  rw [relChainComplex_d] at h
  refine h.trans ?_
  change relBoundary A k (Submodule.Quotient.mk c) = 0 ↔ _
  rw [relBoundary_mk, Submodule.Quotient.mk_eq_zero]

theorem mk_mem_range_relBoundary {A : Set M} {k : ℕ} (c : SmoothChain I M k) :
    (Submodule.Quotient.mk c : RelChain I M A k) ∈
        LinearMap.range ((relChainComplex I M A).d (k + 1) k).hom ↔
      ∃ b : SmoothChain I M (k + 1), c - smoothBoundary k b ∈ chainsIn I A k := by
  rw [relChainComplex_d]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine ⟨b, ?_⟩
    change relBoundary A k (Submodule.Quotient.mk b) = Submodule.Quotient.mk c at hx
    rw [relBoundary_mk, Submodule.Quotient.eq] at hx
    rw [← neg_sub]
    exact Submodule.neg_mem _ hx
  · rintro ⟨b, hb⟩
    refine ⟨Submodule.Quotient.mk b, ?_⟩
    change relBoundary A k (Submodule.Quotient.mk b) = Submodule.Quotient.mk c
    rw [relBoundary_mk, Submodule.Quotient.eq, ← neg_sub]
    exact Submodule.neg_mem _ hb
variable (I M) in
/-- Relative cycles. -/
abbrev relCycles (A : Set M) (k : ℕ) : Submodule ℝ (RelChain I M A k) :=
  complexCycles (relChainComplex I M A) k
/-- The class of a relative cycle in relative homology. -/
def relCycleClass (A : Set M) (k : ℕ) : relCycles I M A k →ₗ[ℝ] relHomology I M A k :=
  complexCycleClass (relChainComplex I M A) k
theorem relCycleClass_surjective (A : Set M) (k : ℕ) :
    Function.Surjective (relCycleClass (I := I) (M := M) A k) :=
  complexCycleClass_surjective _ k
theorem mem_relCycles_succ {A : Set M} {k : ℕ} {x : RelChain I M A (k + 1)} :
    x ∈ relCycles I M A (k + 1) ↔ relBoundary A k x = 0 := by
  have h := mem_complexCycles_succ (relChainComplex I M A) (c := x)
  rw [relChainComplex_d] at h
  exact h

theorem relCycleClass_eq_zero_iff (A : Set M) (k : ℕ) (z : relCycles I M A k) :
    relCycleClass A k z = 0 ↔ ∃ x : RelChain I M A (k + 1), relBoundary A k x = z := by
  have h := complexCycleClass_eq_zero_iff (relChainComplex I M A) k z
  rw [relChainComplex_d] at h
  exact h

end IndexTheory.DeRham
