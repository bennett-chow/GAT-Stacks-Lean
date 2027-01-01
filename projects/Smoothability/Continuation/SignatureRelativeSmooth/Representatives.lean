import Continuation.SignatureRelativeSmooth.Local
import Continuation.SignatureRelativeSmooth.Cycles

/-! # Comparing the two presentations of relative smooth singular homology

The local orientation construction uses relative cycles of ordinary chains modulo boundaries
and chains carried by a subset. The relative long exact sequence uses the homology of the
quotient chain complex. `locRelHomologyEquiv` identifies these presentations, with compatibility
on cycle classes in both directions, in every degree and for every subset.
-/

noncomputable section

open Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M]

/-- A chain is a relative cycle exactly when its image in the quotient chain complex is a cycle. -/
theorem mk_mem_relCycles_iff {A : Set M} {k : ℕ} (c : SmoothChain I M k) :
    (Submodule.Quotient.mk c : RelChain I M A k) ∈ relCycles I M A k ↔
      c ∈ locRelCycles I A k := by
  cases k with
  | zero =>
    change _ ∈ complexCycles (relChainComplex I M A) 0 ↔ c ∈ (⊤ : Submodule ℝ _)
    rw [complexCycles_zero]
    change True ↔ True
    rfl
  | succ k => exact mk_mem_relCycles_succ c

/-- The quotient projection from ordinary relative cycles to cycles of the quotient complex. -/
def locRelCyclesToRelCycles (A : Set M) (k : ℕ) :
    locRelCycles I A k →ₗ[ℝ] relCycles I M A k :=
  (((chainsIn I A k).mkQ).comp (locRelCycles I A k).subtype).codRestrict _
    (fun z => (mk_mem_relCycles_iff z.1).2 z.2)

theorem locRelCyclesToRelCycles_surjective (A : Set M) (k : ℕ) :
    Function.Surjective (locRelCyclesToRelCycles (I := I) A k) := by
  intro z
  obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective (chainsIn I A k) z.1
  have hcz : c ∈ locRelCycles I A k := (mk_mem_relCycles_iff c).1 (hc ▸ z.2)
  refine ⟨⟨c, hcz⟩, ?_⟩
  exact Subtype.ext hc

private def locRelCycleClass (A : Set M) (k : ℕ) :
    locRelCycles I A k →ₗ[ℝ] relHomology I M A k :=
  (relCycleClass A k).comp (locRelCyclesToRelCycles A k)

private theorem locRelCycleClass_surjective (A : Set M) (k : ℕ) :
    Function.Surjective (locRelCycleClass (I := I) A k) :=
  (relCycleClass_surjective A k).comp (locRelCyclesToRelCycles_surjective A k)

private theorem locRelClass_ker_eq (A : Set M) (k : ℕ) :
    (locRelClass I A k).ker = (locRelCycleClass (I := I) A k).ker := by
  ext z
  rw [LinearMap.mem_ker, LinearMap.mem_ker, locRelClass_eq_zero_iff]
  change _ ↔ relCycleClass A k
    (locRelCyclesToRelCycles A k z) = 0
  rw [relCycleClass_eq_zero_iff, mem_locRelBoundaries_iff]
  constructor
  · rintro ⟨b, a, ha, hza⟩
    refine ⟨Submodule.Quotient.mk b, ?_⟩
    change relBoundary A k (Submodule.Quotient.mk b) = Submodule.Quotient.mk z.1
    rw [relBoundary_mk, Submodule.Quotient.eq, hza]
    simpa only [sub_add_cancel_left, locChainsIn, chainsIn] using (Submodule.neg_mem _ ha)
  · rintro ⟨b, hb⟩
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective (chainsIn I A (k + 1)) b
    change relBoundary A k (Submodule.Quotient.mk b) = Submodule.Quotient.mk z.1 at hb
    rw [relBoundary_mk, Submodule.Quotient.eq] at hb
    refine ⟨b, z - smoothBoundary k b, ?_, ?_⟩
    · simpa only [neg_sub, locChainsIn, chainsIn] using (Submodule.neg_mem _ hb)
    · abel

variable (I) in
/-- Relative cycles modulo boundaries and carried chains are the homology of the quotient
chain complex. The equivalence uses the quotient projection on representatives. -/
def locRelHomologyEquiv (A : Set M) (k : ℕ) :
    locRelHomology I A k ≃ₗ[ℝ] relHomology I M A k := by
  letI : AddCommGroup (locRelCycles I A k) := inferInstance
  letI : Module ℝ (locRelCycles I A k) := inferInstance
  letI : AddCommGroup (locRelHomology I A k) := inferInstance
  letI : Module ℝ (locRelHomology I A k) := inferInstance
  let e₁ := (locRelClass I A k).quotKerEquivOfSurjective
    (locRelClass_surjective (I := I) A k)
  let e₂ := (locRelCycleClass (I := I) A k).quotKerEquivOfSurjective
    (locRelCycleClass_surjective (I := I) A k)
  exact e₁.symm.trans ((Submodule.quotEquivOfEq _ _ (locRelClass_ker_eq A k)).trans e₂)

/-- The comparison sends the class of an ordinary relative cycle to the class of its quotient. -/
@[simp] theorem locRelHomologyEquiv_locRelClass (A : Set M) (k : ℕ)
    (z : locRelCycles I A k) :
    locRelHomologyEquiv I A k (locRelClass I A k z) =
      relCycleClass A k (locRelCyclesToRelCycles A k z) := by
  simp only [locRelHomologyEquiv, LinearEquiv.trans_apply,
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

/-- The inverse comparison recovers the ordinary relative cycle class from its quotient. -/
@[simp] theorem locRelHomologyEquiv_symm_relCycleClass (A : Set M) (k : ℕ)
    (z : locRelCycles I A k) :
    (locRelHomologyEquiv I A k).symm
        (relCycleClass A k (locRelCyclesToRelCycles A k z)) = locRelClass I A k z := by
  rw [← locRelHomologyEquiv_locRelClass, LinearEquiv.symm_apply_apply]


end IndexTheory.DeRham
