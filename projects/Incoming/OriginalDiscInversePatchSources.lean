/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscInversePatch
import OriginalDiscLocalRatiosSources

/-! # Principal opens of the projective graph -/
noncomputable section
open scoped nonZeroDivisors Topology
open Set Filter DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open DifferentialGeometry.ComplexDifferential.RankMass
namespace DifferentialGeometry.PDE.RicciFlow

variable (A : Type*) [CommRing A] {K : Type*} [Field K] [Algebra A K]
variable {ι : Type*}

/-- Each prime of the ratio locus has a principal neighborhood
over which all graph charts land in the chosen chart. That chart
localizes to the base itself. -/
def nativeDiscGraphOpenContract (x : ι → K) : Prop :=
  (∃ j, x j = 1) → ∀ q : Ideal A, q.IsPrime → nativeDiscInverseGerm A x q →
    ∃ (i : ι) (d : A), x i ≠ 0 ∧ d ∉ q ∧
      ∀ (B : Type*) [CommRing B] [Algebra A B] (f : B →ₐ[A] K),
        Function.Injective f → ∀ (z : ι → B),
        (∀ k, x k ≠ 0 → (∀ j, f (z j) = x j / x k) →
          ∀ P : Ideal B, algebraMap A B d ∉ P → z i ∉ P) ∧
        ((∀ j, f (z j) = x j / x i) → Algebra.adjoin A (Set.range z) = ⊤ →
          ∀ (C : Type*) [CommRing C] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
            [IsLocalization.Away (algebraMap A B d) C], IsLocalization.Away d C)

/-- The generic coordinate identities hold on the affine graph by
injectivity into the fraction field. The same entry then gives both
patch containment and an isomorphism after localization. -/
theorem native_disc_graph_open [IsNoetherianRing A] [IsFractionRing A K]
    [Finite ι] (x : ι → K) : nativeDiscGraphOpenContract A x := by
  intro hx q hq hg
  obtain ⟨_, a, b, _, hb, _, he⟩ := native_disc_local_ratios A x hx
  obtain ⟨r, i, hi⟩ := (he q hq).mp hg
  have hn : x i ≠ 0 := by
    intro hz
    have h := hb r i
    rw [hz, smul_zero, ← map_zero (algebraMap A K)] at h
    exact hi ((IsFractionRing.injective A K h).symm ▸ q.zero_mem)
  refine ⟨i, b r i, hn, hi, ?_⟩
  intro B _ _ f hf z
  have h (k : ι) (hk : x k ≠ 0) (hz : ∀ j, f (z j) = x j / x k) (j : ι) :
      z j * algebraMap A B (b r k) = algebraMap A B (b r j) := by
    apply hf
    rw [map_mul, f.commutes, f.commutes, hz, hb, hb, Algebra.smul_def, Algebra.smul_def,
      mul_comm, mul_assoc, mul_div_cancel₀ _ hk]
  constructor
  · intro k hk hz P hp hz'
    apply hp
    rw [← h k hk hz i]
    exact P.mul_mem_right _ hz'
  intro hz hgen
  have hbase : Function.Injective (algebraMap A B) := by
    intro t u htu
    apply IsFractionRing.injective A K
    rw [← f.commutes, ← f.commutes, htu]
  exact native_disc_inverse_patch A z (b r i) hbase hgen fun j => ⟨_, h i hn hz j⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_graph_open))

end DifferentialGeometry.PDE.RicciFlow
end
