import Continuation.DiracSpectralPairing.Analysis.WeakEnergyPairing
import Continuation.DiracSpectralPairing.Analysis.Cokernel
import Continuation.DiracSpectralPairing.Analysis.FiniteCancellation

/-! A nonzero scalar consumer of the actual Dirac pairing construction. -/
noncomputable section
open ContinuousLinearMap
open IndexTheory.SpinCIndex.ProWeakPairingFromDomainsConsumer
namespace Smoothability.DiracSpectralPairingConsumer
private def scalarId : ℂ →L[ℂ] ℂ := ContinuousLinearMap.id ℂ ℂ
private def scalarMode : weakEnergyEigenspace scalarId scalarId 1 :=
  ⟨1, by intro v; simp [scalarId]⟩

/-- The genuine pairing on D=id has a nonzero rate-one vector and maps it to itself. -/
theorem scalar_pairing_nonzero :
    ∃ e : weakEnergyEigenspace scalarId scalarId 1 ≃ₗ[ℂ]
      weakEnergyEigenspace scalarId scalarId 1,
      (e scalarMode).val = 1 ∧ (e scalarMode).val ≠ 0 := by
  have hp (u : weakEnergyEigenspace scalarId scalarId 1) :
      ∃ v : ℂ, scalarId v = scalarId u.val ∧ scalarId v = (1 : ℂ) • scalarId u.val :=
    ⟨u.val, rfl, (one_smul ℂ _).symm⟩
  obtain ⟨e, he⟩ :=
    exists_weakEnergyDirac_linearEquiv_of_domain_pairs
      scalarId scalarId scalarId scalarId 1 one_ne_zero hp hp
      (fun _ _ => rfl) Function.injective_id Function.injective_id
  have hv : (e scalarMode).val = 1 := (he scalarMode).1
  exact ⟨e, hv, hv ▸ one_ne_zero⟩

private theorem scalarZero_domain (x y : ℂ) :
    (∀ v : ℂ, inner ℂ ((0 : ℂ →L[ℂ] ℂ) v) x = inner ℂ (scalarId v) y) ↔
      ∃ w : ℂ, scalarId w = x ∧ (0 : ℂ →L[ℂ] ℂ) w = y := by
  constructor
  · intro h
    have hy : y = 0 := by simpa [scalarId] using (h y).symm
    exact ⟨x, rfl, hy.symm⟩
  · rintro ⟨w, _, hw⟩ v
    have hy : y = 0 := hw.symm
    simp [hy]

/-- The original quotient construction has a genuinely nonzero cokernel class
for D=0 on the complex line, and identifies it with the opposite zero-mode. -/
theorem scalar_cokernel_nonzero :
    ∃ e : (ℂ ⧸ (0 : ℂ →L[ℂ] ℂ).range) ≃ₗ[ℂ] (0 : ℂ →L[ℂ] ℂ).ker,
      ∃ u : (0 : ℂ →L[ℂ] ℂ).ker,
        u.val = 1 ∧ e.symm u = Submodule.Quotient.mk (1 : ℂ) ∧ e.symm u ≠ 0 := by
  let u : (0 : ℂ →L[ℂ] ℂ).ker := ⟨1, rfl⟩
  have hc : IsClosed (Set.range (0 : ℂ →L[ℂ] ℂ)) := by simp
  let e := Smoothability.DiracSpectralPairing.cokernelEquivOppositeKernel
    scalarId scalarId (0 : ℂ →L[ℂ] ℂ) 0 scalarZero_domain Function.injective_id hc
  refine ⟨e, u, rfl, ?_, ?_⟩
  · exact Smoothability.DiracSpectralPairing.cokernelEquivOppositeKernel_symm_apply
      scalarId scalarId (0 : ℂ →L[ℂ] ℂ) 0 scalarZero_domain Function.injective_id hc u
  · intro hz
    have hu : u = 0 := by simpa using congrArg e hz
    have hone : (1 : ℂ) = 0 := congrArg Subtype.val hu
    exact one_ne_zero hone

/-- Nonzero zero-mode defect survives while a common positive-rate multiplicity
cancels, independently of the chosen nonzero-rate weight. -/
theorem finite_balance_nonzero (weight : ℝ → ℂ) (hw : weight 0 = 1) :
    (∑ r ∈ ({0, 1} : Finset ℝ), weight r *
      (((if r = 0 then 2 else 3 : ℕ) : ℂ) -
        ((if r = 0 then 1 else 3 : ℕ) : ℂ))) = 1 := by
  classical
  have h := Smoothability.DiracSpectralPairing.finite_weighted_cancellation
    ({0, 1} : Finset ℝ) (by simp)
    (fun r => if r = 0 then 2 else 3) (fun r => if r = 0 then 1 else 3)
    (fun r _ hr => by simp [hr]) weight hw
  norm_num at h ⊢
  simpa using h
end Smoothability.DiracSpectralPairingConsumer
