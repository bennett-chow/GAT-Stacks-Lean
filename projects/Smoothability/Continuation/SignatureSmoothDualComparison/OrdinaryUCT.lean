import Continuation.SignatureRealCupDescent.Kronecker
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Real simplicial cohomology is the full algebraic dual of the original simplicial homology. -/

noncomputable section
open CategoryTheory
open scoped Simplicial

namespace IndexTheory.DeRham

universe u
variable {X : SSet.{u}}

/-- A cochain of positive degree vanishing on every cycle is a coboundary. -/
theorem exists_ssetCoboundary_eq_of_forall_cycles (k : ℕ) (f : SSetCochain X (k + 1))
    (hf : ∀ z ∈ ssetCycles X (k + 1), ssetKronecker X (k + 1) f z = 0) :
    ∃ g : SSetCochain X k, ssetCoboundary X k g = f := by
  let D := ((ssetChains X).d (k + 1) k).hom
  have hker : LinearMap.ker D ≤ LinearMap.ker (ssetKronecker X (k + 1) f) := fun c hc =>
    LinearMap.mem_ker.mpr (hf c (mem_ssetCycles_succ.mpr (LinearMap.mem_ker.mp hc)))
  let L' : LinearMap.range D →ₗ[ℝ] ℝ :=
    ((LinearMap.ker D).liftQ (ssetKronecker X (k + 1) f) hker).comp
      D.quotKerEquivRange.symm.toLinearMap
  obtain ⟨G, hG⟩ := LinearMap.exists_extend L'
  obtain ⟨g, rfl⟩ := (ssetKronecker X k).surjective G
  refine ⟨g, (ssetKronecker X (k + 1)).injective (LinearMap.ext fun c => ?_)⟩
  rw [ssetKronecker_ssetCoboundary]
  have h1 := LinearMap.congr_fun hG ⟨D c, LinearMap.mem_range_self _ c⟩
  rw [LinearMap.comp_apply] at h1
  refine h1.trans ?_
  simp only [L', LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]

/-- A class vanishes exactly when its cocycle pairs to zero with every cycle. -/
theorem ssetCocycleClass_eq_zero_iff_forall_cycles (k : ℕ) (f : (ssetCoboundary X k).ker) :
    ssetCocycleClass k f = 0 ↔ ∀ z ∈ ssetCycles X k, ssetKronecker X k f z = 0 := by
  refine ⟨fun hf z hz => ssetKronecker_eq_zero_of_ssetCocycleClass_eq_zero k f hf hz,
    fun hf => ?_⟩
  cases k with
  | zero =>
    have hf0 : f = 0 := by
      refine Subtype.ext ((ssetKronecker X 0).injective (LinearMap.ext fun z => ?_))
      rw [hf z (by rw [ssetCycles_zero]; exact Submodule.mem_top), ZeroMemClass.coe_zero,
        map_zero, LinearMap.zero_apply]
    rw [hf0, map_zero]
  | succ k =>
    obtain ⟨g, hg⟩ := exists_ssetCoboundary_eq_of_forall_cycles k
      (f : SSetCochain X (k + 1)) hf
    have h1 : f = ⟨ssetCoboundary X k g,
        LinearMap.mem_ker.2 (ssetCoboundary_ssetCoboundary k g)⟩ := Subtype.ext hg.symm
    rw [h1]
    exact ssetCocycleClass_coboundary k g

theorem ssetKroneckerPairing_injective (k : ℕ) :
    Function.Injective (ssetKroneckerPairing X k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨f, rfl⟩ := ssetCocycleClass_surjective k x
  refine (ssetCocycleClass_eq_zero_iff_forall_cycles k f).mpr fun z hz => ?_
  have h1 := LinearMap.congr_fun hx (ssetCycleClass k ⟨z, hz⟩)
  rw [ssetKroneckerPairing_apply, LinearMap.zero_apply] at h1
  exact h1

theorem ssetKroneckerPairing_surjective (k : ℕ) :
    Function.Surjective (ssetKroneckerPairing X k) := by
  intro φ
  obtain ⟨G, hG⟩ := LinearMap.exists_extend (φ.comp (ssetCycleClass (X := X) k))
  obtain ⟨f, rfl⟩ := (ssetKronecker X k).surjective G
  have hf : ssetCoboundary X k f = 0 := by
    refine (ssetKronecker X (k + 1)).injective (LinearMap.ext fun c => ?_)
    rw [ssetKronecker_ssetCoboundary, map_zero, LinearMap.zero_apply]
    have h1 := LinearMap.congr_fun hG
      ⟨(ssetChains X).d (k + 1) k c, ssetChains_d_mem_ssetCycles k c⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1
    have h2 : ssetCycleClass k
        ⟨(ssetChains X).d (k + 1) k c, ssetChains_d_mem_ssetCycles k c⟩ = 0 :=
      (ssetCycleClass_eq_zero_iff k _).mpr (LinearMap.mem_range_self _ c)
    rw [h2, map_zero] at h1
    exact h1
  refine ⟨ssetCocycleClass k ⟨f, LinearMap.mem_ker.mpr hf⟩, LinearMap.ext fun h => ?_⟩
  obtain ⟨z, rfl⟩ := ssetCycleClass_surjective k h
  rw [ssetKroneckerPairing_apply]
  exact LinearMap.congr_fun hG z

variable (X) in
/-- **Universal coefficients over `ℝ`** for simplicial sets: real simplicial cohomology is the
dual of Mathlib's real simplicial homology, via the Kronecker pairing. -/
def ssetKroneckerPairingEquiv (k : ℕ) :
    ssetCohomology X k ≃ₗ[ℝ] Module.Dual ℝ ((ssetChains X).homology k) :=
  LinearEquiv.ofBijective (ssetKroneckerPairing X k)
    ⟨ssetKroneckerPairing_injective k, ssetKroneckerPairing_surjective k⟩

end IndexTheory.DeRham
