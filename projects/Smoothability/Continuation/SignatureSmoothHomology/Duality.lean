import Continuation.SignatureSmoothHomology.Pairing

/-! Real smooth singular cohomology is the full dual of the original smooth singular homology. -/
noncomputable section

open Manifold CategoryTheory
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A cochain of positive degree vanishing on every cycle is a coboundary. -/
theorem exists_smoothCoboundary_eq_of_forall_cycles (k : ℕ) (f : SmoothCochain I M (k + 1))
    (hf : ∀ z ∈ smoothCycles I M (k + 1), kroneckerChain I M (k + 1) f z = 0) :
    ∃ g : SmoothCochain I M k, smoothCoboundary k g = f := by
  have hker : LinearMap.ker (smoothBoundary (I := I) (M := M) k) ≤
      LinearMap.ker (kroneckerChain I M (k + 1) f) := fun c hc =>
    LinearMap.mem_ker.mpr (hf c (mem_smoothCycles_succ.mpr (LinearMap.mem_ker.mp hc)))
  let L' : LinearMap.range (smoothBoundary (I := I) (M := M) k) →ₗ[ℝ] ℝ :=
    ((LinearMap.ker (smoothBoundary k)).liftQ (kroneckerChain I M (k + 1) f) hker).comp
      (smoothBoundary k).quotKerEquivRange.symm.toLinearMap
  obtain ⟨G, hG⟩ := LinearMap.exists_extend L'
  obtain ⟨g, rfl⟩ := kroneckerChain_surjective (I := I) (M := M) k G
  refine ⟨g, kroneckerChain_injective (k + 1) (LinearMap.ext fun c => ?_)⟩
  rw [kroneckerChain_smoothCoboundary]
  have h1 := LinearMap.congr_fun hG ⟨smoothBoundary k c, LinearMap.mem_range_self _ c⟩
  rw [LinearMap.comp_apply] at h1
  refine h1.trans ?_
  simp only [L', LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]

/-- A cochain of degree `0` vanishing on every cycle is zero. -/
theorem eq_zero_of_forall_cycles_zero (f : SmoothCochain I M 0)
    (hf : ∀ z ∈ smoothCycles I M 0, kroneckerChain I M 0 f z = 0) : f = 0 :=
  kroneckerChain_injective 0 (LinearMap.ext fun z => by
    rw [hf z (by rw [smoothCycles_zero]; exact Submodule.mem_top), map_zero,
      LinearMap.zero_apply])

/-- A cohomology class of a cocycle vanishes exactly when the cocycle pairs to zero with every
cycle. -/
theorem smoothCocycleClass_eq_zero_iff_forall_cycles (k : ℕ)
    (f : (smoothCoboundary (I := I) (M := M) k).ker) :
    smoothCocycleClass k f = 0 ↔ ∀ z ∈ smoothCycles I M k, kroneckerChain I M k f z = 0 := by
  refine ⟨fun hf z hz => kroneckerChain_eq_zero_of_smoothCocycleClass_eq_zero k f hf hz,
    fun hf => ?_⟩
  cases k with
  | zero =>
    have hf0 : f = 0 := Subtype.ext (eq_zero_of_forall_cycles_zero _ hf)
    rw [hf0, map_zero]
  | succ k =>
    obtain ⟨g, hg⟩ := exists_smoothCoboundary_eq_of_forall_cycles (I := I) (M := M) k
      (f : SmoothCochain I M (k + 1)) hf
    have h1 : f = ⟨smoothCoboundary k g,
        LinearMap.mem_ker.2 (smoothCoboundary_smoothCoboundary k g)⟩ := Subtype.ext hg.symm
    rw [h1]
    exact smoothCocycleClass_coboundary k g

theorem kroneckerPairing_injective (k : ℕ) :
    Function.Injective (kroneckerPairing I M k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨f, rfl⟩ := smoothCocycleClass_surjective k x
  refine (smoothCocycleClass_eq_zero_iff_forall_cycles k f).mpr fun z hz => ?_
  have h1 := LinearMap.congr_fun hx (smoothCycleClass k ⟨z, hz⟩)
  rw [kroneckerPairing_apply, LinearMap.zero_apply] at h1
  exact h1

theorem kroneckerPairing_surjective (k : ℕ) :
    Function.Surjective (kroneckerPairing I M k) := by
  intro φ
  obtain ⟨G, hG⟩ := LinearMap.exists_extend (φ.comp (smoothCycleClass (I := I) (M := M) k))
  obtain ⟨f, rfl⟩ := kroneckerChain_surjective (I := I) (M := M) k G
  have hf : smoothCoboundary k f = 0 := by
    refine kroneckerChain_injective (k + 1) (LinearMap.ext fun c => ?_)
    rw [kroneckerChain_smoothCoboundary, map_zero, LinearMap.zero_apply]
    have h1 := LinearMap.congr_fun hG ⟨smoothBoundary k c, smoothBoundary_mem_smoothCycles k c⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1
    have h2 : smoothCycleClass k ⟨smoothBoundary k c, smoothBoundary_mem_smoothCycles k c⟩ = 0 :=
      (smoothCycleClass_eq_zero_iff k _).mpr (LinearMap.mem_range_self _ c)
    rw [h2, map_zero] at h1
    exact h1
  refine ⟨smoothCocycleClass k ⟨f, LinearMap.mem_ker.mpr hf⟩, LinearMap.ext fun h => ?_⟩
  obtain ⟨z, rfl⟩ := smoothCycleClass_surjective k h
  rw [kroneckerPairing_apply]
  exact LinearMap.congr_fun hG z

variable (I M) in
/-- **Universal coefficients over `ℝ`**: smooth singular cohomology is the dual of smooth
singular homology, via the Kronecker pairing. -/
def kroneckerPairingEquiv (k : ℕ) :
    smoothSingularCohomology I M k ≃ₗ[ℝ] Module.Dual ℝ (smoothSingularHomology I M k) :=
  LinearEquiv.ofBijective (kroneckerPairing I M k)
    ⟨kroneckerPairing_injective k, kroneckerPairing_surjective k⟩

/-- A cohomology class vanishes exactly when it pairs to zero with every homology class. -/
theorem eq_zero_iff_kroneckerPairing_eq_zero (k : ℕ) (x : smoothSingularCohomology I M k) :
    x = 0 ↔ ∀ h : smoothSingularHomology I M k, kroneckerPairing I M k x h = 0 := by
  refine ⟨fun hx h => by rw [hx, map_zero, LinearMap.zero_apply], fun hx => ?_⟩
  exact kroneckerPairing_injective k ((LinearMap.ext hx).trans (map_zero _).symm)

end IndexTheory.DeRham
