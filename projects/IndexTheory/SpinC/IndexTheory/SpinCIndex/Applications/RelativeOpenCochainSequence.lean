import IndexTheory.SpinCIndex.Applications.RelativeCochainRestriction
import IndexTheory.SpinCIndex.Applications.RelativeSmoothIntegration

/-!
# The actual short exact sequence of smooth cochains for an open pair

The existing relative cochains are exactly the kernel of restriction to the
open submanifold. Extension of a cochain is only used degreewise; no cochain
section or topological extension of continuous functions is claimed. This
supplies the pair rows needed for an actual relative Mayer–Vietoris comparison.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.RelativeOpenCochainSequence
open IndexTheory.DeRham RelativeSmoothIntegration
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Relative support is precisely vanishing of the literal open-submanifold restriction. -/
theorem mem_relative_iff_restriction_zero (A : Opens M) (n : ℕ) (φ : SmoothCochain I M n) :
    φ ∈ relCochains I (A : Set M) n ↔
      smoothCochainPullback (Subtype.val : A → M) contMDiff_subtype_val n φ = 0 := by
  constructor
  · intro h
    funext σ
    exact h σ.toAmbient σ.toAmbient_mem
  · intro h σ hσ
    have hv := congrFun h (σ.restrict A hσ)
    change φ ((σ.restrict A hσ).toAmbient) = 0 at hv
    rw [SmoothSimplex.toAmbient_restrict] at hv
    exact hv

/-- Arbitrary smooth singular cochains extend degreewise, since the simplex inclusion is injective. -/
theorem restriction_surjective (A : Opens M) (n : ℕ) :
    Function.Surjective (smoothCochainPullback (I := I) (J := I) (Subtype.val : A → M) contMDiff_subtype_val n) := by
  intro φ
  let f : SmoothSimplex I A n → SmoothSimplex I M n := SmoothSimplex.toAmbient
  refine ⟨Function.extend f φ 0, ?_⟩
  funext σ
  exact SmoothSimplex.toAmbient_injective.extend_apply φ 0 σ

/-- The actual relative inclusion followed by open-set restriction is zero. -/
theorem inclusion_restriction_zero (A : Opens M) :
    relativeInclusion (I := I) (A : Set M) ≫
      smoothCochainPullbackHom (I := I) (J := I) (Subtype.val : A → M) contMDiff_subtype_val = 0 := by
  ext n φ
  exact (mem_relative_iff_restriction_zero A n φ.val).mp φ.property

/-- The literal pair sequence on the existing cochain carriers. -/
def sequence (A : Opens M) : ShortComplex (CochainComplex (ModuleCat ℝ) ℕ) :=
  ShortComplex.mk (relativeInclusion (I := I) (A : Set M))
    (smoothCochainPullbackHom (I := I) (J := I) (Subtype.val : A → M) contMDiff_subtype_val)
    (inclusion_restriction_zero A)

/-- Exactness is proved degreewise on the original cochains, with no cohomological premise. -/
theorem shortExact (A : Opens M) : (sequence (I := I) A).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro φ hφ
    exact ⟨⟨φ, (mem_relative_iff_restriction_zero A n φ).mpr hφ⟩, rfl⟩
  · exact (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  · exact (ModuleCat.epi_iff_surjective _).mpr (restriction_surjective A n)

/-- The existing relative complex is the actual categorical kernel of open restriction. -/
def kernelIso (A : Opens M) : relCochainComplex I M (A : Set M) ≅
    kernel (smoothCochainPullbackHom (I := I) (J := I) (Subtype.val : A → M) contMDiff_subtype_val) := by
  have := (shortExact (I := I) A).mono_f
  exact (shortExact (I := I) A).exact.fIsKernel.conePointUniqueUpToIso (limit.isLimit _)

/-- The kernel identification retains the literal relative-to-absolute inclusion. -/
theorem kernelIso_inclusion (A : Opens M) :
    (kernelIso (I := I) A).hom ≫ kernel.ι
      (smoothCochainPullbackHom (I := I) (J := I) (Subtype.val : A → M) contMDiff_subtype_val) =
    relativeInclusion (I := I) (A : Set M) := by
  have := (shortExact (I := I) A).mono_f
  exact (shortExact (I := I) A).exact.fIsKernel.conePointUniqueUpToIso_hom_comp
    (limit.isLimit _) WalkingParallelPair.zero

end IndexTheory.SpinCIndex.RelativeOpenCochainSequence
