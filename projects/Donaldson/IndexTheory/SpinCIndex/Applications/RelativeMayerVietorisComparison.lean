import IndexTheory.SpinCIndex.Applications.RelativeMayerVietorisSequence

/-!
# Actual relative small-cochain comparison for two open sets

The first term of the constructed relative Mayer–Vietoris kernel sequence
computes the EXISTING relative smooth cohomology when the two opens cover.
The comparison is the literal full-to-small restriction on kernels, and is
proved a quasi-isomorphism from the two actual short exact pair sequences.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.RelativeMayerVietorisComparison
open IndexTheory.DeRham RelativeMayerVietorisSequence
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

/-- The genuine kernel / small-ambient / small-subspace pair row. -/
def smallPairSequence (S U V : Opens M) : ShortComplex (CochainComplex (ModuleCat ℝ) ℕ) :=
  ShortComplex.mk (kernel.ι (restrictionRow I S U V).τ₁)
    (restrictionRow I S U V).τ₁ (kernel.condition _)

theorem smallPairSequence_shortExact (S U V : Opens M) :
    (smallPairSequence I S U V).ShortExact := by
  have := first_epi I S U V
  exact { exact := (smallPairSequence I S U V).exact_of_f_is_kernel (kernelIsKernel _)
          mono_f := inferInstanceAs (Mono (kernel.ι (restrictionRow I S U V).τ₁))
          epi_g := first_epi I S U V }

/-- The actual restriction square commutes before passing to any cohomology. -/
theorem comparison_square (S U V : Opens M) :
    smoothCochainPullbackHom (I := I) (J := I) (Subtype.val : S → M) contMDiff_subtype_val ≫
      smallRestrictHom (smvFamily (within S U) (within S V)) =
    smallRestrictHom (smvFamily U V) ≫ (restrictionRow I S U V).τ₁ := rfl

/-- The canonical kernel map, preceded by the literal relative-kernel identification. -/
def kernelComparison (S U V : Opens M) :
    relCochainComplex I M (S : Set M) ⟶ kernel (restrictionRow I S U V).τ₁ :=
  (RelativeOpenCochainSequence.kernelIso (I := I) S).hom ≫
    kernel.map _ _ (smallRestrictHom (smvFamily U V))
      (smallRestrictHom (smvFamily (within S U) (within S V))) (comparison_square I S U V)

/-- Kernel comparison retains the full-to-small restriction of each actual relative cochain. -/
theorem kernelComparison_inclusion (S U V : Opens M) :
    kernelComparison I S U V ≫ kernel.ι (restrictionRow I S U V).τ₁ =
      RelativeSmoothIntegration.relativeInclusion (I := I) (S : Set M) ≫
        smallRestrictHom (smvFamily U V) := by
  rw [kernelComparison, Category.assoc, kernel.lift_ι]
  erw [← Category.assoc, RelativeOpenCochainSequence.kernelIso_inclusion]
  rfl

/-- The actual morphism of the original full and constructed small pair sequences. -/
def pairSequenceMap (S U V : Opens M) :
    RelativeOpenCochainSequence.sequence (I := I) S ⟶ smallPairSequence I S U V where
  τ₁ := kernelComparison I S U V
  τ₂ := smallRestrictHom (smvFamily U V)
  τ₃ := smallRestrictHom (smvFamily (within S U) (within S V))
  comm₁₂ := kernelComparison_inclusion I S U V
  comm₂₃ := (comparison_square I S U V).symm

/-- The actual induced opens still cover the original relative submanifold. -/
theorem within_cover (S U V : Opens M) (hUV : U ⊔ V = ⊤) : within S U ⊔ within S V = ⊤ := by
  ext x
  change ((x : M) ∈ U ∨ (x : M) ∈ V) ↔ True
  constructor
  · intro _; trivial
  · intro _
    have h : (x : M) ∈ U ⊔ V := hUV.symm ▸ Set.mem_univ _
    exact h

/-- Kernel comparison is a quasi-isomorphism for the actual open cover. -/
theorem kernelComparison_quasiIso (S U V : Opens M) (hUV : U ⊔ V = ⊤) :
    QuasiIso (kernelComparison I S U V) := by
  have hM : QuasiIso (smallRestrictHom (I := I) (smvFamily U V)) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact isIso_homologyMap_smallRestrictHom (smvFamily_isOpen U V) (smvFamily_cover U V hUV) n
  have hS : QuasiIso (smallRestrictHom (I := I) (smvFamily (within S U) (within S V))) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact isIso_homologyMap_smallRestrictHom (smvFamily_isOpen _ _)
      (smvFamily_cover _ _ (within_cover S U V hUV)) n
  exact RealKernelShortExact.quasiIso_first (pairSequenceMap I S U V)
    (RelativeOpenCochainSequence.shortExact S) (smallPairSequence_shortExact I S U V) hM hS

/-- The first comparison required by the exact real relative Mayer–Vietoris contract. -/
def comparison (S U V : Opens M) :
    relCochainComplex I M (S : Set M) ⟶ (RelativeMayerVietorisSequence.sequence I S U V).X₁ :=
  kernelComparison I S U V ≫ (firstIso I S U V).inv

theorem comparison_quasiIso (S U V : Opens M) (hUV : U ⊔ V = ⊤) :
    QuasiIso (comparison I S U V) := by
  have := kernelComparison_quasiIso I S U V hUV
  exact inferInstanceAs (QuasiIso (kernelComparison I S U V ≫ (firstIso I S U V).inv))

end IndexTheory.SpinCIndex.RelativeMayerVietorisComparison
