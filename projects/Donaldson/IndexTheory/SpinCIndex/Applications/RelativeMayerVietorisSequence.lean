import IndexTheory.SpinCIndex.Applications.RealKernelShortExact
import IndexTheory.SpinCIndex.Applications.RelativeOpenCochainSequence

/-!
# Constructed real relative Mayer–Vietoris kernel sequence

Restrict the actual smooth absolute two-open-set sequence to an open
submanifold. Its first restriction is degreewise surjective by extension on
injectively included small simplices. The snake lemma then proves that the
actual kernel sequence is short exact. Identifying its terms and proving its
first comparison with the existing relative cochains are subsequent steps.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.RelativeMayerVietorisSequence
open IndexTheory.DeRham
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

/-- The literal intersection, viewed as an open subset of the original relative submanifold. -/
def within (S U : Opens M) : Opens S :=
  ⟨Subtype.val ⁻¹' (U : Set M), U.isOpen.preimage continuous_subtype_val⟩

/-- The entire actual absolute Mayer–Vietoris sequence restricted to S. -/
def restrictionRow (S U V : Opens M) : smvShortComplex (I := I) U V ⟶
    smvShortComplex (I := I) (within S U) (within S V) :=
  smvShortComplexMap (contMDiff_subtype_val (I := I) (U := S))
    (fun _ h => h) (fun _ h => h)

/-- The actual map on small simplices underlying the first row restriction. -/
def smallSimplexInclusion (S U V : Opens M) (n : ℕ) :
    SmallSimplex I S (smvFamily (within S U) (within S V)) n →
      SmallSimplex I M (smvFamily U V) n :=
  fun σ => ⟨σ.val.toAmbient,
    isSmall_smvFamily_pushforward (contMDiff_subtype_val (I := I) (U := S))
      (fun _ h => h) (fun _ h => h) σ.property⟩

theorem smallSimplexInclusion_injective (S U V : Opens M) (n : ℕ) :
    Function.Injective (smallSimplexInclusion I S U V n) := by
  intro a b hab
  apply Subtype.ext
  exact SmoothSimplex.toAmbient_injective (congrArg Subtype.val hab)

/-- The first row restriction is onto in every degree; no cochain section is claimed. -/
theorem first_surjective (S U V : Opens M) (n : ℕ) :
    Function.Surjective ((restrictionRow I S U V).τ₁.f n) := by
  intro φ
  refine ⟨Function.extend (smallSimplexInclusion I S U V n) φ 0, ?_⟩
  funext σ
  exact (smallSimplexInclusion_injective I S U V n).extend_apply φ 0 σ

theorem first_epi (S U V : Opens M) : Epi (restrictionRow I S U V).τ₁ := by
  apply HomologicalComplex.epi_of_epi_f
  intro n
  exact (ModuleCat.epi_iff_surjective _).mpr (first_surjective I S U V n)

/-- The constructed relative kernel of the actual absolute Mayer–Vietoris row restriction. -/
def sequence (S U V : Opens M) : ShortComplex (CochainComplex (ModuleCat ℝ) ℕ) :=
  kernel (restrictionRow I S U V)

/-- The actual relative kernel sequence is short exact, with no Mayer–Vietoris hypothesis. -/
theorem shortExact (S U V : Opens M) : (sequence I S U V).ShortExact := by
  have := first_epi I S U V
  exact RealKernelShortExact.kernel_shortExact (restrictionRow I S U V)
    (smvShortComplex_shortExact U V)
    (smvShortComplex_shortExact (within S U) (within S V))

/-- Preserve the literal first kernel when projecting the constructed short complex. -/
def firstIso (S U V : Opens M) :
    (sequence I S U V).X₁ ≅ kernel (restrictionRow I S U V).τ₁ :=
  PreservesKernel.iso ShortComplex.π₁ (restrictionRow I S U V)

end IndexTheory.SpinCIndex.RelativeMayerVietorisSequence
