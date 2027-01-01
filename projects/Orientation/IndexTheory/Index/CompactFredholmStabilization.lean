import IndexTheory.Index.FredholmStabilization
import IndexTheory.Index.FredholmRestrictedParameter
import Mathlib.Tactic.Linter

/-! A single finite-dimensional stabilizing target space for a compact
family of actual Fredholm operators.  It is constructed by a finite sum of
actual local cokernel complements.  No member is assumed surjective and
no constancy of the original kernel dimension is assumed. -/
noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.CompactFredholmStabilization
open Set Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The common stabilized operator on the original domain times a literal
finite-dimensional subspace of the original target. -/
abbrev augmented (W : Submodule ℝ F) (T : E →L[ℝ] F) : E × W →L[ℝ] F :=
  RestrictedParameter.augmentedMap T W.subtypeL

def enlargeRightInverse {V W : Submodule ℝ F} (hVW : V ≤ W)
    (R : F →L[ℝ] E × V) : F →L[ℝ] E × W :=
  ((ContinuousLinearMap.fst ℝ E V).comp R).prod
    ((V.subtypeL.codRestrict W (fun v => hVW v.property)).comp
      ((ContinuousLinearMap.snd ℝ E V).comp R))

theorem comp_enlargeRightInverse {V W : Submodule ℝ F} (hVW : V ≤ W)
    (T : E →L[ℝ] F) (R : F →L[ℝ] E × V)
    (hR : (augmented V T).comp R = ContinuousLinearMap.id ℝ F) :
    (augmented W T).comp (enlargeRightInverse hVW R) = ContinuousLinearMap.id ℝ F := by
  ext y
  exact congrArg (fun A : F →L[ℝ] F => A y) hR

/-- A compact operator family admits ONE finite-dimensional target
stabilization, together with actual bounded right inverses at every member. -/
theorem exists_common_stabilizer [CompleteSpace E] (K : Set (E →L[ℝ] F))
    (hK : IsCompact K) (hFredholm : ∀ T ∈ K, T.IsFredholm) :
    ∃ W : Submodule ℝ F, FiniteDimensional ℝ W ∧
      ∀ T ∈ K, ∃ R : F →L[ℝ] E × W,
        (augmented W T).comp R = ContinuousLinearMap.id ℝ F := by
  classical
  let p : ∀ T : K, T.val.FredholmPackage :=
    fun T => (hFredholm T.val T.property).nonempty_fredholmPackage.some
  let U : K → Set (E →L[ℝ] F) := fun T => FredholmStabilization.regularDomain (p T)
  have ho : ∀ T, IsOpen (U T) := fun T => FredholmStabilization.isOpen_regularDomain (p T)
  have hc : K ⊆ ⋃ T, U T := by
    intro T hT
    exact mem_iUnion.mpr ⟨⟨T,hT⟩, FredholmStabilization.center_mem_regularDomain (p ⟨T,hT⟩)⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U ho hc
  let W : Submodule ℝ F := s.sup (fun T => (p T).decCodom.X₀)
  let : ∀ T : K, FiniteDimensional ℝ (p T).decCodom.X₀ := fun T => (p T).decCodom.finite_X₀
  refine ⟨W, inferInstance, ?_⟩
  intro T hT
  obtain ⟨S, hS⟩ := mem_iUnion.mp (hs hT)
  obtain ⟨hSs, hTS⟩ := mem_iUnion.mp hS
  have hle : (p S).decCodom.X₀ ≤ W := Finset.le_sup (f := fun T => (p T).decCodom.X₀) hSs
  refine ⟨enlargeRightInverse hle (FredholmStabilization.nearbyRightInverse (p S) T), ?_⟩
  exact comp_enlargeRightInverse hle T _ (FredholmStabilization.comp_nearbyRightInverse (p S) hTS)

/-- Compact parameter spaces are used through the actual operator-norm
continuous image, so the conclusion applies across rank jumps. -/
theorem exists_stabilizer_of_compact_family {P : Type*} [TopologicalSpace P]
    [CompactSpace P] [CompleteSpace E] (D : P → E →L[ℝ] F)
    (hD : Continuous D) (hFredholm : ∀ p, (D p).IsFredholm) :
    ∃ W : Submodule ℝ F, FiniteDimensional ℝ W ∧
      ∀ p, ∃ R : F →L[ℝ] E × W,
        (augmented W (D p)).comp R = ContinuousLinearMap.id ℝ F := by
  obtain ⟨W,hW,hR⟩ := exists_common_stabilizer (range D) (isCompact_range hD)
    (by rintro T ⟨p,rfl⟩; exact hFredholm p)
  exact ⟨W,hW,fun p => hR (D p) ⟨p,rfl⟩⟩

/-- Finite stabilization has a genuinely finite kernel.  The argument uses
the exact original kernel of the restricted parameter projection. -/
theorem finiteDimensional_augmented_kernel (W : Submodule ℝ F)
    [FiniteDimensional ℝ W] (T : E →L[ℝ] F) (hT : T.IsFredholm) :
    FiniteDimensional ℝ (augmented W T).ker := by
  let A := RestrictedParameter.parameterProjection T W.subtypeL
  let : FiniteDimensional ℝ T.ker := hT.finite_ker
  let : FiniteDimensional ℝ A.ker :=
    (RestrictedParameter.parameterKernelEquiv T W.subtypeL).symm.finiteDimensional
  let : FiniteDimensional ℝ ((⊤ : Submodule ℝ W).comap A.toLinearMap) := inferInstance
  exact Module.Finite.of_surjective ((⊤ : Submodule ℝ W).comap A.toLinearMap).subtype
    (fun x => ⟨⟨x,Submodule.mem_top⟩,rfl⟩)

/-- The finite stabilized kernel has the original analytic index plus the
literal stabilizing-space dimension.  Cokernel information is not discarded. -/
theorem stabilized_kernel_dimension (W : Submodule ℝ F)
    [FiniteDimensional ℝ W] (T : E →L[ℝ] F) (hT : T.IsFredholm)
    (honto : Function.Surjective (augmented W T)) :
    (Module.finrank ℝ (augmented W T).ker : ℤ) =
      T.toLinearMap.index + Module.finrank ℝ W := by
  let : FiniteDimensional ℝ (augmented W T).ker := finiteDimensional_augmented_kernel W T hT
  have hi := RestrictedParameter.parameterProjection_index T W.subtypeL honto
  rw [LinearMap.index_eq_of_finiteDimensional] at hi
  change (Module.finrank ℝ (augmented W T).ker : ℤ) - Module.finrank ℝ W = T.toLinearMap.index at hi
  omega

/-- The common stabilizer retains the dimension formula for every family
member, even where the unstabilized kernels change dimension. -/
theorem exists_common_stabilizer_with_kernel_dimension [CompleteSpace E]
    (K : Set (E →L[ℝ] F)) (hK : IsCompact K) (hFredholm : ∀ T ∈ K, T.IsFredholm) :
    ∃ W : Submodule ℝ F, FiniteDimensional ℝ W ∧
      ∀ T ∈ K, (∃ R : F →L[ℝ] E × W,
        (augmented W T).comp R = ContinuousLinearMap.id ℝ F) ∧
        FiniteDimensional ℝ (augmented W T).ker ∧
        (Module.finrank ℝ (augmented W T).ker : ℤ) =
          T.toLinearMap.index + Module.finrank ℝ W := by
  obtain ⟨W,hW,hR⟩ := exists_common_stabilizer K hK hFredholm
  let := hW
  refine ⟨W,hW,?_⟩
  intro T hT
  obtain ⟨R,hTR⟩ := hR T hT
  have hs : Function.Surjective (augmented W T) := fun y =>
    ⟨R y,congrArg (fun A : F →L[ℝ] F => A y) hTR⟩
  exact ⟨⟨R,hTR⟩,finiteDimensional_augmented_kernel W T (hFredholm T hT),
    stabilized_kernel_dimension W T (hFredholm T hT) hs⟩

end IndexTheory.Index.CompactFredholmStabilization
#lint- only unusedArguments simpNF synTaut
