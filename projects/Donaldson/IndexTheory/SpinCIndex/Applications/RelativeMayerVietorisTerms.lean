import IndexTheory.SpinCIndex.Applications.RelativeMayerVietorisComparison
import IndexTheory.SpinCIndex.Applications.RelativePairDetectionContract
import IndexTheory.SpinCIndex.Applications.RealKernelBiproduct

/-! # Actual terms and restrictions of real relative Mayer–Vietoris

Smooth nested-subspace swaps preserve the underlying point. The constructed
kernel row is identified with the existing relative cochain carriers, and
its first/middle comparisons induce EXACTLY the actual open restrictions.
No chart gluing or finite-cover detection is assumed by these identifications.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.RelativeMayerVietorisTerms
open IndexTheory.DeRham RelativeMayerVietorisSequence
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

def swap (S U : Opens M) : within S U → within U S :=
  fun p => ⟨⟨p.val.val,p.property⟩,p.val.property⟩

theorem swap_contMDiff (S U : Opens M) : ContMDiff I I ∞ (swap S U) := by
  intro x
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  exact ((contMDiff_subtype_val (I := I) (U := S)).comp
    (contMDiff_subtype_val (I := I) (U := within S U))).contMDiffAt

def swapCochainIso (S U : Opens M) :
    smoothCochainComplex I (within S U) ≅ smoothCochainComplex I (within U S) where
  hom := smoothCochainPullbackHom (swap U S) (swap_contMDiff I U S)
  inv := smoothCochainPullbackHom (swap S U) (swap_contMDiff I S U)
  hom_inv_id := by
    ext n c
    funext σ
    rfl
  inv_hom_id := by
    ext n c
    funext σ
    rfl

/-- Actual restriction, with the nested open predicates exchanged. -/
def carrierPullback (S U : Opens M) : smoothCochainComplex I U ⟶
    smoothCochainComplex I (within S U) :=
  smoothCochainPullbackHom (I := I) (J := I)
    (Subtype.val : within U S → U) contMDiff_subtype_val ≫ (swapCochainIso I S U).inv

/-- Identify the actual carrier restriction kernel with the original relative complex. -/
def carrierKernelIso (S U : Opens M) : kernel (carrierPullback I S U) ≅
    relCochainComplex I U (within U S : Set U) :=
  kernelCompMono _ (swapCochainIso I S U).inv ≪≫
    (RelativeOpenCochainSequence.kernelIso (I := I) (within U S)).symm

/-- This identification keeps the literal relative cochain inclusion. -/
theorem carrierKernelIso_inclusion (S U : Opens M) :
    (carrierKernelIso I S U).hom ≫
      RelativeSmoothIntegration.relativeInclusion (I := I) (within U S : Set U) =
    kernel.ι (carrierPullback I S U) := by
  rw [← RelativeOpenCochainSequence.kernelIso_inclusion (within U S)]
  change (kernelCompMono _ (swapCochainIso I S U).inv).hom ≫
    (RelativeOpenCochainSequence.kernelIso (I := I) (within U S)).inv ≫
    (RelativeOpenCochainSequence.kernelIso (I := I) (within U S)).hom ≫ _ = _
  rw [Iso.inv_hom_id_assoc]
  exact kernel.lift_ι _ _ _

/-- The actual overlap vertical map is the original carrier restriction. -/
theorem overlap_map_eq (S U V : Opens M) :
    (restrictionRow I S U V).τ₃ = carrierPullback I S (U ⊓ V) := by
  ext n c
  rfl

/-- The actual overlap kernel term is the existing relative cochain complex. -/
def overlapIso (S U V : Opens M) : (RelativeMayerVietorisSequence.sequence I S U V).X₃ ≅
    relCochainComplex I (U ⊓ V : Opens M) (within (U ⊓ V) S : Set (U ⊓ V : Opens M)) :=
  (PreservesKernel.iso ShortComplex.π₃ (restrictionRow I S U V)) ≪≫
    kernelIsoOfEq (overlap_map_eq I S U V) ≪≫ carrierKernelIso I S (U ⊓ V)

/-- The actual absolute middle complex is its binary cochain biproduct. -/
def absoluteMiddleIso (U V : Opens M) : smvMiddleComplex I U V ≅
    smoothCochainComplex I U ⊞ smoothCochainComplex I V where
  hom := biprod.lift (smvFst I U V) (smvSnd I U V)
  inv := biprod.desc (smvInl I U V) (smvInr I U V)
  hom_inv_id := by
    rw [biprod.lift_desc]
    exact smvFst_smvInl_add_smvSnd_smvInr I U V
  inv_hom_id := by
    apply biprod.hom_ext <;> apply biprod.hom_ext' <;>
      simp [Category.assoc, smvInl_smvFst, smvInr_smvFst, smvInl_smvSnd, smvInr_smvSnd]

/-- The actual middle restriction becomes the binary sum of actual carrier restrictions. -/
theorem middle_natural (S U V : Opens M) :
    (restrictionRow I S U V).τ₂ ≫ (absoluteMiddleIso I (within S U) (within S V)).hom =
      (absoluteMiddleIso I U V).hom ≫ biprod.map (carrierPullback I S U) (carrierPullback I S V) := by
  apply biprod.hom_ext
  · change ((restrictionRow I S U V).τ₂ ≫
      biprod.lift (smvFst I (within S U) (within S V)) (smvSnd I (within S U) (within S V))) ≫ biprod.fst =
        (biprod.lift (smvFst I U V) (smvSnd I U V) ≫
          biprod.map (carrierPullback I S U) (carrierPullback I S V)) ≫ biprod.fst
    erw [Category.assoc, Category.assoc, biprod.lift_fst, biprod.map_fst,
      ← Category.assoc, biprod.lift_fst]
    rfl
  · change ((restrictionRow I S U V).τ₂ ≫
      biprod.lift (smvFst I (within S U) (within S V)) (smvSnd I (within S U) (within S V))) ≫ biprod.snd =
        (biprod.lift (smvFst I U V) (smvSnd I U V) ≫
          biprod.map (carrierPullback I S U) (carrierPullback I S V)) ≫ biprod.snd
    erw [Category.assoc, Category.assoc, biprod.lift_snd, biprod.map_snd,
      ← Category.assoc, biprod.lift_snd]
    rfl

/-- The actual middle kernel term is the binary sum of the original relative complexes. -/
def middleIso (S U V : Opens M) : (RelativeMayerVietorisSequence.sequence I S U V).X₂ ≅
    relCochainComplex I U (within U S : Set U) ⊞ relCochainComplex I V (within V S : Set V) :=
  (PreservesKernel.iso ShortComplex.π₂ (restrictionRow I S U V)) ≪≫
    kernel.mapIso (restrictionRow I S U V).τ₂
      (biprod.map (carrierPullback I S U) (carrierPullback I S V))
      (absoluteMiddleIso I U V) (absoluteMiddleIso I (within S U) (within S V))
      (middle_natural I S U V) ≪≫
    RealKernelBiproduct.iso (carrierPullback I S U) (carrierPullback I S V) ≪≫
      biprod.mapIso (carrierKernelIso I S U) (carrierKernelIso I S V)


/-- The first middle projection retains the original absolute restriction. -/
theorem middle_left_inclusion (S U V : Opens M) :
    (middleIso I S U V).hom ≫ biprod.fst ≫
      RelativeSmoothIntegration.relativeInclusion (I := I) (within U S : Set U) =
    (kernel.ι (restrictionRow I S U V)).τ₂ ≫ smvFst I U V := by
  change (PreservesKernel.iso ShortComplex.π₂ (restrictionRow I S U V)).hom ≫
    (kernel.mapIso (restrictionRow I S U V).τ₂
      (biprod.map (carrierPullback I S U) (carrierPullback I S V))
      (absoluteMiddleIso I U V) (absoluteMiddleIso I (within S U) (within S V))
      (middle_natural I S U V)).hom ≫
    (RealKernelBiproduct.iso (carrierPullback I S U) (carrierPullback I S V)).hom ≫
    biprod.map (carrierKernelIso I S U).hom (carrierKernelIso I S V).hom ≫
    biprod.fst ≫ RelativeSmoothIntegration.relativeInclusion (I := I) (within U S : Set U) = _
  erw [biprod.map_fst_assoc, carrierKernelIso_inclusion, RealKernelBiproduct.left_inclusion]
  change (PreservesKernel.iso ShortComplex.π₂ (restrictionRow I S U V)).hom ≫
    kernel.map _ _ (absoluteMiddleIso I U V).hom (absoluteMiddleIso I (within S U) (within S V)).hom
      (middle_natural I S U V) ≫ kernel.ι _ ≫ biprod.fst = _
  erw [kernel.lift_ι_assoc]
  change (PreservesKernel.iso ShortComplex.π₂ (restrictionRow I S U V)).hom ≫
    kernel.ι (restrictionRow I S U V).τ₂ ≫
      biprod.lift (smvFst I U V) (smvSnd I U V) ≫ biprod.fst = _
  erw [biprod.lift_fst]
  change kernelComparison (restrictionRow I S U V) ShortComplex.π₂ ≫
    kernel.ι (restrictionRow I S U V).τ₂ ≫ smvFst I U V = _
  exact kernelComparison_comp_ι_assoc (restrictionRow I S U V) ShortComplex.π₂ (smvFst I U V)

/-- The second middle projection retains the original absolute restriction. -/
theorem middle_right_inclusion (S U V : Opens M) :
    (middleIso I S U V).hom ≫ biprod.snd ≫
      RelativeSmoothIntegration.relativeInclusion (I := I) (within V S : Set V) =
    (kernel.ι (restrictionRow I S U V)).τ₂ ≫ smvSnd I U V := by
  change (PreservesKernel.iso ShortComplex.π₂ (restrictionRow I S U V)).hom ≫
    (kernel.mapIso (restrictionRow I S U V).τ₂
      (biprod.map (carrierPullback I S U) (carrierPullback I S V))
      (absoluteMiddleIso I U V) (absoluteMiddleIso I (within S U) (within S V))
      (middle_natural I S U V)).hom ≫
    (RealKernelBiproduct.iso (carrierPullback I S U) (carrierPullback I S V)).hom ≫
    biprod.map (carrierKernelIso I S U).hom (carrierKernelIso I S V).hom ≫
    biprod.snd ≫ RelativeSmoothIntegration.relativeInclusion (I := I) (within V S : Set V) = _
  erw [biprod.map_snd_assoc, carrierKernelIso_inclusion, RealKernelBiproduct.right_inclusion]
  change (PreservesKernel.iso ShortComplex.π₂ (restrictionRow I S U V)).hom ≫
    kernel.map _ _ (absoluteMiddleIso I U V).hom (absoluteMiddleIso I (within S U) (within S V)).hom
      (middle_natural I S U V) ≫ kernel.ι _ ≫ biprod.snd = _
  erw [kernel.lift_ι_assoc]
  change (PreservesKernel.iso ShortComplex.π₂ (restrictionRow I S U V)).hom ≫
    kernel.ι (restrictionRow I S U V).τ₂ ≫
      biprod.lift (smvFst I U V) (smvSnd I U V) ≫ biprod.snd = _
  erw [biprod.lift_snd]
  change kernelComparison (restrictionRow I S U V) ShortComplex.π₂ ≫
    kernel.ι (restrictionRow I S U V).τ₂ ≫ smvSnd I U V = _
  exact kernelComparison_comp_ι_assoc (restrictionRow I S U V) ShortComplex.π₂ (smvSnd I U V)

/-- The first projection-preserved kernel retains its actual inclusion. -/
theorem firstIso_inclusion (S U V : Opens M) :
    (firstIso I S U V).hom ≫ kernel.ι (restrictionRow I S U V).τ₁ =
      (kernel.ι (restrictionRow I S U V)).τ₁ := by
  change (PreservesKernel.iso ShortComplex.π₁ (restrictionRow I S U V)).hom ≫
    kernel.ι (restrictionRow I S U V).τ₁ = _
  rw [PreservesKernel.iso_hom]
  exact kernelComparison_comp_ι (restrictionRow I S U V) ShortComplex.π₁

/-- The first relative comparison preserves literal full-to-small restriction. -/
theorem comparison_inclusion (S U V : Opens M) :
    RelativeMayerVietorisComparison.comparison I S U V ≫
      (kernel.ι (restrictionRow I S U V)).τ₁ =
    RelativeSmoothIntegration.relativeInclusion (I := I) (S : Set M) ≫
      smallRestrictHom (smvFamily U V) := by
  unfold RelativeMayerVietorisComparison.comparison
  erw [Category.assoc, ← firstIso_inclusion I S U V, Iso.inv_hom_id_assoc]
  exact RelativeMayerVietorisComparison.kernelComparison_inclusion I S U V


/-- An actual monic carrier inclusion detects the restriction in a commuting diagram. -/
theorem restriction_eq_of_inclusions {C : Type*} [Category* C] [HasZeroMorphisms C]
    {K R : ShortComplex C} (τ : K ⟶ R) {G A P Q : C}
    (c : G ⟶ K.X₁) (i : G ⟶ A) (b : A ⟶ R.X₁)
    (m : K.X₂ ⟶ P) (j : P ⟶ Q) [Mono j] (t : R.X₂ ⟶ Q)
    (a : A ⟶ Q) (r : G ⟶ P)
    (hc : c ≫ τ.τ₁ = i ≫ b) (hm : m ≫ j = τ.τ₂ ≫ t)
    (ha : b ≫ R.f ≫ t = a) (hr : r ≫ j = i ≫ a) :
    c ≫ K.f ≫ m = r := by
  apply (cancel_mono j).mp
  calc
    (c ≫ K.f ≫ m) ≫ j = c ≫ K.f ≫ τ.τ₂ ≫ t := by
      simp only [Category.assoc, hm]
    _ = c ≫ τ.τ₁ ≫ R.f ≫ t := by
      rw [← Category.assoc K.f, ← τ.comm₁₂, Category.assoc]
    _ = i ≫ b ≫ R.f ≫ t := by
      rw [← Category.assoc c, hc, Category.assoc]
    _ = r ≫ j := by rw [ha, hr]

/-- The first Mayer-Vietoris component is EXACTLY the original relative restriction. -/
theorem comparison_left (S U V : Opens M) :
    RelativeMayerVietorisComparison.comparison I S U V ≫
      (RelativeMayerVietorisSequence.sequence I S U V).f ≫
      (middleIso I S U V).hom ≫ biprod.fst =
    RelativePairDetectionContract.restriction I (S : Set M) U := by
  have : Mono (RelativeSmoothIntegration.relativeInclusion (I := I) (within U S : Set U)) :=
    (RelativeOpenCochainSequence.shortExact (I := I) (within U S)).mono_f
  exact restriction_eq_of_inclusions (kernel.ι (restrictionRow I S U V))
    (RelativeMayerVietorisComparison.comparison I S U V)
    (RelativeSmoothIntegration.relativeInclusion (I := I) (S : Set M))
    (smallRestrictHom (smvFamily U V))
    ((middleIso I S U V).hom ≫ biprod.fst)
    (RelativeSmoothIntegration.relativeInclusion (I := I) (within U S : Set U))
    (smvFst I U V)
    (smoothCochainPullbackHom (I := I) (J := I) (Subtype.val : U → M) contMDiff_subtype_val)
    (RelativePairDetectionContract.restriction I (S : Set M) U)
    (comparison_inclusion I S U V)
    ((Category.assoc _ _ _).trans (middle_left_inclusion I S U V)) rfl rfl

/-- The second Mayer-Vietoris component is EXACTLY the original relative restriction. -/
theorem comparison_right (S U V : Opens M) :
    RelativeMayerVietorisComparison.comparison I S U V ≫
      (RelativeMayerVietorisSequence.sequence I S U V).f ≫
      (middleIso I S U V).hom ≫ biprod.snd =
    RelativePairDetectionContract.restriction I (S : Set M) V := by
  have : Mono (RelativeSmoothIntegration.relativeInclusion (I := I) (within V S : Set V)) :=
    (RelativeOpenCochainSequence.shortExact (I := I) (within V S)).mono_f
  exact restriction_eq_of_inclusions (kernel.ι (restrictionRow I S U V))
    (RelativeMayerVietorisComparison.comparison I S U V)
    (RelativeSmoothIntegration.relativeInclusion (I := I) (S : Set M))
    (smallRestrictHom (smvFamily U V))
    ((middleIso I S U V).hom ≫ biprod.snd)
    (RelativeSmoothIntegration.relativeInclusion (I := I) (within V S : Set V))
    (smvSnd I U V)
    (smoothCochainPullbackHom (I := I) (J := I) (Subtype.val : V → M) contMDiff_subtype_val)
    (RelativePairDetectionContract.restriction I (S : Set M) V)
    (comparison_inclusion I S U V)
    ((Category.assoc _ _ _).trans (middle_right_inclusion I S U V)) rfl rfl

end IndexTheory.SpinCIndex.RelativeMayerVietorisTerms
