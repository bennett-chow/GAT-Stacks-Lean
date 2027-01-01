import IndexTheory.SpinCIndex.Applications.RelativeCohomologyFunctor
import IndexTheory.SpinCIndex.Applications.RelativeMayerVietorisDetection

/-!
# Actual smooth relative classes on open regions

Adapt the retained Pro region-restriction implementation to the existing real
smooth complexes. All inclusions and flattenings preserve original points.
-/
noncomputable section
open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.RelativeRegionCohomology
open IndexTheory.DeRham RelativeMayerVietorisSequence RelativePairDetectionContract
open RelativeCohomologyFunctor
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

/-- The same relative cohomology on the actual open region. -/
abbrev RegionGroup (S U : Opens M) (n : ℕ) :=
  relCohomology I U (onOpen (S : Set M) U) n

/-- The original inclusion of open regions. -/
def inclusion (U V : Opens M) (h : V ≤ U) : V → U :=
  fun p => ⟨p.val,h p.property⟩

theorem inclusion_contMDiff (U V : Opens M) (h : V ≤ U) :
    ContMDiff I I ∞ (inclusion U V h) := by
  intro p
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  exact contMDiff_subtype_val.contMDiffAt

/-- Restriction along the literal original region inclusion. -/
def restriction (n : ℕ) (S U V : Opens M) (h : V ≤ U) :
    RegionGroup I S U n →ₗ[ℝ] RegionGroup I S V n :=
  relCohomologyMap (inclusion U V h) (inclusion_contMDiff I U V h)
    (show Set.MapsTo (inclusion U V h) (onOpen (S : Set M) V)
      (onOpen (S : Set M) U) from fun _ hp => hp) n

theorem restriction_id (n : ℕ) (S U : Opens M) :
    restriction I n S U U le_rfl = LinearMap.id := map_id I _ n

theorem restriction_comp (n : ℕ) (S U V W : Opens M) (hV : V ≤ U) (hW : W ≤ V) :
    (restriction I n S V W hW).comp (restriction I n S U V hV) =
      restriction I n S U W (hW.trans hV) := map_comp I _ _ _ _ _ _ n

/-- Flatten the nested open region without changing any original point. -/
def nestedEquiv (V U : Opens M) (h : U ≤ V) : within V U ≃ U where
  toFun p := ⟨p.val.val,p.property⟩
  invFun p := ⟨⟨p.val,h p.property⟩,p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem nestedEquiv_contMDiff (V U : Opens M) (h : U ≤ V) :
    ContMDiff I I ∞ (nestedEquiv V U h) := by
  intro p
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  exact (contMDiff_subtype_val.comp contMDiff_subtype_val).contMDiffAt

theorem nestedEquiv_symm_contMDiff (V U : Opens M) (h : U ≤ V) :
    ContMDiff I I ∞ (nestedEquiv V U h).symm := by
  intro p
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  exact (inclusion_contMDiff I V U h).contMDiffAt

/-- Pullback along the actual nested-region flattening, with unchanged support. -/
def nestedPull (n : ℕ) (S V U : Opens M) (h : U ≤ V) :
    RegionGroup I S U n →ₗ[ℝ] RegionGroup I (within V S) (within V U) n :=
  relCohomologyMap (nestedEquiv V U h) (nestedEquiv_contMDiff I V U h)
    (show Set.MapsTo (nestedEquiv V U h)
      (onOpen (within V S : Set V) (within V U)) (onOpen (S : Set M) U) from fun _ hp => hp) n

theorem nestedPull_bijective (n : ℕ) (S V U : Opens M) (h : U ≤ V) :
    Function.Bijective (nestedPull I n S V U h) :=
  map_bijective I (nestedEquiv V U h) (nestedEquiv_contMDiff I V U h)
    (nestedEquiv_symm_contMDiff I V U h) (fun _ hp => hp) (fun _ hp => hp) n

theorem restriction_nested (n : ℕ) (S V U : Opens M) (h : U ≤ V) :
    (nestedPull I n S V U h).comp (restriction I n S V U h) =
      relCohomologyMap (Subtype.val : within V U → V) contMDiff_subtype_val
        (show Set.MapsTo (Subtype.val : within V U → V)
          (onOpen (within V S : Set V) (within V U)) (within V S : Set V)
          from fun _ hp => hp) n := by
  rw [nestedPull,restriction,map_comp]
  rfl

/-- The empty region, including an empty chart family, has no nonzero class. -/
theorem empty_subsingleton (n : ℕ) (S : Opens M) :
    Subsingleton (RegionGroup I S ⊥ n) := by
  let : IsEmpty (⊥ : Opens M) := ⟨fun p => p.property⟩
  exact RelativeCohomologyFunctor.empty_subsingleton I _ n

/-- Two actual open regions detect classes on their union from vanishing on
that same overlap. The nested subset transport is constructed, not assumed. -/
theorem unique (S A B : Opens M) (n : ℕ)
    (hvan : Subsingleton (RegionGroup I S (A ⊓ B) n))
    (x y : RegionGroup I S (A ⊔ B) (n+1))
    (hA : restriction I (n+1) S (A ⊔ B) A le_sup_left x =
      restriction I (n+1) S (A ⊔ B) A le_sup_left y)
    (hB : restriction I (n+1) S (A ⊔ B) B le_sup_right x =
      restriction I (n+1) S (A ⊔ B) B le_sup_right y) : x = y := by
  let V := A ⊔ B
  let A' := within V A
  let B' := within V B
  let S' := within V S
  have hc : A' ⊔ B' = ⊤ := by
    ext p
    exact iff_true_intro p.property
  have hv : Subsingleton (RegionGroup I S' (A' ⊓ B') n) := by
    have := hvan
    exact (nestedPull_bijective I n S V (A ⊓ B) (inf_le_left.trans le_sup_left)).surjective.subsingleton
  apply RelativeMayerVietorisDetection.unique_of_cover I S' A' B' hc n hv x y
  · have h := congrArg (nestedPull I (n+1) S V A le_sup_left) hA
    change ((nestedPull I (n+1) S V A _).comp (restriction I (n+1) S V A _)) x =
      ((nestedPull I (n+1) S V A _).comp (restriction I (n+1) S V A _)) y at h
    rw [restriction_nested] at h
    exact h
  · have h := congrArg (nestedPull I (n+1) S V B le_sup_right) hB
    change ((nestedPull I (n+1) S V B _).comp (restriction I (n+1) S V B _)) x =
      ((nestedPull I (n+1) S V B _).comp (restriction I (n+1) S V B _)) y at h
    rw [restriction_nested] at h
    exact h

end IndexTheory.SpinCIndex.RelativeRegionCohomology
