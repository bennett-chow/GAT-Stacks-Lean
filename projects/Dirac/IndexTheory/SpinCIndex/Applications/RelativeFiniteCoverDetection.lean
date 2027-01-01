import IndexTheory.SpinCIndex.Applications.RelativeRegionCohomology

/-!
# Detection by finite actual open covers

The induction is adapted from the retained Pro
`OrbitLineFiniteClassUniqueness.finite_detect`, using the actual real/smooth
region maps and the constructed two-region detection theorem. Actual overlap
vanishings remain explicit until the determinant chart transport supplies them.
-/
noncomputable section
open TopologicalSpace
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.RelativeFiniteCoverDetection
open IndexTheory.DeRham RelativeRegionCohomology
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

/-- Restrictions to a finite union of actual opens detect the existing classes
when the actual chart-versus-prior-union overlaps have lower-degree vanishing.
The empty union is included without a nonemptiness assumption. -/
theorem finite_detect {ι : Type*} (S : Opens M) (U : ι → Opens M) (n : ℕ)
    (hvan : ∀ (i : ι) (t : Finset ι),
      Subsingleton (RegionGroup I S (U i ⊓ t.sup U) n)) (t : Finset ι) :
    ∀ (x y : RegionGroup I S (t.sup U) (n+1)),
      (∀ i (_hi : i ∈ t) (hUi : U i ≤ t.sup U),
        restriction I (n+1) S (t.sup U) (U i) hUi x =
          restriction I (n+1) S (t.sup U) (U i) hUi y) → x = y := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro x y _
    exact (empty_subsingleton I (n+1) S).elim x y
  | @insert i t hit ih =>
    rw [Finset.sup_insert]
    intro x y hxy
    apply unique I S (U i) (t.sup U) n (hvan i t) x y
    · exact hxy i (Finset.mem_insert_self i t) le_sup_left
    · apply ih (restriction I (n+1) S (U i ⊔ t.sup U) (t.sup U) le_sup_right x)
        (restriction I (n+1) S (U i ⊔ t.sup U) (t.sup U) le_sup_right y)
      intro j hj hJ
      change ((restriction I (n+1) S (t.sup U) (U j) hJ).comp
        (restriction I (n+1) S (U i ⊔ t.sup U) (t.sup U) le_sup_right)) x =
        ((restriction I (n+1) S (t.sup U) (U j) hJ).comp
          (restriction I (n+1) S (U i ⊔ t.sup U) (t.sup U) le_sup_right)) y
      rw [restriction_comp]
      exact hxy j (Finset.mem_insert_of_mem hj) (hJ.trans le_sup_right)

/-- Forgetting the full-space wrapper preserves every original point. -/
def topEquiv : (⊤ : Opens M) ≃ M where
  toFun := Subtype.val
  invFun p := ⟨p,trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem topEquiv_symm_contMDiff : ContMDiff I I ∞ (topEquiv (M := M)).symm := by
  intro p
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  exact contMDiffAt_id

/-- Detection on an actual finite cover of the original ambient manifold.
All class restrictions use the literal original inclusions. -/
theorem global_detect {ι : Type*} (S : Opens M) (U : ι → Opens M) (n : ℕ)
    (hvan : ∀ (i : ι) (t : Finset ι),
      Subsingleton (RegionGroup I S (U i ⊓ t.sup U) n))
    (t : Finset ι) (hcover : t.sup U = ⊤)
    (x y : relCohomology I M (S : Set M) (n+1))
    (hxy : ∀ i, i ∈ t →
      relCohomologyMap (Subtype.val : U i → M) contMDiff_subtype_val
        (show Set.MapsTo (Subtype.val : U i → M)
          (RelativePairDetectionContract.onOpen (S : Set M) (U i)) (S : Set M)
          from fun _ h => h) (n+1) x =
      relCohomologyMap (Subtype.val : U i → M) contMDiff_subtype_val
        (show Set.MapsTo (Subtype.val : U i → M)
          (RelativePairDetectionContract.onOpen (S : Set M) (U i)) (S : Set M)
          from fun _ h => h) (n+1) y) : x = y := by
  let f := relCohomologyMap (topEquiv (M := M)) (contMDiff_subtype_val (I := I))
    (show Set.MapsTo (topEquiv (M := M))
      (RelativePairDetectionContract.onOpen (S : Set M) ⊤) (S : Set M)
      from fun _ h => h) (n+1)
  apply (RelativeCohomologyFunctor.map_bijective I (topEquiv (M := M))
    contMDiff_subtype_val (topEquiv_symm_contMDiff I) (fun _ h => h) (fun _ h => h) (n+1)).injective
  change f x = f y
  have finite := finite_detect I S U n hvan t
  rw [hcover] at finite
  apply finite (f x) (f y)
  intro i hi hUi
  change ((restriction I (n+1) S ⊤ (U i) hUi).comp f) x =
    ((restriction I (n+1) S ⊤ (U i) hUi).comp f) y
  have hr : (restriction I (n+1) S ⊤ (U i) hUi).comp f =
      relCohomologyMap (Subtype.val : U i → M) contMDiff_subtype_val
        (show Set.MapsTo (Subtype.val : U i → M)
          (RelativePairDetectionContract.onOpen (S : Set M) (U i)) (S : Set M)
          from fun _ h => h) (n+1) :=
    RelativeCohomologyFunctor.map_comp I _ _ _ _ _ _ _
  rw [hr]
  exact hxy i hi

end IndexTheory.SpinCIndex.RelativeFiniteCoverDetection
