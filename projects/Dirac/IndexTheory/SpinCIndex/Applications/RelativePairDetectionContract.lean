import IndexTheory.SpinCIndex.Applications.RelativeCochainRestriction
import IndexTheory.SpinCIndex.Applications.RealCochainPairDetection

/-!
# Exact remaining relative Mayer–Vietoris producer interface

This module fixes the actual relative cochain complexes and literal open-set
restriction maps. The theorem consumes a short exact sequence and its proved
comparisons. The kernel sequence and its first comparison are constructed
in companion modules; the term identifications and literal restriction
identities remain separate obligations. This conditional consumer proves class
uniqueness in the existing smooth relative cohomology.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.RelativePairDetectionContract
open IndexTheory.DeRham RelativeCochainRestriction RealCochainPairDetection
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

/-- The same relative subset on an actual open submanifold. -/
def onOpen (S : Set M) (U : Opens M) : Set U := {x | (x : M) ∈ S}

/-- The literal cochain restriction, with no new cohomology model. -/
def restriction (S : Set M) (U : Opens M) :
    relCochainComplex I M S ⟶ relCochainComplex I U (onOpen S U) :=
  relativeCochainHom (Subtype.val : U → M) contMDiff_subtype_val (fun _ hx => hx)

/-- This cochain restriction induces exactly the existing public relative map. -/
theorem homologyMap_restriction (S : Set M) (U : Opens M) (n : ℕ) :
    (homologyMap (restriction I S U) n).hom =
      relCohomologyMap (Subtype.val : U → M) contMDiff_subtype_val
        (show Set.MapsTo (Subtype.val : U → M) (onOpen S U) S from fun _ hx => hx) n :=
  homologyMap_relativeCochainHom _ _ _ n

/-- Precise consumer contract for the missing actual relative open-cover sequence.
It proves uniqueness once exactness, the small-cochain comparison, the two
literal restriction identities, and overlap Hⁿ vanishing have been supplied. -/
theorem unique_of_relative_sequence (S : Set M) (U V : Opens M)
    (K : ShortComplex (CochainComplex (ModuleCat ℝ) ℕ)) (hK : K.ShortExact)
    (c : relCochainComplex I M S ⟶ K.X₁) [QuasiIso c]
    (m : K.X₂ ≅ relCochainComplex I U (onOpen S U) ⊞ relCochainComplex I V (onOpen S V))
    (t : K.X₃ ≅ relCochainComplex I (U ⊓ V : Opens M) (onOpen S (U ⊓ V)))
    (hu : c ≫ K.f ≫ m.hom ≫ biprod.fst = restriction I S U)
    (hv : c ≫ K.f ≫ m.hom ≫ biprod.snd = restriction I S V)
    (n : ℕ) (hvan : Subsingleton (relCohomology I (U ⊓ V : Opens M) (onOpen S (U ⊓ V)) n))
    (a b : relCohomology I M S (n + 1))
    (ha : relCohomologyMap (Subtype.val : U → M) contMDiff_subtype_val
      (show Set.MapsTo (Subtype.val : U → M) (onOpen S U) S from fun _ hx => hx) (n + 1) a =
      relCohomologyMap (Subtype.val : U → M) contMDiff_subtype_val
      (show Set.MapsTo (Subtype.val : U → M) (onOpen S U) S from fun _ hx => hx) (n + 1) b)
    (hb : relCohomologyMap (Subtype.val : V → M) contMDiff_subtype_val
      (show Set.MapsTo (Subtype.val : V → M) (onOpen S V) S from fun _ hx => hx) (n + 1) a =
      relCohomologyMap (Subtype.val : V → M) contMDiff_subtype_val
      (show Set.MapsTo (Subtype.val : V → M) (onOpen S V) S from fun _ hx => hx) (n + 1) b) : a = b := by
  have := hvan
  apply unique_of_exact_sequence K hK c m t (restriction I S U) (restriction I S V)
    hu hv n (ModuleCat.isZero_of_subsingleton _) a b
  · change (homologyMap (restriction I S U) (n + 1)).hom a =
      (homologyMap (restriction I S U) (n + 1)).hom b
    rw [homologyMap_restriction]
    exact ha
  · change (homologyMap (restriction I S V) (n + 1)).hom a =
      (homologyMap (restriction I S V) (n + 1)).hom b
    rw [homologyMap_restriction]
    exact hb

end IndexTheory.SpinCIndex.RelativePairDetectionContract
