import IndexTheory.SpinCIndex.Applications.RelativeMayerVietorisTerms

/-! # Class detection for an actual relative two-open cover

All cochain rows, term identifications, quasi-isomorphisms and literal
restriction equations are constructed. Only the geometric cover and actual
lower-degree overlap vanishing remain as hypotheses. Applying this to the
original finite determinant cover still requires chart transport and induction.
-/
noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.RelativeMayerVietorisDetection
open IndexTheory.DeRham RelativeMayerVietorisSequence RelativeMayerVietorisTerms
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]

/-- Restrictions to an actual two-open cover detect degree n+1 relative classes
when the actual overlap has vanishing degree n relative cohomology. -/
theorem unique_of_cover (S U V : Opens M) (hUV : U ⊔ V = ⊤) (n : ℕ)
    (hvan : Subsingleton (relCohomology I (U ⊓ V : Opens M)
      (RelativePairDetectionContract.onOpen (S : Set M) (U ⊓ V)) n))
    (a b : relCohomology I M (S : Set M) (n + 1))
    (ha : relCohomologyMap (Subtype.val : U → M) contMDiff_subtype_val
      (show Set.MapsTo (Subtype.val : U → M)
        (RelativePairDetectionContract.onOpen (S : Set M) U) (S : Set M) from fun _ hx => hx) (n + 1) a =
      relCohomologyMap (Subtype.val : U → M) contMDiff_subtype_val
      (show Set.MapsTo (Subtype.val : U → M)
        (RelativePairDetectionContract.onOpen (S : Set M) U) (S : Set M) from fun _ hx => hx) (n + 1) b)
    (hb : relCohomologyMap (Subtype.val : V → M) contMDiff_subtype_val
      (show Set.MapsTo (Subtype.val : V → M)
        (RelativePairDetectionContract.onOpen (S : Set M) V) (S : Set M) from fun _ hx => hx) (n + 1) a =
      relCohomologyMap (Subtype.val : V → M) contMDiff_subtype_val
      (show Set.MapsTo (Subtype.val : V → M)
        (RelativePairDetectionContract.onOpen (S : Set M) V) (S : Set M) from fun _ hx => hx) (n + 1) b) : a = b := by
  have := RelativeMayerVietorisComparison.comparison_quasiIso I S U V hUV
  exact RelativePairDetectionContract.unique_of_relative_sequence I (S : Set M) U V
    (RelativeMayerVietorisSequence.sequence I S U V) (RelativeMayerVietorisSequence.shortExact I S U V)
    (RelativeMayerVietorisComparison.comparison I S U V) (middleIso I S U V) (overlapIso I S U V)
    (comparison_left I S U V) (comparison_right I S U V) n hvan a b ha hb

end IndexTheory.SpinCIndex.RelativeMayerVietorisDetection
