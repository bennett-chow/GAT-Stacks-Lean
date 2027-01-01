import Continuation.SignatureSmoothMayerVietoris.ChainExact
import Continuation.SignatureSmoothSubdivision.SmallChainComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-! The two-open smooth Mayer–Vietoris short exact sequence. -/

noncomputable section
open Manifold TopologicalSpace CategoryTheory
open scoped Manifold ContDiff
namespace IndexTheory.DeRham

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]

variable (U V : Opens M)

variable (I) in
/-- The product of the smooth chain complexes of the two open sets. -/
def smoothMVMiddleComplex : ChainComplex (ModuleCat ℝ) ℕ :=
  ChainComplex.of
    (fun k => ModuleCat.of ℝ (SmoothChain I U k × SmoothChain I V k))
    (fun k => ModuleCat.ofHom ((smoothBoundary k).prodMap (smoothBoundary k)))
    (fun k => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      exact Prod.ext (smoothBoundary_smoothBoundary k c.1)
        (smoothBoundary_smoothBoundary k c.2))

theorem smoothMVMiddleComplex_d (k : ℕ) :
    (smoothMVMiddleComplex I U V).d (k + 1) k =
      ModuleCat.ofHom ((smoothBoundary k).prodMap (smoothBoundary k)) :=
  ChainComplex.of_d
    (X := fun k => ModuleCat.of ℝ (SmoothChain I U k × SmoothChain I V k))
    (d := fun k => ModuleCat.ofHom ((smoothBoundary k).prodMap (smoothBoundary k))) k

/-- Inclusion with opposite signs as a chain-complex morphism. -/
def smoothMVDifferenceHom :
    smoothChainComplex I (U ⊓ V : Opens M) ⟶ smoothMVMiddleComplex I U V where
  f k := ModuleCat.ofHom (smoothMVChainDifference U V k)
  comm' := by
    intro i j hij
    have hi : j + 1 = i := hij
    subst hi
    rw [smoothChainComplex_d, smoothMVMiddleComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change SmoothChain I (U ⊓ V : Opens M) (j + 1) at c
    refine Prod.ext ?_ ?_
    · change smoothBoundary j
          (smoothChainMap (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
            (contMDiff_inclusion inf_le_left) (j + 1) c) =
        smoothChainMap (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
          (contMDiff_inclusion inf_le_left) j (smoothBoundary j c)
      exact smoothBoundary_smoothChainMap _ _ j c
    · change smoothBoundary j
          (-smoothChainMap (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
            (contMDiff_inclusion inf_le_right) (j + 1) c) =
        -smoothChainMap (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
          (contMDiff_inclusion inf_le_right) j (smoothBoundary j c)
      rw [map_neg, smoothBoundary_smoothChainMap]

/-- Addition of the two ambient images as a map to the small-chain complex. -/
def smoothMVSumHom : smoothMVMiddleComplex I U V ⟶
    smoothSmallChainComplex I M (smvFamily U V) where
  f k := ModuleCat.ofHom (smoothMVChainSum U V k)
  comm' := by
    intro i j hij
    have hi : j + 1 = i := hij
    subst hi
    rw [smoothMVMiddleComplex_d, smoothSmallChainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    change smoothBoundary j
      (smoothChainMap (Subtype.val : U → M) contMDiff_subtype_val (j + 1) c.1 +
        smoothChainMap (Subtype.val : V → M) contMDiff_subtype_val (j + 1) c.2) =
      smoothChainMap (Subtype.val : U → M) contMDiff_subtype_val j (smoothBoundary j c.1) +
        smoothChainMap (Subtype.val : V → M) contMDiff_subtype_val j (smoothBoundary j c.2)
    rw [map_add, smoothBoundary_smoothChainMap, smoothBoundary_smoothChainMap]

theorem smoothMVDifferenceHom_comp_sum :
    smoothMVDifferenceHom (I := I) U V ≫ smoothMVSumHom U V = 0 := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact smoothMVChainSum_difference U V k

/-- The smooth Mayer–Vietoris short complex, with its canonical inclusion maps. -/
def smoothMVShortComplex : ShortComplex (ChainComplex (ModuleCat ℝ) ℕ) :=
  ShortComplex.mk (smoothMVDifferenceHom (I := I) U V) (smoothMVSumHom U V)
    (smoothMVDifferenceHom_comp_sum U V)

/-- The two-open smooth Mayer–Vietoris sequence is degreewise short exact. -/
theorem smoothMVShortComplex_shortExact :
    (smoothMVShortComplex (I := I) U V).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro k
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff]
    exact fun x hx => (smoothMVChain_exact U V k x).mp hx
  · exact (ModuleCat.mono_iff_injective _).mpr (smoothMVChainDifference_injective U V k)
  · exact (ModuleCat.epi_iff_surjective _).mpr (smoothMVChainSum_surjective U V k)

end IndexTheory.DeRham
