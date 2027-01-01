import Continuation.SignatureSmoothMayerVietoris.Sequence

/-! The two projections and summands of the smooth Mayer–Vietoris middle complex. -/

noncomputable section
open Manifold TopologicalSpace CategoryTheory
open scoped Manifold ContDiff
namespace IndexTheory.DeRham

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]

variable (U V : Opens M)

/-- Addition of the ambient inclusions on the product chain complex. -/
def smoothMVSumTotal : smoothMVMiddleComplex I U V ⟶ smoothChainComplex I M :=
  smoothMVSumHom U V ≫ smoothSmallChainInclusion I M (smvFamily U V)

variable (I)

/-- Projection of the product complex onto the smooth chain complex of `U`. -/
def smoothMVFst : smoothMVMiddleComplex I U V ⟶ smoothChainComplex I U where
  f n := ModuleCat.ofHom (LinearMap.fst ℝ (SmoothChain I U n) (SmoothChain I V n))
  comm' := by
    intro i j hij
    have hi : j + 1 = i := hij
    subst hi
    rw [smoothMVMiddleComplex_d, smoothChainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

/-- Projection of the product complex onto the smooth chain complex of `V`. -/
def smoothMVSnd : smoothMVMiddleComplex I U V ⟶ smoothChainComplex I V where
  f n := ModuleCat.ofHom (LinearMap.snd ℝ (SmoothChain I U n) (SmoothChain I V n))
  comm' := by
    intro i j hij
    have hi : j + 1 = i := hij
    subst hi
    rw [smoothMVMiddleComplex_d, smoothChainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

/-- Inclusion of the smooth chain complex of `U` into the product complex. -/
def smoothMVInl : smoothChainComplex I U ⟶ smoothMVMiddleComplex I U V where
  f n := ModuleCat.ofHom (LinearMap.inl ℝ (SmoothChain I U n) (SmoothChain I V n))
  comm' := by
    intro i j hij
    have hi : j + 1 = i := hij
    subst hi
    rw [smoothMVMiddleComplex_d, smoothChainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine Prod.ext rfl ?_
    exact map_zero (smoothBoundary (I := I) (M := V) j)

/-- Inclusion of the smooth chain complex of `V` into the product complex. -/
def smoothMVInr : smoothChainComplex I V ⟶ smoothMVMiddleComplex I U V where
  f n := ModuleCat.ofHom (LinearMap.inr ℝ (SmoothChain I U n) (SmoothChain I V n))
  comm' := by
    intro i j hij
    have hi : j + 1 = i := hij
    subst hi
    rw [smoothMVMiddleComplex_d, smoothChainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    refine Prod.ext ?_ rfl
    exact map_zero (smoothBoundary (I := I) (M := U) j)

theorem smoothMVInl_smoothMVFst : smoothMVInl I U V ≫ smoothMVFst I U V = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem smoothMVInr_smoothMVSnd : smoothMVInr I U V ≫ smoothMVSnd I U V = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem smoothMVInl_smoothMVSnd : smoothMVInl I U V ≫ smoothMVSnd I U V = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem smoothMVInr_smoothMVFst : smoothMVInr I U V ≫ smoothMVFst I U V = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

theorem smoothMVFst_smoothMVInl_add_smoothMVSnd_smoothMVInr :
    smoothMVFst I U V ≫ smoothMVInl I U V + smoothMVSnd I U V ≫ smoothMVInr I U V = 𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Prod.ext (add_zero x.1) (zero_add x.2)

/-- The left component of the first map is induced by the intersection inclusion. -/
theorem smoothMVDifferenceHom_fst :
    smoothMVDifferenceHom (I := I) U V ≫ smoothMVFst I U V =
      smoothChainHom (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
        (contMDiff_inclusion inf_le_left) := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl

/-- The right component of the first map is the negative intersection inclusion. -/
theorem smoothMVDifferenceHom_snd :
    smoothMVDifferenceHom (I := I) U V ≫ smoothMVSnd I U V =
      -smoothChainHom (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
        (contMDiff_inclusion inf_le_right) := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  rfl

/-- The left summand of the second map is the ambient inclusion. -/
theorem smoothMVInl_sumTotal :
    smoothMVInl I U V ≫ smoothMVSumTotal U V =
      smoothChainHom (Subtype.val : U → M) contMDiff_subtype_val := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  change smoothChainMap (Subtype.val : U → M) contMDiff_subtype_val k c +
    smoothChainMap (Subtype.val : V → M) contMDiff_subtype_val k 0 = _
  rw [map_zero, add_zero]
  rfl

/-- The right summand of the second map is the ambient inclusion. -/
theorem smoothMVInr_sumTotal :
    smoothMVInr I U V ≫ smoothMVSumTotal U V =
      smoothChainHom (Subtype.val : V → M) contMDiff_subtype_val := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  change smoothChainMap (Subtype.val : U → M) contMDiff_subtype_val k 0 +
    smoothChainMap (Subtype.val : V → M) contMDiff_subtype_val k c = _
  rw [map_zero, zero_add]
  rfl

end IndexTheory.DeRham
