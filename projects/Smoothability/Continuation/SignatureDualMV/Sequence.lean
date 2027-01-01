import Continuation.SignatureSmoothMayerVietoris.Product
import Continuation.SignatureSmoothDualComplex.SmallRestriction

/-! The cochain Mayer–Vietoris sequence dual to the original smooth chain short complex. -/
noncomputable section
open CategoryTheory TopologicalSpace
open scoped Manifold

namespace IndexTheory.DeRham

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  (U V : Opens M)

/-- The dual of the original two-open sequence, with the real coefficient object. -/
def smoothMVDualShortComplex : ShortComplex (CochainComplex (ModuleCat ℝ) ℕ) :=
  (smoothMVShortComplex (I := I) U V).op.map
    (TauCeti.ChainComplex.linearYonedaFunctor ℝ (ModuleCat.of ℝ ℝ))

/-- The signed intersection inclusion splits in each degree as a real linear map. -/
theorem smoothMVDifference_isSplitMono (k : ℕ) :
    IsSplitMono ((smoothMVShortComplex (I := I) U V).f.f k) := by
  obtain ⟨r, hr⟩ := (smoothMVChainDifference (I := I) U V k).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (smoothMVChainDifference_injective U V k))
  refine IsSplitMono.mk' ⟨ModuleCat.ofHom r, ?_⟩
  exact ModuleCat.hom_ext hr

/-- The dual sequence is short exact for any two opens, including in degree zero. -/
theorem smoothMVDualShortComplex_shortExact : (smoothMVDualShortComplex I U V).ShortExact := by
  let : ∀ k, IsSplitMono ((smoothMVShortComplex (I := I) U V).f.f k) :=
    smoothMVDifference_isSplitMono I U V
  exact TauCeti.ChainComplex.shortExact_map_linearYonedaFunctor ℝ (ModuleCat.of ℝ ℝ)
    (smoothMVShortComplex_shortExact (I := I) U V)

/-- The dual first arrow evaluates a small-chain functional on the sum of the two ambient images. -/
theorem smoothMVDualShortComplex_f_apply (k : ℕ)
    (g : (smoothSmallChainComplex I M (smvFamily U V)).X k ⟶ ModuleCat.of ℝ ℝ)
    (a : SmoothChain I U k) (b : SmoothChain I V k) :
    (((smoothMVDualShortComplex I U V).f.f k g :
      (smoothMVMiddleComplex I U V).X k ⟶ ModuleCat.of ℝ ℝ).hom (a, b)) =
      g.hom (smoothMVChainSum U V k (a, b)) := rfl

/-- The dual second arrow evaluates at the pair of intersection images, right component negated. -/
theorem smoothMVDualShortComplex_g_apply (k : ℕ)
    (g : (smoothMVMiddleComplex I U V).X k ⟶ ModuleCat.of ℝ ℝ)
    (z : SmoothChain I (U ⊓ V : Opens M) k) :
    (((smoothMVDualShortComplex I U V).g.f k g :
      (smoothChainComplex I (U ⊓ V : Opens M)).X k ⟶ ModuleCat.of ℝ ℝ).hom z) =
      g.hom (smoothChainMap (Opens.inclusion (inf_le_left : U ⊓ V ≤ U))
          (contMDiff_inclusion inf_le_left) k z,
        -smoothChainMap (Opens.inclusion (inf_le_right : U ⊓ V ≤ V))
          (contMDiff_inclusion inf_le_right) k z) := rfl

end IndexTheory.DeRham
