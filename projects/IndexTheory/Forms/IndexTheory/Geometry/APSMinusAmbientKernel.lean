import IndexTheory.Geometry.APSInteriorExtension
import IndexTheory.Geometry.SignatureExtensionProjection
import IndexTheory.Geometry.APSExtensionBoundary
import IndexTheory.Geometry.APSHarmonicDomain
import IndexTheory.Geometry.ProductNeckDenseInterior

/-! # Actual ambient APS representatives of interior harmonic solutions -/
noncomputable section
open Classical Set Bundle Manifold DifferentialGeometry TopologicalSpace Filter
open scoped Manifold ContDiff Topology BoundedContinuousFunction
namespace IndexTheory
open Collar SpectralEta
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
  (W : Whitney.Data (EuclideanSpace ℝ (Fin 4)) M)
  (K : Set M) [CompactSpace K]
  (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (Y × ℝ) M ∞)
  {ε : ℝ} (hε : 0 < ε) (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
  (hside : ∀ y t, t ∈ Ioo (-ε) ε → (c (y,t) ∈ K ↔ t ≤ 0))
  (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
  (χ : C^∞⟮((𝓡 3).prod 𝓘(ℝ)), Y × ℝ; 𝓘(ℝ), ℝ⟯)
  (hχ : tsupport χ ⊆ c.source)
  {V : Set (Y × ℝ)} (hc : IsometricNeckOn c h oY g o V) (hχV : tsupport χ ⊆ V)
  {B : Set (Y × ℝ)} (hB : IsOpen B) (hboundary : ∀ y, (y,0) ∈ B)
  (hχB : ∀ p ∈ B, χ p = 1)
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N]
  [IsManifold (𝓡 4) ∞ N]
local notation "FormsN" => DifferentialForm (𝓡 4) N 0 × DifferentialForm (𝓡 4) N 1 ×
  DifferentialForm (𝓡 4) N 2 × DifferentialForm (𝓡 4) N 3 × DifferentialForm (𝓡 4) N 4
variable (gN : SmoothRiemannianMetric (𝓡 4) N) (oN : ManifoldOrientation (𝓡 4) N 4)
  (F : N ≃ₘ⟮𝓡 4,𝓡 4⟯ (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : Opens M))
  (hFi : ∀ x v w, (g.restrictOpen (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : Opens M)).inner (F x)
    (mfderiv (𝓡 4) (𝓡 4) F x v) (mfderiv (𝓡 4) (𝓡 4) F x w) = gN.inner x v w)
  (hFo : ∀ x, Orientation.map (Fin 4)
    ((F.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
    (oN.orientation x) = (o.restrictOpen (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : Opens M)).orientation (F x))
  {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold (𝓡 4) ∞ U]
  {ĝ : SmoothRiemannianMetric (𝓡 4) U} {oU : ManifoldOrientation (𝓡 4) U 4}
  {E : CylindricalEnd U Y ĝ oU h oY} (S : IsoElongation E gN oN)
  (hSε : S.ε = ε) (hSc : ∀ q ∈ univ ×ˢ Ioo (-ε) 0, (F (S.c q) : M) = c q)

local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4

include WY W hε hsrc hside hfr hc hχV hB hboundary hχB hFi hFo hSε hSc in
/-- Every negative APS-harmonic interior solution has a smooth ambient representative in the
actual squared APS domain; both Dirac derivatives vanish on the whole compact domain. -/
theorem IsoElongation.exists_ambientAPSMinus_of_solution
    (f : FormsN) (hf : f ∈ (signatureComplex4 gN oN).minus)
    (hDf : (signatureComplex4 gN oN).dirac f = 0) (hAPS : S.APSMinus f) :
    ∃ γ : FormsM, γ ∈ (signatureComplex4 g o).minus ∧
      γ ∈ apsSquaredDomain h oY c χ hχ (Iio 0) ∧
      TupleVanishesOn ((signatureComplex4 g o).dirac γ) K ∧
      TupleVanishesOn ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac γ)) K ∧
      pullbackT (fun x : N => (F x : M)) (contMDiff_subtype_val.comp F.contMDiff) γ = f := by
  let Ω : Opens M := ⟨_root_.interior K,isOpen_interior⟩
  let α := (pullbackTLinearEquiv F).symm f
  have hα : pullbackT F F.contMDiff α = f := (pullbackTLinearEquiv F).apply_symm_apply f
  have hαm : α ∈ (signatureComplex4 (g.restrictOpen Ω) (o.restrictOpen Ω)).minus := by
    rw [StarComplex4.Data.mem_minus]
    apply (pullbackTLinearEquiv F).injective
    change pullbackT F F.contMDiff ((signatureComplex4 (g.restrictOpen Ω) (o.restrictOpen Ω)).tau α) = _
    rw [← tau_pullbackT gN (g.restrictOpen Ω) oN (o.restrictOpen Ω) F F.isLocalDiffeomorph hFi hFo,
      hα,(signatureComplex4 gN oN).mem_minus.mp hf]
    exact (congrArg Neg.neg hα).symm.trans (map_neg (pullbackTLinearEquiv F) α).symm
  have hαD : (signatureComplex4 (g.restrictOpen Ω) (o.restrictOpen Ω)).dirac α = 0 := by
    apply (pullbackTLinearEquiv F).injective
    change pullbackT F F.contMDiff ((signatureComplex4 (g.restrictOpen Ω) (o.restrictOpen Ω)).dirac α) = _
    rw [← dirac_pullbackT gN (g.restrictOpen Ω) oN (o.restrictOpen Ω) F F.isLocalDiffeomorph hFi hFo,hα,hDf]
    exact (map_zero (pullbackTLinearEquiv F)).symm
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have hfront := frontier_productNeckDomain c hε hsrc hK.isClosed hside hfr
  have hdense := closure_interior_productNeckDomain c hε hsrc hK.isClosed hside hfr
  have hDirac : S.DiracZeroOn f := by
    intro x
    rw [hDf]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨γ,hγ⟩ := S.exists_ambientExtension_of_apsMinus c K F
    (fun q hq => hSc q (by simpa only [hSε] using hq)) hK
    (by simpa only [hSε] using hsrc) (by simpa only [hSε] using hside) hfront f hf hDirac hAPS
  have hγa : pullbackT (Subtype.val : Ω → M) contMDiff_subtype_val γ = α := by
    apply (pullbackTLinearEquiv F).injective
    exact hγ.trans hα.symm
  obtain ⟨δ,hδm,hδa,hδD,hδD2⟩ := exists_minusExtension_of_restriction g o hdense α hαm hαD γ hγa
  have hδf : pullbackT F F.contMDiff (pullbackT (Subtype.val : Ω → M) contMDiff_subtype_val δ) = f := by
    rw [hδa]
    exact hα
  let φ : N → M := fun x => F x
  have hφ : ContMDiff (𝓡 4) (𝓡 4) ∞ φ := contMDiff_subtype_val.comp F.contMDiff
  have he : pullbackT φ hφ δ = f := by
    change (DifferentialForm.pullback φ hφ δ.1,DifferentialForm.pullback φ hφ δ.2.1,
      DifferentialForm.pullback φ hφ δ.2.2.1,DifferentialForm.pullback φ hφ δ.2.2.2.1,
      DifferentialForm.pullback φ hφ δ.2.2.2.2) = f
    simpa only [pullbackT,← DifferentialForm.pullback_comp,φ,Function.comp_def] using hδf
  refine ⟨δ,hδm,?_,hδD,hδD2,he⟩
  apply mem_apsSquaredDomain_of_dirac_boundary_zero g o h oY c χ hχ hc hχV hB hboundary hχB
  · rintro x ⟨y,rfl⟩
    exact hδD _ ((hside y 0 (by constructor <;> linarith)).mpr le_rfl)
  · intro ξ lam hξ hlam
    apply S.pair4_eq_zero_of_lifted_modes WY W φ hφ c
      (fun y t ht => hsrc ⟨mem_univ _,by constructor <;> linarith [S.ε_pos,ht.1,ht.2]⟩)
      (fun y t ht => (hside y t (by constructor <;> linarith [S.ε_pos,ht.1,ht.2])).mpr ht.2)
      (fun q hq => hSc q (by simpa only [hSε] using hq)) χ hχ
      (fun y => hχB _ (hboundary y)) (Iio 0) δ ?_ hξ hlam
    intro i hi
    rw [he]
    exact hAPS i hi

end IndexTheory
end
