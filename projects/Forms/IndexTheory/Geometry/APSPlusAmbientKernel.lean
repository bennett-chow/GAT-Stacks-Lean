import IndexTheory.Geometry.APSMinusAmbientKernel
import IndexTheory.Geometry.CollarOrientationFlip
import IndexTheory.Geometry.CollarAdjointProfile

/-! # Ambient positive APS representatives with the zero mode excluded -/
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
  {E : CylindricalEnd U Y ĝ oU h oY.opposite} (S : IsoElongation E gN oN.opposite)
  (hSε : S.ε = ε) (hSc : ∀ q ∈ univ ×ˢ Ioo (-ε) 0, (F (S.c q) : M) = c q)

local notation "FormsM" => DifferentialForm (𝓡 4) M 0 × DifferentialForm (𝓡 4) M 1 ×
  DifferentialForm (𝓡 4) M 2 × DifferentialForm (𝓡 4) M 3 × DifferentialForm (𝓡 4) M 4

include WY W hε hsrc hside hfr hχ hc hχV hB hboundary hχB hFi hFo hSε hSc in
private theorem exists_ambientPlusHarmonicExtension
    (f : FormsN) (hf : f ∈ (signatureComplex4 gN oN).plus)
    (hDf : (signatureComplex4 gN oN).dirac f = 0) (hAPS : S.APSMinus f) :
    ∃ γ : FormsM, γ ∈ (signatureComplex4 g o).plus ∧
      TupleVanishesOn ((signatureComplex4 g o).dirac γ) K ∧
      TupleVanishesOn ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac γ)) K ∧
      pullbackT (fun x : N => (F x : M)) (contMDiff_subtype_val.comp F.contMDiff) γ = f := by
  let Ω : Opens M := ⟨_root_.interior K,isOpen_interior⟩
  have hFo' (x : N) : Orientation.map (Fin 4)
      ((F.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
      (oN.opposite.orientation x) = (o.opposite.restrictOpen Ω).orientation (F x) := by
    change Orientation.map (Fin 4)
      ((F.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
      (-oN.orientation x) = -(o.restrictOpen Ω).orientation (F x)
    rw [Orientation.map_neg,hFo]
  have hfm : f ∈ (signatureComplex4 gN oN.opposite).minus := by
    rw [signatureComplex4_minus_opposite]
    exact hf
  have hDf' : (signatureComplex4 gN oN.opposite).dirac f = 0 := by
    rw [signatureComplex4_dirac_opposite]
    exact hDf
  obtain ⟨γ,hγm,_,hγD,hγD2,hγf⟩ := S.exists_ambientAPSMinus_of_solution
    WY W K g o.opposite h oY.opposite c hε hsrc hside hfr χ hχ
    hc.opposite hχV hB hboundary hχB gN oN.opposite F hFi hFo' hSε hSc
    f hfm hDf' hAPS
  rw [signatureComplex4_minus_opposite] at hγm
  simp only [signatureComplex4_dirac_opposite] at hγD hγD2
  exact ⟨γ,hγm,hγD,hγD2,hγf⟩

include WY W hε hsrc hside hfr hc hχV hB hboundary hχB hFi hFo hSε hSc in
/-- A positive harmonic interior tuple satisfying the full reversed nonpositive cut has an
ambient representative in the original positive squared APS domain. -/
theorem IsoElongation.exists_ambientAPSPlus_of_solution
    (f : FormsN) (hf : f ∈ (signatureComplex4 gN oN).plus)
    (hDf : (signatureComplex4 gN oN).dirac f = 0)
    (hmode : ∀ i : evenSigIdx h oY.opposite, evenSigEigenvalue h oY.opposite i ≤ 0 →
      Tendsto (S.nE f i) (𝓝[<] 0) (𝓝 0) ∧ Tendsto (S.nO f i) (𝓝[<] 0) (𝓝 0)) :
    ∃ γ : FormsM, γ ∈ (signatureComplex4 g o).plus ∧
      γ ∈ apsSquaredDomain h oY c χ hχ (Ici 0) ∧
      TupleVanishesOn ((signatureComplex4 g o).dirac γ) K ∧
      TupleVanishesOn ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac γ)) K ∧
      pullbackT (fun x : N => (F x : M)) (contMDiff_subtype_val.comp F.contMDiff) γ = f := by
  obtain ⟨γ,hγm,hγD,hγD2,hγf⟩ := exists_ambientPlusHarmonicExtension
    WY W K g o h oY c hε hsrc hside hfr χ hχ hc hχV hB hboundary hχB
    gN oN F hFi hFo S hSε hSc f hf hDf (fun i hi => hmode i hi.le)
  refine ⟨γ,hγm,?_,hγD,hγD2,hγf⟩
  apply mem_apsSquaredDomain_of_dirac_boundary_zero g o h oY c χ hχ hc hχV hB hboundary hχB
  · rintro x ⟨y,rfl⟩
    exact hγD _ ((hside y 0 (by constructor <;> linarith)).mpr le_rfl)
  · intro ξ lam hξ hlam
    let φ : N → M := fun x => F x
    have hφ : ContMDiff (𝓡 4) (𝓡 4) ∞ φ := contMDiff_subtype_val.comp F.contMDiff
    apply S.pair4_eq_zero_of_lifted_modes WY W φ hφ c
      (fun y t ht => hsrc ⟨mem_univ _,by constructor <;> linarith [S.ε_pos,ht.1,ht.2]⟩)
      (fun y t ht => (hside y t (by constructor <;> linarith [S.ε_pos,ht.1,ht.2])).mpr ht.2)
      (fun q hq => hSc q (by simpa only [hSε] using hq)) χ hχ
      (fun y => hχB _ (hboundary y)) (Iic 0) γ ?_ (isBEigen_opposite h oY hξ)
      (by change -lam ≤ 0; exact neg_nonpos.mpr hlam)
    intro i hi
    rw [hγf]
    exact hmode i hi

end IndexTheory
end
