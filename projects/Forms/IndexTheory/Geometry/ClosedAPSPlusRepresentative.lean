import IndexTheory.Geometry.ClosedAPSPositiveKernel
import IndexTheory.Geometry.APSPlusAmbientKernel
import IndexTheory.Geometry.SignatureLiftRepresentative

/-! # Geometric APS solutions from the actual closed graph -/
noncomputable section
open Classical Set Bundle Manifold DifferentialGeometry TopologicalSpace Filter
open scoped Manifold ContDiff Topology BoundedContinuousFunction
namespace IndexTheory.Collar
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M]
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

include WY hε hsrc hside hfr hc hχV hB hboundary hχB hFi hFo hSε hSc in
/-- The zero part of the closed positive APS graph has actual smooth ambient APS
representatives, with no loss of the original continuous section at the boundary. -/
theorem exists_apsPlusRepresentative_of_mem_closedGraph
    (u : K →ᵇ Whitney.FormFibre4 W.n)
    (hu : (u,0) ∈ (apsPlusCore W K g o h oY c χ hχ).topologicalClosure) :
    ∃ γ : FormsM, γ ∈ (signatureComplex4 g o).plus ∧
      γ ∈ apsSquaredDomain h oY c χ hχ (Ici 0) ∧
      TupleVanishesOn ((signatureComplex4 g o).dirac γ) K ∧
      TupleVanishesOn ((signatureComplex4 g o).dirac ((signatureComplex4 g o).dirac γ)) K ∧
      W.formRestriction4 K γ = u := by
  obtain ⟨f,hfm,hfD,hfAPS,hfval⟩ := exists_apsPlusSolution_of_mem_closedGraph
    WY W K g o h oY c hε hsrc hside hfr χ hχ hc hχV hB hboundary hχB
    gN oN F hFi hFo S hSε hSc u hu
  obtain ⟨γ,hγm,hγAPS,hγD,hγD2,hγf⟩ := S.exists_ambientAPSPlus_of_solution
    WY W K g o h oY c hε hsrc hside hfr χ hχ hc hχV hB hboundary hχB
    gN oN F hFi hFo hSε hSc f hfm hfD hfAPS
  refine ⟨γ,hγm,hγAPS,hγD,hγD2,?_⟩
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  apply formRestriction4_eq_of_lifted_reconstruction W K g o
    ((signatureComplex4 g o).plus ⊓ apsSquaredDomain h oY c χ hχ (Ici 0)) hu
    (by rw [closure_interior_productNeckDomain c hε hsrc hK.isClosed hside hfr])
    F f hfval γ hγf

end IndexTheory.Collar
end
