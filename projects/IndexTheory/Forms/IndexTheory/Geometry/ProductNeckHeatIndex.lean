import IndexTheory.Geometry.ProductNeckHeatSide
import IndexTheory.Geometry.APSHeatKernelDimensions

/-! # Geometric APS index of the actual product-neck heat side -/
noncomputable section
open Set Filter Topology MeasureTheory Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BoundedContinuousFunction
namespace IndexTheory.A4Geom
open Collar
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
  [T2Space (TangentBundle (𝓡 4) M)]
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold (𝓡 4) M] [CompleteSpace M]
private abbrev indexTangentContinuity :=
  IsContinuousRiemannianBundle Euclidean4 (fun x : M => TangentSpace (𝓡 4) x)
variable [indexTangentContinuity (M := M)]
attribute [local instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (W : Whitney.Data Euclidean4 M) (g : SmoothRiemannianMetric (𝓡 4) M)
  (o : ManifoldOrientation (𝓡 4) M 4)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) (Y × ℝ) M ∞)
  (χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯) (hχ : tsupport χ ⊆ c.source)
  (K : Set M) [CompactSpace K]
private local instance : TopologicalSpace.MetrizableSpace M :=
  Manifold.metrizableSpace (𝓡 4) M
private local instance : SecondCountableTopology M :=
  ChartedSpace.secondCountable_of_sigmaCompact Euclidean4 M
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "volM" => riemannianVolumeMeasure (I := 𝓡 4) (M := M) g


private local instance : IsFiniteMeasure (Measure.comap (Subtype.val : K → M) volM) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  let := IsFiniteMeasureOnCompacts.comap' volM
    (continuous_subtype_val : Continuous (Subtype.val : K → M))
    (MeasurableEmbedding.subtype_coe hK.isClosed.measurableSet)
  infer_instance

variable (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
  (hEnorm : IsMetricNorm g) {ε : ℝ} (hε : 0 < ε)
  (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
  (hside : ∀ y t, t ∈ Ioo (-ε) ε → (c (y,t) ∈ K ↔ t ≤ 0))
  (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
  (hc : IsometricNeckOn c h oY g o (univ ×ˢ Ioo (-ε) ε))
  (hχV : tsupport χ ⊆ univ ×ˢ Ioo (-ε) ε)
  (hχU : ∀ p ∈ univ ×ˢ Ioo (-(ε/4)) (ε/4), χ p = 1)
variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N]
  [IsManifold (𝓡 4) ∞ N]
local notation "FormsN" => DifferentialForm (𝓡 4) N 0 × DifferentialForm (𝓡 4) N 1 ×
  DifferentialForm (𝓡 4) N 2 × DifferentialForm (𝓡 4) N 3 × DifferentialForm (𝓡 4) N 4
variable (gN : SmoothRiemannianMetric (𝓡 4) N) (oN : ManifoldOrientation (𝓡 4) N 4)
  (F : N ≃ₘ⟮𝓡 4,𝓡 4⟯ (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : TopologicalSpace.Opens M))
  (hFi : ∀ x v w, (g.restrictOpen (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : TopologicalSpace.Opens M)).inner (F x)
    (mfderiv (𝓡 4) (𝓡 4) F x v) (mfderiv (𝓡 4) (𝓡 4) F x w) = gN.inner x v w)
  (hFo : ∀ x, Orientation.map (Fin 4)
    ((F.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
    (oN.orientation x) = (o.restrictOpen (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : TopologicalSpace.Opens M)).orientation (F x))
  {ĝ : SmoothRiemannianMetric (𝓡 4) N}
  {E : CylindricalEnd N Y ĝ oN h oY} (S : IdElongation E gN)
  (hSε : S.ε = ε) (hSc : ∀ q ∈ univ ×ˢ Ioo (-ε) 0, (F (S.c q) : M) = c q)


local notation "Hs" => productNeckHeatSide W g o h oY c χ hχ K WY hEnorm hε hsrc hside hfr hc hχV hχU

include hFi hFo hSε hSc in
/-- The heat index of the constructed product-neck signature heat side is the actual geometric
APS index on the same elongated interior. -/
theorem productNeckHeatSide_indHeat_eq_apsIndexEnd
    {τ : ℝ} (hτ : τ ∈ Ioo 0 (1/8)) (hτT : τ ∈ Ioo 0 (Hs).T) :
    let _ : T2Space N := F.toHomeomorph.symm.t2Space
    let _ : SigmaCompactSpace N := by
      let Ω : TopologicalSpace.Opens M := ⟨_root_.interior K,isOpen_interior⟩
      let := DeRham.sigmaCompactSpace_opens (𝓡 4) Ω
      exact F.toHomeomorph.isClosedEmbedding.sigmaCompactSpace
    (Hs).indHeatAt hτT = E.apsIndexEnd := by
  intro _ _
  exact S.indHeat_eq_apsIndexEnd WY W K g o h oY c hε hsrc hside hfr χ hχ
    hc hχV (isOpen_univ.prod isOpen_Ioo)
    (fun y => ⟨mem_univ y,by constructor <;> linarith⟩) hχU
    gN oN F hFi hFo hSε hSc (Hs).H₁ (Hs).D₁ (Hs).H₂ (Hs).D₂
    (by change τ ∈ Ioo 0 ((1/4)/2); convert hτ using 1; norm_num) hτT

end IndexTheory.A4Geom
end
