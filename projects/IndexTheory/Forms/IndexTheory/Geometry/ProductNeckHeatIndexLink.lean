import IndexTheory.Geometry.ProductNeckHeatIndex
import IndexTheory.Geometry.CompactDomainInteriorGeometry
import IndexTheory.Geometry.ProductNeckLinkKSide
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
private abbrev indexLinkTangentContinuity :=
  IsContinuousRiemannianBundle Euclidean4 (fun x : M => TangentSpace (𝓡 4) x)
variable [indexLinkTangentContinuity (M := M)]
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

local notation "Hs" => productNeckHeatSide W g o h oY c χ hχ K WY hEnorm hε hsrc hside hfr hc hχV hχU
local notation "Hs'" => productNeckHeatSide W g o.opposite h oY.opposite c χ hχ K WY hEnorm hε hsrc hside hfr hc.opposite hχV hχU
open DeRham IndexTheory.Topology DifferentialGeometry.Topology
attribute [local instance] DeRham.interiorOpens_sigmaCompactSig

/-- Both orientations of the actual product-neck heat construction have the geometric APS
index, for every cylindrical end supplied by the canonical elongation construction. -/
theorem productNeckHeatSide_index_link
    (C : SmoothBoundaryAtlas (𝓡 4) 4 K)
    (hC : ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ range (fun z : Y => c (z,0)))
    {τ : ℝ} (hτ : τ ∈ Ioo 0 (1/8)) (hτT : τ ∈ Ioo 0 (Hs).T)
    (hτT' : τ ∈ Ioo 0 (Hs').T) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ := interiorOpensChartedSpace (n := 3) (M := K)
    let _ : IsManifold (𝓡 4) ∞ (interiorOpens (n := 3) (M := K)) :=
      DifferentialGeometry.Manifold.interiorIsManifold (𝓡∂ 4) ∞
    ∀ (ĝ : SmoothRiemannianMetric (𝓡 4) (interiorOpens (n := 3) (M := K)))
      (E : CylindricalEnd (interiorOpens (n := 3) (M := K)) Y ĝ
        (interiorOrientation (C.orientation o)) h oY),
      (∀ p, (E.toFun p).val.val = c (p.1,neckReparam ε p.2)) →
      (∀ x, x ∉ E.toFun '' {p | ε/8 ≤ p.2} → ∀ v w, ĝ.inner x v w =
        g.inner x.val.val
          (mfderiv (𝓡 4) (𝓡 4) (fun y : interiorOpens (n := 3) (M := K) => y.val.val) x v)
          (mfderiv (𝓡 4) (𝓡 4) (fun y : interiorOpens (n := 3) (M := K) => y.val.val) x w)) →
      WeakHarmonicTwoFormsSmooth ĝ (interiorOrientation (C.orientation o)) ∧
      WeakHarmonicTwoFormsSmooth ĝ (interiorOrientation (C.orientation o).opposite) ∧
      (Hs).indHeatAt hτT = E.apsIndexEnd ∧
      (Hs').indHeatAt hτT' =
        (E.reverse (interiorOrientation (C.orientation o).opposite) (fun _ => rfl)).apsIndexEnd := by
  intro _ _ _ _ ĝ E hE hagree
  have hK : IsClosed K := (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  have hzero : ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ frontier K := by
    simpa only [frontier_productNeckDomain c hε hsrc hK hside hfr] using hC
  obtain ⟨g₀,hg₀,hS⟩ := exists_idElongation_lifting_neck c hε hsrc hK hside hfr C hC
    g o h oY (fun z t ht => hc.orient (z,t) (hsrc ⟨mem_univ _,ht.1,ht.2.trans hε⟩) ⟨mem_univ _,ht.1,ht.2.trans hε⟩) hc.iso
  obtain ⟨S,hSε,hSc⟩ := hS ĝ E hE hagree
  let F := interiorToAmbientDiffeomorph C hzero
  have hFi := interiorToAmbientDiffeomorph_inner C hzero g g₀ hg₀
  have hFo := interiorToAmbientDiffeomorph_orientation C hzero o
  have hFo' (x : interiorOpens (n := 3) (M := K)) :
      Orientation.map (Fin 4)
        ((F.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        ((interiorOrientation (C.orientation o).opposite).orientation x) =
          (o.opposite.restrictOpen (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : TopologicalSpace.Opens M)).orientation (F x) := by
    change Orientation.map (Fin 4)
      ((F.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
      (-((interiorOrientation (C.orientation o)).orientation x)) =
        -((o.restrictOpen (TopologicalSpace.Opens.mk (_root_.interior K) isOpen_interior : TopologicalSpace.Opens M)).orientation (F x))
    rw [Orientation.map_neg,hFo]
  let S' := S.reverseOf (interiorOrientation (C.orientation o).opposite) (fun _ => rfl)
  refine ⟨EllReg.weakHarmonicTwoFormsSmooth_ellreg ĝ _,
    EllReg.weakHarmonicTwoFormsSmooth_ellreg ĝ _,?_,?_⟩
  · exact productNeckHeatSide_indHeat_eq_apsIndexEnd W g o h oY c χ hχ K WY hEnorm
      hε hsrc hside hfr hc hχV hχU g₀ (interiorOrientation (C.orientation o)) F hFi hFo S hSε hSc hτ hτT
  · exact productNeckHeatSide_indHeat_eq_apsIndexEnd W g o.opposite h oY.opposite c χ hχ K WY hEnorm
      hε hsrc hside hfr hc.opposite hχV hχU g₀ (interiorOrientation (C.orientation o).opposite)
      F hFi hFo' S' hSε hSc hτ hτT'

end IndexTheory.A4Geom
end
