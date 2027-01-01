import IndexTheory.Residue.SmoothDomainMorseResidues
import IndexTheory.Geometry.CompactFieldLocalization
import IndexTheory.Geometry.PuncturedInnerField
import IndexTheory.Geometry.EulerIntegral4
import DifferentialGeometry.Geometry.Metric.Sphere.Round.Metric

/-! # Four-dimensional Chern–Gauss–Bonnet for compact smooth domains -/
noncomputable section
open Bundle Manifold Set Metric Module
open scoped Manifold ContDiff Topology BigOperators
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace IndexTheory
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S3" => sphere (0 : E4) 1
private local instance : Fact (finrank ℝ E4 = 3+1) := ⟨by simp⟩
variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {K : Set M}

/-- Chern–Gauss–Bonnet for the actual Levi–Civita Euler and angular forms on a
compact smooth four-dimensional domain. The Euler characteristic is independently
defined by rational singular homology, whose finiteness is also proved. -/
theorem chernGaussBonnet_compact_domain
    (C : Topology.SmoothBoundaryAtlas (𝓡 4) 4 K) (hK : IsCompact K)
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    Homology.finiteHomologyType ℚ (TopCat.of K) ∧
      (Homology.eulerChar ℚ (TopCat.of K) : ℝ) =
      integralTopFormOn g o (EulerForm.four g o) K +
      integralTopForm (inducedMetric (C.inducedMetric g))
        (boundaryOrientation (C.inducedMetric g) (C.orientation o))
        (DifferentialForm.pullback (C.outwardUnitNormalMap g)
          (C.outwardUnitNormalMap g).contMDiff (AngularForm.four g o)) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  dsimp only
  classical
  let σ : SmoothRiemannianMetric (𝓡 3) S3 := Geometry.roundMetric
  obtain ⟨f,V,hgrad,hV,hout,hfinite,Z,hZ,hi,c,hcenter,hbuffer,hagree,hdisj,hpos,q,hq,hZne,hres,hhom,hχ⟩ :=
    C.exists_outward_gradient_residue_ballCharts hK g o σ
  refine ⟨hhom,?_⟩
  have hinside (a : hfinite.toFinset) :
      (c a).chart '' closedBall (0 : E4) 1 ⊆ interior K :=
    (image_mono (closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2))).trans (hbuffer a)
  let P := K \ ⋃ a : hfinite.toFinset, (c a).chart '' ball (0 : E4) 1
  let D := C.punctureBalls c hdisj hinside
  let _ := D.toChartedSpace
  let _ := D.isManifold
  let _ : CompactSpace P := isCompact_iff_compactSpace.mp
    (Topology.SmoothBoundaryAtlas.isCompact_punctureBalls hK c)
  have hne (x : P) : V ⟨x.val,x.property.1⟩ ≠ 0 := by
    intro hx
    let a : hfinite.toFinset := ⟨⟨x.val,x.property.1⟩,hfinite.mem_toFinset.mpr hx⟩
    apply x.property.2
    exact mem_iUnion.mpr ⟨a,⟨0,mem_ball_self (by norm_num),hcenter a⟩⟩
  let u := C.normalizedSubdomainField D sdiff_subset g V hV hne
  let β := DifferentialForm.pullback (u ∘ boundaryInclusion (𝓡∂ 4) P)
    (u.contMDiff.comp boundaryInclusion_contMDiff) (AngularForm.four g o)
  have hlocal := AngularForm.integral_euler_add_normal_eq_sum_field_residues
    C hK g o c hdisj hinside
    (fun a z => hpos a z.val ((c a).sphere_subset_source z.property)) σ V hV hout hne
  have hsum : (∑ a : hfinite.toFinset,
      (integralTopForm σ (sphereOrientation 3 (by decide))
        (DifferentialForm.pullback (C.puncturedInnerBoundaryDiffeomorph hK.isClosed c hdisj hinside a)
          (C.puncturedInnerBoundaryDiffeomorph hK.isClosed c hdisj hinside a).contMDiff
          (DifferentialForm.pullback Subtype.val _root_.contMDiff_subtype_val β)) +
      integralTopFormOn g o (EulerForm.four g o) ((c a).chart '' closedBall (0 : E4) 1))) =
      (Homology.eulerChar ℚ (TopCat.of K) : ℝ) := by
    calc
      _ = ∑ a : hfinite.toFinset, (VectorField.index (𝓡 4) (Z a) a.val.val (hi a) : ℝ) := by
        apply Finset.sum_congr rfl
        intro a _
        let F := C.puncturedInnerBoundaryDiffeomorph hK.isClosed c hdisj hinside a
        let s : C^∞⟮𝓡 3, S3; 𝓡∂ 4, P⟯ :=
          ⟨fun z => (F z).val.val,
            boundaryInclusion_contMDiff.comp (_root_.contMDiff_subtype_val.comp F.contMDiff)⟩
        let q' : C^∞⟮𝓡 3, S3; 𝓡 4, M⟯ :=
          ⟨fun z => (s z).val,D.contMDiff_subtype_val.comp s.contMDiff⟩
        have hqq : q' = q a := by
          apply ContMDiffMap.ext
          intro z
          exact (hq a z).symm
        have heq (z : S3) :
            mfderiv (𝓡∂ 4) (𝓡 4) (Subtype.val : K → M)
              ⟨(s z).val,(s z).property.1⟩ (V ⟨(s z).val,(s z).property.1⟩) = Z a (q' z) := by
          apply (hagree a (q' z) ?_ (s z).property.1).symm
          exact ⟨z.val,closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2)
            (sphere_subset_closedBall z.property),rfl⟩
        obtain ⟨hne',hnorm⟩ := C.normalizedSubdomainField_inner_eq_ambient hK.isClosed g c hdisj hinside
          a V hV hne (Z a) (hZ a) heq
        have hmap : u.comp s = normalizeAlong g (q a) (fun z => Z a (q a z))
            ((hZ a).comp (q a).contMDiff) (hZne a) := by
          change u.comp s = normalizeAlong g q' (fun z => Z a (q' z))
            ((hZ a).comp q'.contMDiff) hne' at hnorm
          refine hnorm.trans ?_
          apply ContMDiffMap.ext
          intro z
          apply Subtype.ext
          change (⟨q' z,(Real.sqrt (g.inner (q' z) (Z a (q' z)) (Z a (q' z))))⁻¹ • Z a (q' z)⟩ :
            TangentBundle (𝓡 4) M) =
              ⟨q a z,(Real.sqrt (g.inner (q a z) (Z a (q a z)) (Z a (q a z))))⁻¹ • Z a (q a z)⟩
          rw [DFunLike.congr_fun hqq z]
        have hform : DifferentialForm.pullback F F.contMDiff
            (DifferentialForm.pullback Subtype.val _root_.contMDiff_subtype_val β) =
            DifferentialForm.pullback
              (normalizeAlong g (q a) (fun z => Z a (q a z))
                ((hZ a).comp (q a).contMDiff) (hZne a))
              (normalizeAlong g (q a) (fun z => Z a (q a z))
                ((hZ a).comp (q a).contMDiff) (hZne a)).contMDiff (AngularForm.four g o) := by
          dsimp only [β]
          rw [← DifferentialForm.pullback_comp,← DifferentialForm.pullback_comp]
          change DifferentialForm.pullback (u.comp s) (u.comp s).contMDiff (AngularForm.four g o) = _
          rw [hmap]
        rw [hform]
        exact hres a
      _ = _ := by exact_mod_cast hχ
  exact (hlocal.trans hsum).symm

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The four-dimensional compact-domain formula in canonical full-tensor
curvature coordinates, with coefficient `1 / (32 * π²)` and the outward-normal
angular boundary integral. -/
theorem chernGaussBonnet_compact_domain_curvature
    (C : Topology.SmoothBoundaryAtlas (𝓡 4) 4 K) (hK : IsCompact K)
    (g : SmoothRiemannianMetric (𝓡 4) M) (o : ManifoldOrientation (𝓡 4) M 4) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    Homology.finiteHomologyType ℚ (TopCat.of K) ∧
      (Homology.eulerChar ℚ (TopCat.of K) : ℝ) =
      (∫ x in K, riemannNormSq g x - 4 * ricciNormSq g x + metricScalarAt g x ^ 2
        ∂riemannianVolumeMeasure (I := 𝓡 4) (M := M) g) / (32 * Real.pi ^ 2) +
      integralTopForm (inducedMetric (C.inducedMetric g))
        (boundaryOrientation (C.inducedMetric g) (C.orientation o))
        (DifferentialForm.pullback (C.outwardUnitNormalMap g)
          (C.outwardUnitNormalMap g).contMDiff (AngularForm.four g o)) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  dsimp only
  have h := chernGaussBonnet_compact_domain C hK g o
  rw [EulerForm.integralTopFormOn_four g o K] at h
  exact h

end IndexTheory
