import IndexTheory.Algebra.ContinuousDeterminant
import IndexTheory.Topology.ChartBallNormalSign
import IndexTheory.Integration.MetricVolumeBasisOrientation
import IndexTheory.Integration.BoundaryVolumeForm
import DifferentialGeometry.Topology.Manifold.SphereOutwardFrameDictionary

/-! # The outward-first orientation of a deleted positive coordinate ball -/
noncomputable section
open Bundle Set Metric Manifold Module Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n+1))) M]
  [IsManifold (𝓡 (n+1)) ∞ M] [T2Space M] {K : Set M}
private local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1) := ⟨by simp⟩

/-- A positively oriented chart sphere, parametrizing an inner boundary by its
actual points, carries the opposite of the domain's outward-first orientation. -/
theorem chartSphereDiffeomorph_preservesOppositeOrientation
    (hn : 1 ≤ n) (C : SmoothBoundaryAtlas (𝓡 (n+1)) (n+1) K)
    (g : SmoothRiemannianMetric (𝓡 (n+1)) M) (o : ManifoldOrientation (𝓡 (n+1)) M (n+1))
    (c : BallChart (n+1) (𝓡 (n+1)) M)
    (hK : K ⊆ (c.chart '' ball (0 : EuclideanSpace ℝ (Fin (n+1))) 1)ᶜ)
    (hpos : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1,
      Orientation.map (Fin (n+1))
        ((c.chart.isLocalDiffeomorphAt (𝓡 (n+1)) (𝓡 (n+1)) ∞
          (c.sphere_subset_source z.property)).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis.orientation = o.orientation (c.chart z.val)) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∀ (V : TopologicalSpace.Opens (BoundaryManifold (𝓡∂ (n+1)) K))
      (F : sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1 ≃ₘ⟮𝓡 n,
        HasSmoothBoundary.boundaryModel (𝓡∂ (n+1))⟯ V),
      (∀ z, (F z).val.val.val = c.chart z.val) →
      F.preservesOrientation (sphereOrientation n hn).opposite
        ((IndexTheory.boundaryOrientation (C.inducedMetric g) (C.orientation o)).restrictOpen V) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let : NeZero n := ⟨by omega⟩
  dsimp only
  intro V F hF z
  let E := EuclideanSpace ℝ (Fin (n+1))
  let S := sphere (0 : E) 1
  let JB := HasSmoothBoundary.boundaryModel (𝓡∂ (n+1))
  let y := (F z).val
  let L : E →L[ℝ] E := mfderiv (𝓡∂ (n+1)) (𝓡 (n+1)) (Subtype.val : K → M) y.val
  let ν : E := L (outwardNormal (C.inducedMetric g) y)
  let P : E ≃L[ℝ] E := (c.chart.isLocalDiffeomorphAt (𝓡 (n+1)) (𝓡 (n+1)) ∞
    (c.sphere_subset_source z.property)).mfderivToContinuousLinearEquiv (by simp)
  have hzt := c.sphere_subset_source z.property
  have hyt : y.val.val ∈ c.chart.target := by rw [show y.val.val = c.chart z.val from hF z]; exact c.chart.map_source' hzt
  let Q : E ≃L[ℝ] E := (c.chart.symm.isLocalDiffeomorphAt (𝓡 (n+1)) (𝓡 (n+1)) ∞ hyt).mfderivToContinuousLinearEquiv (by simp)
  have hPQ (v : E) : P (Q v) = v := by
    have he : (c.chart ∘ c.chart.symm : M → M) =ᶠ[𝓝 y.val.val] id := by
      filter_upwards [c.chart.open_target.mem_nhds hyt] with w hw
      exact c.chart.right_inv' hw
    have hc := mfderiv_comp y.val.val
      (c.chart.mdifferentiableAt (by simp) (c.chart.map_target' hyt))
      (c.chart.symm.mdifferentiableAt (by simp) hyt)
    change mfderiv (𝓡 (n+1)) (𝓡 (n+1)) (c.chart ∘ c.chart.symm) y.val.val = _ at hc
    rw [he.mfderiv_eq,mfderiv_id] at hc
    have hz : c.chart.symm y.val.val = z.val := by rw [show y.val.val = c.chart z.val from hF z]; exact c.chart.left_inv' hzt
    have hv := congrArg (fun A => A v) hc
    change v = (mfderiv (𝓡 (n+1)) (𝓡 (n+1)) c.chart (c.chart.symm y.val.val) : E →L[ℝ] E) (Q v) at hv
    rw [hz] at hv
    exact hv.symm
  let D : TangentSpace (𝓡 n) z →L[ℝ] E := mfderiv (𝓡 n) (𝓡 (n+1)) (Subtype.val : S → E) z
  have hD : Function.Injective D := by
    exact injective_mvfderiv_subtypeVal_sphere z
  have htan (v : TangentSpace (𝓡 n) z) : inner ℝ z.val (D v) = 0 := by
    have hr : D v ∈ (ℝ ∙ z.val)ᗮ := by
      rw [← range_mvfderiv_subtypeVal (n := n) z]
      exact ⟨v,rfl⟩
    exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp hr
  let b := ((sphereOrientation n hn).orientation z).someBasis (by
    simpa only [Fintype.card_fin] using
      ((tangentSpaceCastModel (𝓡 n) z).toLinearEquiv.finrank_eq.trans finrank_euclideanSpace_fin).symm)
  have hb : b.orientation = (sphereOrientation n hn).orientation z := Orientation.someBasis_orientation _ _
  let cb := b.map (F.mfderivToContinuousLinearEquiv (by simp) z).toLinearEquiv
  let cb' : Basis (Fin n) ℝ (TangentSpace JB y) := cb
  have hcoord (v : TangentSpace (𝓡 n) z) :
      Q (L (boundaryInclusionMfderiv y (mfderiv (𝓡 n) JB F z v))) = D v := by
    let A : V → M := fun w => w.val.val.val
    have hAs : ContMDiff JB (𝓡 (n+1)) ∞ A :=
      C.contMDiff_subtype_val.comp (boundaryInclusion_contMDiff.comp _root_.contMDiff_subtype_val)
    have hAder := mfderiv_comp (F z)
      ((C.contMDiff_subtype_val.comp boundaryInclusion_contMDiff).mdifferentiableAt (by simp))
      ((_root_.contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
    rw [mfderiv_subtype_val] at hAder
    change mfderiv JB (𝓡 (n+1)) A (F z) =
      mfderiv JB (𝓡 (n+1)) ((Subtype.val : K → M) ∘ boundaryInclusion (𝓡∂ (n+1)) K) y at hAder
    have hInc := mfderiv_comp y (C.contMDiff_subtype_val.mdifferentiableAt (by simp))
      (boundaryInclusion_contMDiff.mdifferentiableAt (by simp))
    have hmap : (c.chart.symm ∘ (A ∘ F) : S → E) = (Subtype.val : S → E) := by
      funext w
      change c.chart.symm ((F w).val.val.val) = w.val
      rw [hF w]
      exact c.chart.left_inv' (c.sphere_subset_source w.property)
    have hc := mfderiv_comp z (c.chart.symm.mdifferentiableAt (by simp) hyt)
      ((hAs.comp F.contMDiff).mdifferentiableAt (by simp))
    rw [hmap,mfderiv_comp z (hAs.mdifferentiableAt (by simp))
      (F.contMDiff.mdifferentiableAt (by simp)),hAder,hInc] at hc
    exact (congrArg (fun T => T v) hc).symm
  let e := (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis
  let α := (IndexTheory.metricVolumeFormAt g o y.val.val).compContinuousLinearMap P.toContinuousLinearMap
  have hαpos : 0 < α e := by
    apply (IndexTheory.metricVolumeFormAt_apply_basis_pos_iff g o y.val.val (e.map P.toLinearEquiv)).mpr
    erw [Basis.orientation_map]
    let oE : M → Orientation ℝ E (Fin (n+1)) := fun p => o.orientation p
    have hoE : oE (c.chart z.val) = oE y.val.val := congrArg oE (hF z).symm
    exact (hpos z).trans hoE
  have hrad : inner ℝ z.val (Q ν) < 0 :=
    C.chart_radius_outwardNormal_neg_of_subset_compl_ball g c hK y z (hF z)
  have hnormal := IndexTheory.topForm_curryLeft_comp_eq_normal_coefficient
    (by change finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = n+1; exact finrank_euclideanSpace_fin)
    (by change finrank ℝ (EuclideanSpace ℝ (Fin n)) = n; simp)
    e.continuousDet D hD z.val (innerSL ℝ z.val)
    (by change inner ℝ z.val z.val = 1; rw [real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp z.property]; norm_num)
    htan (Q ν)
  have hdet : e.det (Fin.cons (Q ν) (fun i => D (b i))) =
      inner ℝ z.val (Q ν) * sphereOutwardDeterminant n z b := by
    exact congrArg (fun T : TangentSpace (𝓡 n) z [⋀^Fin n]→L[ℝ] ℝ => T b) hnormal
  have hneg : α (Fin.cons (Q ν) (fun i => D (b i))) < 0 := by
    have he := congrArg (fun T : E [⋀^Fin (n+1)]→ₗ[ℝ] ℝ => T (Fin.cons (Q ν) (fun i => D (b i))))
      (α.toAlternatingMap.eq_smul_basis_det e)
    change α (Fin.cons (Q ν) (fun i => D (b i))) = α e * e.det _ at he
    rw [he,hdet]
    exact mul_neg_of_pos_of_neg hαpos (mul_neg_of_neg_of_pos hrad ((sphereOrientation_characterization n hn z b).mp hb))
  have hvol : IndexTheory.metricVolumeFormAt (C.inducedMetric g) (C.orientation o) y.val
      (Fin.cons (outwardNormal (C.inducedMetric g) y) (fun i => boundaryInclusionMfderiv y (cb' i))) < 0 := by
    have he := congrArg (fun T => T (Fin.cons (outwardNormal (C.inducedMetric g) y)
      (fun i => boundaryInclusionMfderiv y (cb' i)))) (C.volumeFormAt_inclusion g o y.val)
    rw [← he]
    change IndexTheory.metricVolumeFormAt g o y.val.val
      (fun i => L ((Fin.cons (outwardNormal (C.inducedMetric g) y)
        (fun j => boundaryInclusionMfderiv y (cb' j)) : Fin (n+1) → E) i)) < 0
    change IndexTheory.metricVolumeFormAt g o y.val.val
      (fun i => P ((Fin.cons (Q ν) (fun j => D (b j)) : Fin (n+1) → E) i)) < 0 at hneg
    convert hneg using 1
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (hPQ ν).symm
    · exact (hPQ _).symm.trans (congrArg P (hcoord (b j)))
  let O := (IndexTheory.boundaryOrientation (C.inducedMetric g) (C.orientation o)).orientation y
  have hO : O = -cb'.orientation := (cb'.orientation_ne_iff_eq_neg O).mp (by
    intro he
    have hp := (IndexTheory.boundaryOrientation_basis_iff (C.inducedMetric g) (C.orientation o) y cb').mp he.symm
    exact (not_lt_of_ge hp.le) hvol)
  change Orientation.map (Fin n) (F.mfderivToContinuousLinearEquiv (by simp) z).toLinearEquiv
    (-((sphereOrientation n hn).orientation z)) = O
  rw [Orientation.map_neg,← hb,← Basis.orientation_map]
  exact hO.symm

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
