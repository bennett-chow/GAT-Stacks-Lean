import IndexTheory.Integration.SmoothDomainMetric
import IndexTheory.Integration.TopFormIntegral
import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.Interior
import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace
import DifferentialGeometry.Analysis.Integration.Measure.Boundary
import DifferentialGeometry.Analysis.Integration.Measure.NullImage
import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross

/-! # Induced domain measure and ambient restriction -/

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Integral.Measure

noncomputable section

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas

variable {n : ℕ} {H M : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {K : Set M} (C : SmoothBoundaryAtlas I (n + 1) K) (hK : IsClosed K)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace K := borel K
private local instance : BorelSpace K := ⟨rfl⟩

include C hK in
/-- A smooth domain boundary has zero ambient Riemannian volume. -/
theorem volume_frontier_eq_zero (g : SmoothRiemannianMetric I M) :
    riemannianVolumeMeasure (I := I) (M := M) g (frontier K) = 0 := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : SigmaCompactSpace K := hK.sigmaCompactSpace
  have hv := riemannianVolumeMeasure_image_boundary_eq_zero g
    (C.contMDiff_subtype_val.mdifferentiable (by simp))
  rw [C.image_boundary_subtype_val hK C.ambientChart_eq_zero_iff_mem_frontier] at hv
  exact hv

/-- Pushing the induced metric measure through the actual inclusion gives the
ambient measure restricted to the same closed domain. -/
theorem map_volume_inducedMetric (g : SmoothRiemannianMetric I M) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : SigmaCompactSpace K := hK.sigmaCompactSpace
    Measure.map (Subtype.val : K → M)
        (riemannianVolumeMeasure (I := 𝓡∂ (n + 1)) (M := K) (C.inducedMetric g)) =
      (riemannianVolumeMeasure (I := I) (M := M) g).restrict K := by
  classical
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : SigmaCompactSpace K := hK.sigmaCompactSpace
  let J := 𝓡∂ (n + 1)
  let μ := riemannianVolumeMeasure (I := J) (M := K) (C.inducedMetric g)
  have hboundary : μ (J.boundary K) = 0 :=
    riemannianVolumeMeasure_boundary_eq_zero (C.inducedMetric g)
  have hae : ∀ᵐ x : K ∂μ, x.val ∈ interior K := by
    rw [ae_iff]
    have he : {x : K | ¬x.val ∈ interior K} = J.boundary K := by
      ext x
      change ¬x.val ∈ interior K ↔ J.IsBoundaryPoint x
      have hi : J.IsInteriorPoint x ↔ x.val ∈ interior K :=
        C.isInteriorPoint_iff_mem_interior C.ambientChart_eq_zero_iff_mem_frontier x
      rw [← hi, ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      exact not_not
    rw [he]
    exact hboundary
  have hrestrict : (riemannianVolumeMeasure (I := I) (M := M) g).restrict (interior K) =
      (riemannianVolumeMeasure (I := I) (M := M) g).restrict K := by
    apply Measure.restrict_congr_set
    have hn := measure_eq_zero_iff_ae_notMem.mp (C.volume_frontier_eq_zero hK g)
    filter_upwards [hn] with x hx
    apply propext
    exact ⟨fun h => interior_subset h, fun h => (mem_interior_iff_notMem_frontier h).mpr hx⟩
  by_cases hne : K.Nonempty
  · let x₀ : K := ⟨hne.choose, hne.choose_spec⟩
    let p := C.interiorPartialDiffeomorph x₀
    let Φ : PartialDiffeomorph I J M K 1 :=
      { toPartialEquiv := p.symm.toPartialEquiv
        open_source := p.symm.open_source
        open_target := p.symm.open_target
        contMDiffOn_toFun := p.symm.contMDiffOn_toFun.of_le (by simp)
        contMDiffOn_invFun := p.symm.contMDiffOn_invFun.of_le (by simp) }
    have hs : Φ.source = interior K := rfl
    have hm : ∀ x ∈ Φ.source, ∀ v w, g.inner x v w =
        (C.inducedMetric g).inner (Φ x) (mfderiv I J Φ x v) (mfderiv I J Φ x w) := by
      intro x hx v w
      have hi := C.contMDiff_subtype_val.mdifferentiableAt
        (x := Φ x) (by simp)
      have hf := (Φ.contMDiffOn_toFun.contMDiffAt
        (Φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
      have heq : (Subtype.val : K → M) ∘ Φ =ᶠ[𝓝 x] id := by
        filter_upwards [Φ.open_source.mem_nhds hx] with y hy
        exact Φ.toPartialEquiv.left_inv hy
      have hd := mfderiv_comp x hi hf
      have hid : mfderiv I I ((Subtype.val : K → M) ∘ Φ) x =
          ContinuousLinearMap.id ℝ (TangentSpace I x) := by
        rw [heq.mfderiv_eq, mfderiv_id]
        rfl
      rw [hid] at hd
      have hval : (Φ x).val = x := Φ.toPartialEquiv.left_inv hx
      rw [inducedMetric_inner, hval]
      exact congrArg₂ (fun v w => g.inner x v w) (congrArg (fun L => L v) hd)
        (congrArg (fun L => L w) hd)
    have hv := riemannianVolumeMeasure_partialIsometry g (C.inducedMetric g) Φ hm
    have hres : μ.restrict Φ.target = μ := by
      apply Measure.restrict_eq_self_of_ae_mem
      exact hae
    change (riemannianVolumeMeasure (I := I) (M := M) g).restrict Φ.source =
      Measure.map Φ.symm (μ.restrict Φ.target) at hv
    rw [hres, hs] at hv
    exact hv.symm.trans hrestrict
  · let _ : IsEmpty K := ⟨fun x => hne ⟨x.val, x.property⟩⟩
    have hμ : μ = 0 := Measure.eq_zero_of_isEmpty μ
    change Measure.map (Subtype.val : K → M) μ = _
    rw [hμ, Measure.map_zero, Set.not_nonempty_iff_eq_empty.mp hne, Measure.restrict_empty]

/-- Integrals on the induced manifold-with-boundary carrier agree with ambient
set integrals. The function and the subset are unchanged. -/
theorem integral_inducedMetric_eq_setIntegral (g : SmoothRiemannianMetric I M)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : M → V) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : SigmaCompactSpace K := hK.sigmaCompactSpace
    (∫ x : K, f x.val
      ∂riemannianVolumeMeasure (I := 𝓡∂ (n + 1)) (M := K) (C.inducedMetric g)) =
      ∫ x in K, f x ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : SigmaCompactSpace K := hK.sigmaCompactSpace
  rw [← C.map_volume_inducedMetric hK g]
  exact (hK.isClosedEmbedding_subtypeVal.integral_map f).symm

/-- Pulling a top form onto the domain and integrating there agrees with its
ambient integral over the same set. -/
theorem integralTopForm_inclusion (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (n + 1)) (α : DifferentialForm I M (n + 1)) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : SigmaCompactSpace K := hK.sigmaCompactSpace
    IndexTheory.integralTopForm (C.inducedMetric g) (C.orientation o)
        (DifferentialForm.pullback (Subtype.val : K → M) C.contMDiff_subtype_val α) =
      IndexTheory.integralTopFormOn g o α K := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ : SigmaCompactSpace K := hK.sigmaCompactSpace
  simp only [IndexTheory.integralTopForm, IndexTheory.integralTopFormOn,
    C.topFormDensity_inclusion]
  exact C.integral_inducedMetric_eq_setIntegral hK g (IndexTheory.topFormDensity g o α)

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
