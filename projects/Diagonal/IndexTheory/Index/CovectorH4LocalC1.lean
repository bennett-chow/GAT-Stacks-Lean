import IndexTheory.Index.CovectorH4Transition4
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency true
namespace IndexTheory.Index.CovectorH4LocalC1
open Bundle Set Filter MeasureTheory Manifold
open MetricComplexCotangent HermitianSectionChartL2 HermitianSectionL2
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology BoundedContinuousFunction
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g : SmoothRiemannianMetric I M} {ι : Type*}

private theorem contDiffAt_of_chart_pullback (c x : M) (hx : x ∈ (chartAt H c).source)
    (U : EuStd → C4)
    (hU : ContMDiffAt I 𝓘(ℝ,C4) 1 (fun z => U (toEuclidean (extChartAt I c z))) x) :
    ContDiffAt ℝ 1 U (toEuclidean (extChartAt I c x)) := by
  let y := toEuclidean (extChartAt I c x)
  have hxt : extChartAt I c x ∈ (extChartAt I c).target :=
    (extChartAt I c).map_source ((extChartAt_source I c).symm ▸ hx)
  have hy : toEuclidean.symm y ∈ (extChartAt I c).target := by
    simpa only [y, ContinuousLinearEquiv.symm_apply_apply] using hxt
  have hinv : (extChartAt I c).symm (toEuclidean.symm y) = x := by
    rw [show toEuclidean.symm y = extChartAt I c x from toEuclidean.symm_apply_apply _]
    exact (extChartAt I c).left_inv ((extChartAt_source I c).symm ▸ hx)
  have hi := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := c)).contMDiffAt
    ((isOpen_extChartAt_target c).mem_nhds hy)
  have hU' : ContMDiffAt I 𝓘(ℝ,C4) 1 (fun z => U (toEuclidean (extChartAt I c z)))
      ((extChartAt I c).symm (toEuclidean.symm y)) := hinv.symm ▸ hU
  have ht : ContDiffAt ℝ 1
      (fun z => U (toEuclidean (extChartAt I c ((extChartAt I c).symm (toEuclidean.symm z))))) y :=
    ((hU'.comp (toEuclidean.symm y) (hi.of_le (by simp))).contDiffAt).comp y
      toEuclidean.symm.contDiff.contDiffAt
  apply ht.congr_of_eventuallyEq
  have hN : ∀ᶠ z in 𝓝 y, toEuclidean.symm z ∈ (extChartAt I c).target :=
    toEuclidean.symm.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_target c).mem_nhds hy)
  filter_upwards [hN] with z hz
  exact congrArg U (by rw [(extChartAt I c).right_inv hz, toEuclidean.apply_symm_apply])

private theorem local_transition_contDiffAt (Q : MetricCoframeCover g ι)
    (c d a b x : M) (η θ : M → ℝ)
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η) (hθ : ContMDiff I 𝓘(ℝ,ℝ) ∞ θ)
    (Ts Tt : EuStd → C4) (hs : ContDiff ℝ 1 Ts)
    (hxc : x ∈ (chartAt H c).source) (hxa : x ∈ (chartAt H a).source)
    (hxb : x ∈ Q.baseSet (Q.indexAt b)) (hxd : x ∈ Q.baseSet (Q.indexAt d))
    (hθx : θ x ≠ 0)
    (htrans : ∀ z, z ∈ (chartAt H c).source → z ∈ (chartAt H a).source →
      z ∈ Q.baseSet (Q.indexAt b) → z ∈ Q.baseSet (Q.indexAt d) → θ z ≠ 0 →
      Tt (toEuclidean (extChartAt I c z)) =
        η z • Q.complexCore.coordChange (Q.indexAt b) (Q.indexAt d) z
          ((θ z)⁻¹ • Ts (chartTransitionEuclid (I := I) c a
            (toEuclidean (extChartAt I c z))))) :
    ContDiffAt ℝ 1 Tt (toEuclidean (extChartAt I c x)) := by
  have hcoord : ContMDiffAt I 𝓘(ℝ,EuStd) 1
      (fun z => toEuclidean (extChartAt I a z)) x :=
    toEuclidean.contDiff.contMDiff.contMDiffAt.comp x
      (((contMDiffOn_extChartAt (I := I) (n := ∞) (x := a)).contMDiffAt
        ((chartAt H a).open_source.mem_nhds hxa)).of_le (by simp))
  have hs' := hs.contMDiff.contMDiffAt.comp x hcoord
  have hr := (Q.contMDiffOn_realTransition (Q.indexAt b) (Q.indexAt d)).contMDiffAt
    (((Q.isOpen_baseSet _).inter (Q.isOpen_baseSet _)).mem_nhds ⟨hxb,hxd⟩)
  have hA : ContMDiffAt I 𝓘(ℝ,C4 →L[ℝ] C4) 1
      (fun z => (Q.complexCore.coordChange (Q.indexAt b) (Q.indexAt d) z).restrictScalars ℝ) x :=
    ((ContinuousLinearMap.restrictScalarsL ℂ C4 C4 ℝ ℝ).contDiff.contMDiff.contMDiffAt.comp x
      (complexifyL.contDiff.contMDiff.contMDiffAt.comp x hr)).of_le (by simp)
  have hformula : ContMDiffAt I 𝓘(ℝ,C4) 1
      (fun z => η z • Q.complexCore.coordChange (Q.indexAt b) (Q.indexAt d) z
        ((θ z)⁻¹ • Ts (toEuclidean (extChartAt I a z)))) x :=
    (hη.contMDiffAt.of_le (by simp)).smul
      (hA.clm_apply ((hθ.contMDiffAt.inv₀ hθx).of_le (by simp) |>.smul hs'))
  apply contDiffAt_of_chart_pullback c x hxc Tt
  apply hformula.congr_of_eventuallyEq
  have hN := (isOpen_ne.preimage hθ.continuous).mem_nhds hθx
  filter_upwards [(chartAt H c).open_source.mem_nhds hxc,
    (chartAt H a).open_source.mem_nhds hxa,
    (Q.isOpen_baseSet (Q.indexAt b)).mem_nhds hxb,
    (Q.isOpen_baseSet (Q.indexAt d)).mem_nhds hxd,hN] with z hzc hza hzb hzd hzθ
  exact (htrans z hzc hza hzb hzd hzθ).trans (congrArg
    (fun w : EuStd => η z • Q.complexCore.coordChange (Q.indexAt b) (Q.indexAt d) z
      ((θ z)⁻¹ • Ts w)) (chartTransitionEuclid_eq_chartα_image c a hzc))


private theorem ae_same_c1 (T : EuStd →ᵇ C4) (α : EuStd → C4)
    (hα : Continuous α) (hAE : α =ᵐ[volume] (T : EuStd → C4))
    (y : EuStd) (hT : ContDiffAt ℝ 1 (T : EuStd → C4) y) :
    ContDiffAt ℝ 1 α y := by
  have heq := Measure.eq_of_ae_eq (μ := volume) hAE hα T.continuous
  exact hT.congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun heq))

variable [T2Space M] [CompactSpace M] (Q : MetricCoframeCover g ι)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ)
  (a b : J → M) (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
private local instance coefficientH4Group : NormedAddCommGroup
    (HermitianSectionH4.H4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) :=
  Submodule.normedAddCommGroup (HermitianSectionH4.h4Submodule
    (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
private local instance coefficientH4Space : NormedSpace ℂ
    (HermitianSectionH4.H4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) :=
  (HermitianSectionH4.h4InnerProductSpace
    (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).toNormedSpace
private local instance coefficientH3Space : NormedSpace ℂ
    (HermitianSectionH3.H3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb) :=
  (HermitianSectionH3.h3InnerProductSpace
    (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb).toNormedSpace

/-- The SAME existing arbitrary-cutoff continuous chart, on the original H4
through its actual H3 projection, is C1 near every genuine base/frame point.
The source defining partition is chosen from its actual nonzero value. -/
theorem chosen_chart_contDiffAt
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ)
    (a b : J → M) (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
    (c d x : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hc : tsupport η ⊆ (chartAt H c).source)
    (hd : tsupport η ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet)
    (hxc : x ∈ (chartAt H c).source) (hxd : x ∈ Q.baseSet (Q.indexAt d)) :
    let target := HermitianH3ActualContinuousChart.exists_actual_continuous_chart
      (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb c d hη hc hd (by simp)
    ∀ u : HermitianSectionH4.H4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb,
      ContDiffAt ℝ 1 (target.choose_spec.2.choose
        (HermitianSectionH4.toH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u))
        (toEuclidean (extChartAt I c x)) := by
  intro target u
  have hpos := ρ.exists_pos_of_mem (Set.mem_univ x)
  let k := hpos.choose
  have hk := hpos.choose_spec
  have hρ : ρ k x ≠ 0 := ne_of_gt hk
  have hxk : x ∈ tsupport (ρ k) := subset_tsupport _ (Function.mem_support.mpr hρ)
  have hxa := ha k hxk
  have hxb : x ∈ Q.baseSet (Q.indexAt (b k)) := hb k hxk
  let source := HermitianFiniteClassicalChart.exists_actual_defining_H4_C1_chart
    (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb (by simp) k
  apply local_transition_contDiffAt Q c d (a k) (b k) x η (ρ k) hη (ρ k).contMDiff
    (source.choose u) (target.choose_spec.2.choose
      (HermitianSectionH4.toH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u))
    (source.choose_spec.2.2 u).1 hxc hxa hxb hxd hρ
  intro z hzc hza hzb hzd hzρ
  exact CovectorH4Transition4.completed_transition Q ρ a b ha hb k c d z hη hc hd
    hzc hza hzd hzb hzρ u

/-- Any already constructed continuous coefficient with the faithful original
H4-to-L2 chart identity is the SAME C1 coefficient near the chosen point.
No replacement representative or C1 premise is supplied. -/
theorem continuous_representative_contDiffAt
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [T2Space M] [CompactSpace M]
    {g : SmoothRiemannianMetric I M} {ι : Type*} (Q : MetricCoframeCover g ι)
    {J : Type*} [Fintype J] (ρ : SmoothPartitionOfUnity J I M Set.univ)
    (a b : J → M) (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
    (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt C4 Q.complexCore.Fiber (b j)).baseSet)
    (c d x : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hc : tsupport η ⊆ (chartAt H c).source)
    (hd : tsupport η ⊆ (trivializationAt C4 Q.complexCore.Fiber d).baseSet)
    (hxc : x ∈ (chartAt H c).source) (hxd : x ∈ Q.baseSet (Q.indexAt d))
    (u : HermitianSectionH4.H4 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb)
    (α : EuStd → C4) (hα : Continuous α)
    (hAE : α =ᵐ[volume]
      (chartL2 (F := C4) (V := Q.complexCore.Fiber) I g c d hη hc hd
        (HermitianSectionH4.inclusion (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u) : EuStd → C4)) :
    ContDiffAt ℝ 1 α (toEuclidean (extChartAt I c x)) := by
  let target := HermitianH3ActualContinuousChart.exists_actual_continuous_chart
    (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb c d hη hc hd (by simp)
  let Tu := target.choose_spec.2.choose
    (HermitianSectionH4.toH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u)
  have hT := target.choose_spec.2.choose_spec.1.2.1
    (HermitianSectionH4.toH3 (F := C4) (V := Q.complexCore.Fiber) I g ρ a b ha hb u)
  have hreg := chosen_chart_contDiffAt Q ρ a b ha hb c d x hη hc hd hxc hxd u
  exact ae_same_c1 Tu α hα (hAE.trans hT.symm) _ hreg

end IndexTheory.Index.CovectorH4LocalC1
