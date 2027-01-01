import IndexTheory.Index.SpinorQuadratic4
import IndexTheory.Index.SpinCIntrinsicCurvatureAction4

noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.Spin4.QuadraticDescent4
open Bundle DifferentialGeometry Set Filter
open IntrinsicCurvatureAction4 BundleCliffordCompatibility4
open scoped Manifold ContDiff Topology
local notation "E4" => EuclideanSpace ℝ (Fin 4)

private theorem standard_frame_action (t : CliffordSpinC4) :
    spinCFrameIsometry (EuclideanSpace.basisFun (Fin 4) ℝ) t = spinCTangentIsometry t := by
  have hr (v : E4) : (EuclideanSpace.basisFun (Fin 4) ℝ).repr v = v := by
    ext k
    rfl
  have hs (v : E4) : (EuclideanSpace.basisFun (Fin 4) ℝ).repr.symm v = v := by
    apply (EuclideanSpace.basisFun (Fin 4) ℝ).repr.injective
    rw [LinearIsometryEquiv.apply_symm_apply, hr]
  ext v : 1
  change (EuclideanSpace.basisFun (Fin 4) ℝ).repr.symm
    (spinCTangentIsometry t ((EuclideanSpace.basisFun (Fin 4) ℝ).repr v)) = _
  rw [hr,hs]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)

/-- The actual local quadratic two-form pulled back to the original tangent fiber. -/
def localQuadratic (i : ι) (x : M) (ψ : C.positiveCore.Fiber x) :
    TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ :=
  (swQuadraticForm (EuclideanSpace.basisFun (Fin 4) ℝ)
    (C.positiveCore.localTriv i ⟨x,ψ⟩).2).compContinuousLinearMap
      ((q i x).toContinuousLinearEquiv g).toContinuousLinearMap

/-- Genuine SpinC covariance proves independence on every actual overlap. -/
theorem localQuadratic_overlap (hm : MatchesMetricCoframes (C := C) g q)
    (i j : ι) (x : M) (hx : x ∈ C.baseSet i ∩ C.baseSet j)
    (ψ : C.positiveCore.Fiber x) :
    localQuadratic C g q j x ψ = localQuadratic C g q i x ψ := by
  have hc : spinCPositiveEquiv (C.transition i j x)
      (C.positiveCore.localTriv i ⟨x,ψ⟩).2 = (C.positiveCore.localTriv j ⟨x,ψ⟩).2 :=
    C.positiveCore.coordChange_comp (C.indexAt x) i j x
      ⟨⟨C.mem_baseSet_at x,hx.1⟩,hx.2⟩ ψ
  have hqv (v : TangentSpace I x) :
      spinCTangentIsometry (C.transition i j x) ((q i x).toContinuousLinearEquiv g v) =
        (q j x).toContinuousLinearEquiv g v := by
    let : ∀ y : M, NormedAddCommGroup (TangentSpace I y) := metricTangentNormedAddCommGroup g
    let : ∀ y : M, InnerProductSpace ℝ (TangentSpace I y) := metricTangentInnerProductSpace g
    have ht := hm i j x hx
    change spinCTangentIsometry (C.transition i j x) (q i x v) = q j x v
    rw [ht]
    exact (q j x).congr_arg ((q i x).symm_apply_apply v)
  have he := swQuadraticForm_spinC (EuclideanSpace.basisFun (Fin 4) ℝ)
    (C.transition i j x) (C.positiveCore.localTriv i ⟨x,ψ⟩).2
  rw [standard_frame_action, hc] at he
  ext v
  have hh := congrArg (fun α : E4 [⋀^Fin 2]→L[ℝ] ℂ =>
    α (fun k => (q i x).toContinuousLinearEquiv g (v k))) he
  change swQuadraticForm _ _
    (fun k => spinCTangentIsometry (C.transition i j x)
      ((q i x).toContinuousLinearEquiv g (v k))) = _ at hh
  simp only [hqv] at hh
  exact hh

/-- A genuine imaginary-valued alternating form on the original tangent fiber. -/
def bundleQuadratic (x : M) (ψ : C.positiveCore.Fiber x) :
    TangentSpace I x [⋀^Fin 2]→L[ℝ] ℂ :=
  localQuadratic C g q (C.indexAt x) x ψ

theorem bundleQuadratic_local (hm : MatchesMetricCoframes (C := C) g q)
    (i : ι) (x : M) (hx : x ∈ C.baseSet i) (ψ : C.positiveCore.Fiber x) :
    bundleQuadratic C g q x ψ = localQuadratic C g q i x ψ :=
  localQuadratic_overlap C g q hm i (C.indexAt x) x ⟨hx,C.mem_baseSet_at x⟩ ψ

theorem bundleQuadratic_imaginary (x : M) (ψ : C.positiveCore.Fiber x)
    (v : Fin 2 → TangentSpace I x) :
    star (bundleQuadratic C g q x ψ v) = -bundleQuadratic C g q x ψ v :=
  swQuadraticForm_imaginary _ _ _

/-- The descended form has precisely the original six local quadratic coefficients. -/
theorem bundleQuadratic_coordinates (hm : MatchesMetricCoframes (C := C) g q)
    (i : ι) (x : M) (hx : x ∈ C.baseSet i) (ψ : C.positiveCore.Fiber x) :
    complexFormCoordinates (bundleQuadratic C g q x ψ)
      (fun a => ((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)) =
        swQuadratic (C.positiveCore.localTriv i ⟨x,ψ⟩).2 := by
  rw [bundleQuadratic_local C g q hm i x hx]
  funext p
  change swQuadraticForm _ _
    (fun k => (q i x).toContinuousLinearEquiv g
      (![ ((q i x).toContinuousLinearEquiv g).symm
            (EuclideanSpace.single (TwoFormRepresentation4.pairFirst p) 1),
          ((q i x).toContinuousLinearEquiv g).symm
            (EuclideanSpace.single (TwoFormRepresentation4.pairSecond p) 1)] k)) = _
  have hv : (fun k : Fin 2 => (q i x).toContinuousLinearEquiv g
      (![ ((q i x).toContinuousLinearEquiv g).symm
            (EuclideanSpace.single (TwoFormRepresentation4.pairFirst p) 1),
          ((q i x).toContinuousLinearEquiv g).symm
            (EuclideanSpace.single (TwoFormRepresentation4.pairSecond p) 1)] k)) =
        ![EuclideanSpace.single (TwoFormRepresentation4.pairFirst p) 1,
          EuclideanSpace.single (TwoFormRepresentation4.pairSecond p) 1] := by
    funext k
    fin_cases k <;> simp
  rw [hv]
  simpa only [EuclideanSpace.basisFun_apply] using
    swQuadraticForm_coordinates (EuclideanSpace.basisFun (Fin 4) ℝ)
      (C.positiveCore.localTriv i ⟨x,ψ⟩).2 p

/-- Imaginary coefficients recover the actual real quadratic coordinates in every matching frame. -/
theorem bundleQuadratic_real_coefficients
    (hm : MatchesMetricCoframes (C := C) g q) (i : ι) (x : M)
    (hx : x ∈ C.baseSet i) (ψ : C.positiveCore.Fiber x) :
    (fun p => (complexFormCoordinates (bundleQuadratic C g q x ψ)
      (fun a => ((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)) p).im) =
        swQuadraticReal (C.positiveCore.localTriv i ⟨x,ψ⟩).2 := by
  rw [bundleQuadratic_coordinates C g q hm i x hx]
  funext p
  simp [swQuadratic]

/-- Self-duality in the matching metric frame, without identifying an external orientation. -/
theorem bundleQuadratic_frame_selfDual
    (hm : MatchesMetricCoframes (C := C) g q) (i : ι) (x : M)
    (hx : x ∈ C.baseSet i) (ψ : C.positiveCore.Fiber x) :
    let F := fun p => (complexFormCoordinates (bundleQuadratic C g q x ψ)
      (fun a => ((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)) p).im
    TwoFormRepresentation4.star.mulVec F = F := by
  dsimp only
  rw [bundleQuadratic_real_coefficients C g q hm i x hx]
  exact swQuadraticReal_selfDual _

/-- The increasing-pair metric coefficient norm has the SW normalization; this is not the raw CAM operator norm. -/
theorem bundleQuadratic_frame_norm_sq
    (hm : MatchesMetricCoframes (C := C) g q) (i : ι) (x : M)
    (hx : x ∈ C.baseSet i) (ψ : C.positiveCore.Fiber x) :
    (∑ p, ((complexFormCoordinates (bundleQuadratic C g q x ψ)
      (fun a => ((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)) p).im) ^ 2) =
        ‖ψ‖ ^ 4 / 8 := by
  have hc := bundleQuadratic_real_coefficients C g q hm i x hx ψ
  change (∑ p, ((fun k => (complexFormCoordinates (bundleQuadratic C g q x ψ)
      (fun a => ((q i x).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)) k).im) p)^2) = _
  rw [hc, swQuadraticReal_norm_sq]
  have hn : ‖(C.positiveCore.localTriv i ⟨x,ψ⟩).2‖ = ‖ψ‖ :=
    (spinCPositiveEquiv (C.transition (C.indexAt x) i x)).norm_map ψ
  rw [hn]

/-- Pointwise circle invariance holds in the original fiber and original two-form bundle. -/
theorem bundleQuadratic_circle (x : M) (z : Circle) (ψ : C.positiveCore.Fiber x) :
    bundleQuadratic C g q x ((z : ℂ) • ψ) = bundleQuadratic C g q x ψ := by
  have hc : (C.positiveCore.localTriv (C.indexAt x) ⟨x,(z : ℂ) • ψ⟩).2 =
      (z : ℂ) • (C.positiveCore.localTriv (C.indexAt x) ⟨x,ψ⟩).2 :=
    (C.positiveCore.coordChange (C.indexAt x) (C.indexAt x) x).map_smul (z : ℂ) ψ
  unfold bundleQuadratic localQuadratic
  rw [hc]
  unfold swQuadraticForm swQuadraticRealForm
  rw [swQuadraticReal_circle]

/-- Smoothness is assembled in a fixed actual chart; the selected index is never differentiated. -/
theorem contMDiff_bundleQuadratic
    (hm : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (C.baseSet i))
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) :
    ContMDiff I (I.prod 𝓘(ℝ, E4 [⋀^Fin 2]→L[ℝ] ℂ)) ∞
      (fun y => (⟨y, bundleQuadratic C g q y (s y)⟩ :
        TotalSpace (E4 [⋀^Fin 2]→L[ℝ] ℂ)
          (Bundle.continuousAlternatingMap ℝ (Fin 2) E4 (TangentSpace I)
            ℂ (Bundle.Trivial M ℂ)))) := by
  intro x
  rw [contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  let i := C.indexAt x
  have hx : x ∈ C.baseSet i := C.mem_baseSet_at x
  let e := trivializationAt E4 (TangentSpace I) x
  let T (y : M) : E4 →L[ℝ] E4 :=
    ((q i y).toContinuousLinearEquiv g).toContinuousLinearMap.comp (e.symmL ℝ y)
  have hT : ContMDiffAt I 𝓘(ℝ, E4 →L[ℝ] E4) ∞ T x := by
    apply contMDiffAt_clm_of_pointwise
    intro v
    exact contMDiffAt_metricCoframe_section g (q i) (C.isOpen_baseSet i)
      (hq i) hx ((e.contMDiffOn_symmL_section v).contMDiffAt
        (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt E4 (TangentSpace I) x)))
  let : MemTrivializationAtlas (C.positiveRealCore.localTriv i) := ⟨⟨i,rfl⟩⟩
  have hs : ContMDiffAt I 𝓘(ℝ, positiveSpinors) ∞
      (fun y => (C.positiveCore.localTriv i ⟨y,s y⟩).2) x :=
    ((C.positiveRealCore.localTriv i).contMDiffAt_section_iff hx).mp s.contMDiff.contMDiffAt
  have hQ := (swQuadraticForm_contDiff (EuclideanSpace.basisFun (Fin 4) ℝ)).contMDiff.contMDiffAt.comp x hs
  have hpull : ContDiff ℝ ∞ (fun L : E4 →L[ℝ] E4 =>
      (ContinuousAlternatingMap.compContinuousLinearMapCLM L :
        (E4 [⋀^Fin 2]→L[ℝ] ℂ) →L[ℝ] (E4 [⋀^Fin 2]→L[ℝ] ℂ))) :=
    (ContinuousAlternatingMap.compContinuousLinearMapCLM_contDiff_real
      (F₁ := E4) (F₂ := ℂ) (ι := Fin 2)).of_le (by simp)
  have hP := hpull.contMDiff.contMDiffAt.comp x hT
  have hh := hP.clm_apply hQ
  apply hh.congr_of_eventuallyEq
  filter_upwards [(C.isOpen_baseSet i).mem_nhds hx] with y hy
  rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply]
  rw [bundleQuadratic_local C g q hm i y hy]
  have hid : (trivializationAt ℂ (Bundle.Trivial M ℂ) x).continuousLinearMapAt ℝ y =
      ContinuousLinearMap.id ℝ ℂ := Bundle.Trivial.continuousLinearMapAt_trivialization ℝ M ℂ y
  simp only [ContinuousAlternatingMap.inCoordinates, hid]
  rfl

/-- The global quadratic section uses exactly the existing determinant-curvature form carrier. -/
def quadraticSection
    (hm : MatchesMetricCoframes (C := C) g q)
    (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
      (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (C.baseSet i))
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) :
    ContMDiffSection I (E4 [⋀^Fin 2]→L[ℝ] ℂ) ∞
      (Bundle.continuousAlternatingMap ℝ (Fin 2) E4 (TangentSpace I)
        ℂ (Bundle.Trivial M ℂ)) :=
  ⟨fun x => bundleQuadratic C g q x (s x), contMDiff_bundleQuadratic C g q hm hq s⟩

/-- The original positive-fiber curvature term keeps the exact one-half Clifford normalization. -/
theorem bundleQuadratic_positive_curvature
    (hm : MatchesMetricCoframes (C := C) g q) (x : M) (ψ : C.positiveCore.Fiber x) :
    (1 / 2 : ℂ) • metricTwoFormPlus g q x (bundleQuadratic C g q x ψ) ψ =
      ((‖ψ‖ ^ 2 : ℝ) / 4 : ℂ) • ψ := by
  have hcoords (v : C.positiveCore.Fiber x) :
      (C.positiveCore.localTriv (C.indexAt x) ⟨x,v⟩).2 = v :=
    C.positiveCore.coordChange_self (C.indexAt x) x (C.mem_baseSet_at x) v
  have h := metricTwoFormPlus_localTriv g q hm (C.indexAt x)
    (C.mem_baseSet_at x) (bundleQuadratic C g q x ψ) ψ
  rw [bundleQuadratic_coordinates C g q hm (C.indexAt x) x (C.mem_baseSet_at x),
    hcoords, hcoords] at h
  rw [h]
  apply Subtype.ext
  exact swQuadratic_positive_curvature ψ

/-- The same intrinsic quadratic form acts trivially on the original negative fiber. -/
theorem bundleQuadratic_negative_action
    (hm : MatchesMetricCoframes (C := C) g q) (x : M)
    (ψ : C.positiveCore.Fiber x) (φ : C.negativeCore.Fiber x) :
    metricTwoFormMinus g q x (bundleQuadratic C g q x ψ) φ = 0 := by
  have hp (v : C.positiveCore.Fiber x) :
      (C.positiveCore.localTriv (C.indexAt x) ⟨x,v⟩).2 = v :=
    C.positiveCore.coordChange_self (C.indexAt x) x (C.mem_baseSet_at x) v
  have hn (v : C.negativeCore.Fiber x) :
      (C.negativeCore.localTriv (C.indexAt x) ⟨x,v⟩).2 = v :=
    C.negativeCore.coordChange_self (C.indexAt x) x (C.mem_baseSet_at x) v
  have h := metricTwoFormMinus_localTriv g q hm (C.indexAt x)
    (C.mem_baseSet_at x) (bundleQuadratic C g q x ψ) φ
  rw [bundleQuadratic_coordinates C g q hm (C.indexAt x) x (C.mem_baseSet_at x),
    hp, hn, hn] at h
  rw [h]
  apply Subtype.ext
  exact swQuadratic_clifford_negative ψ φ

end IndexTheory.Index.Spin4.QuadraticDescent4
