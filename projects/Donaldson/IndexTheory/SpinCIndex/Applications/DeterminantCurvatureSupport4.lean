import IndexTheory.SpinCIndex.Applications.DeterminantCurvatureExtension4
import IndexTheory.SpinCIndex.Applications.OpenSubsetExterior

/-! Actual exterior-radius vanishing and compact support on every original complex fiber of the cutoff curvature form. No Thom normalization, relative real comparison or integral Chern image is assumed or asserted. -/

noncomputable section
open Bundle Set Filter Topology DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.DeterminantCurvatureSupport4
open IndexTheory.Index IndexTheory.Index.Spin4
open DeterminantGlobalAngular4 DeterminantAngularSmooth4 DeterminantAngularCutoff4
open DeterminantCurvatureExtension4 DeterminantTotalSpaceGeometry4 OpenSubsetExterior
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (RA : SpinCFrameRegularity4 A g q)
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "J" => I.prod 𝓘(ℝ, ℂ)
local notation "P" => puncturedTotalSpace C

omit [IsManifold I ∞ M] in
theorem fiberCutoff_eventually_zero (p : C.determinantCore.TotalSpace)
    (hp : 2 < ‖p.snd‖) : fiberCutoff C =ᶠ[𝓝 p] fun _ => 0 := by
  have hlim := (fiberNormSq_contMDiff C).continuous.continuousAt.tendsto (x := p)
  have hsq : 4 < fiberNormSq C p := by
    change 4 < ‖p.snd‖ ^ 2
    nlinarith
  have hnear := (tendsto_order.1 hlim).1 4 hsq
  filter_upwards [hnear] with r hr
  apply fiberCutoff_eq_zero
  change 4 < ‖r.snd‖ ^ 2 at hr
  nlinarith [norm_nonneg r.snd]

theorem cutoffAngularForm_eventually_zero (p : P) (hp : 2 < ‖p.val.snd‖) :
    ∀ᶠ r in 𝓝 p, cutoffAngularForm A g q RA r = 0 := by
  have hc := (fiberCutoff_eventually_zero p.val hp).comp_tendsto
    (continuous_subtype_val.continuousAt.tendsto (x := p))
  filter_upwards [hc] with r hr
  apply ContinuousAlternatingMap.ext
  intro v
  change fiberCutoff C r.val = 0 at hr
  rw [cutoffAngularForm_apply, hr]
  simp

/-- Inclusion of the literal original complex fiber, using its existing bundle topology. -/
def fiberInclusion (x : M) (z : ℂ) : C.determinantCore.TotalSpace := ⟨x,z⟩

omit [IsManifold I ∞ M] in
theorem fiberInclusion_contMDiff (x : M) :
    ContMDiff 𝓘(ℝ, ℂ) J ∞ (fiberInclusion (C := C) x) := by
  let e := C.determinantCore.localTriv (C.indexAt x)
  let : MemTrivializationAtlas e := ⟨⟨C.indexAt x,rfl⟩⟩
  intro z
  rw [e.contMDiffAt_iff (C.mem_baseSet_at x)]
  constructor
  · exact contMDiffAt_const
  · have heq : (fun w => (e (fiberInclusion (C := C) x w)).2) = id := by
      funext w
      change C.determinantCore.coordChange (C.indexAt x) (C.indexAt x) x w = w
      rw [C.determinantCore.coordChange_self (C.indexAt x) x (C.mem_baseSet_at x)]
    rw [heq]
    exact contMDiffAt_id

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))

theorem cutoffCurvatureForm_eq_zero_of_norm_gt_two (p : C.determinantCore.TotalSpace)
    (hp : 2 < ‖p.snd‖) : cutoffCurvatureForm A g q RA hm hq p = 0 := by
  have hz : p.snd ≠ 0 := by intro h; rw [h, norm_zero] at hp; norm_num at hp
  let r : P := ⟨p,hz⟩
  have hd := exteriorDerivative_congr (cutoffAngularForm A g q RA)
    (0 : DifferentialForm J P 1) r (cutoffAngularForm_eventually_zero A g q RA r hp)
  have hzero : DifferentialForm.exteriorDerivative (0 : DifferentialForm J P 1) = 0 :=
    (DifferentialForm.exteriorDerivativeLinearMap (IM := J) (M := P) 1).map_zero
  rw [hzero] at hd
  have hpull := congrArg (fun η => η r) (cutoffCurvatureForm_punctured A g q RA hm hq)
  rw [hd] at hpull
  apply form_eq_of_pullback_eq (puncturedTotalSpace C) r
    (cutoffCurvatureForm A g q RA hm hq) (0 : DifferentialForm J C.determinantCore.TotalSpace 2)
  have hpzero := (DifferentialForm.pullbackLinearMap (IM := J) (IN := J)
    (Subtype.val : P → C.determinantCore.TotalSpace) contMDiff_subtype_val 2).map_zero
  change DifferentialForm.pullback (Subtype.val : P → C.determinantCore.TotalSpace)
    contMDiff_subtype_val (0 : DifferentialForm J C.determinantCore.TotalSpace 2) = 0 at hpzero
  rw [hpzero]
  exact hpull

/-- Restriction of the constructed two-form to an actual original complex fiber. -/
def fiberCurvatureForm (x : M) : DifferentialForm 𝓘(ℝ, ℂ) ℂ 2 :=
  DifferentialForm.pullback (fiberInclusion (C := C) x) (fiberInclusion_contMDiff x)
    (cutoffCurvatureForm A g q RA hm hq)

theorem fiberCurvatureForm_eq_zero_of_norm_gt_two (x : M) (z : ℂ) (hz : 2 < ‖z‖) :
    fiberCurvatureForm A g q RA hm hq x z = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  change cutoffCurvatureForm A g q RA hm hq (fiberInclusion (C := C) x z)
    ((mfderiv 𝓘(ℝ, ℂ) J (fiberInclusion (C := C) x) z) ∘ v) = 0
  rw [cutoffCurvatureForm_eq_zero_of_norm_gt_two A g q RA hm hq _ hz]
  rfl

/-- Compact support in each original fiber; no compactness of the total space is asserted. -/
theorem fiberCurvatureForm_hasCompactSupport (x : M) :
    HasCompactSupport (fun z : ℂ => (show ContinuousAlternatingMap ℝ ℂ ℝ (Fin 2) from
      fiberCurvatureForm A g q RA hm hq x z)) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 2) ?_
  intro z hz
  have h : ¬ ‖z‖ ≤ 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  exact fiberCurvatureForm_eq_zero_of_norm_gt_two A g q RA hm hq x z (lt_of_not_ge h)

end IndexTheory.SpinCIndex.DeterminantCurvatureSupport4
