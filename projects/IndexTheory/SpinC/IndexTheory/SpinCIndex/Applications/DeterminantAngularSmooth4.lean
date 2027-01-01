import IndexTheory.SpinCIndex.Applications.DeterminantGlobalAngular4
import IndexTheory.SpinCIndex.Applications.CotangentPullback
import IndexTheory.Index.SpinCBundleConnectionSmooth4
import DifferentialGeometry.Tensor.Exterior.Cotangent

/-! Construct the actual smooth angular form on the original punctured
spin-c determinant bundle. Smoothness is derived from the supplied frame
regularity, never from the raw algebraic connection overlap law alone.
The exterior-curvature identity and Thom comparison are separate obligations. -/

noncomputable section
open Bundle Set Filter Topology
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.DeterminantAngularSmooth4
open IndexTheory.Index IndexTheory.Index.Spin4 DeterminantAngularOverlap4 DeterminantGlobalAngular4
open DeterminantTotalSpaceGeometry4 CotangentPullback DifferentialGeometry
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (RA : SpinCFrameRegularity4 A g q)
local notation "E4" => EuclideanSpace ℝ (Fin 4)

private instance (i : ι) : MemTrivializationAtlas (C.determinantCore.localTriv i) :=
  ⟨⟨i, rfl⟩⟩

include RA in
/-- The supplied regularity reconstructs the actual determinant cotangent
coefficient on each original chart. -/
theorem determinantCoefficient_contMDiffAt (i : ι) (x : M) (hx : x ∈ C.baseSet i) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E4 →L[ℝ] ℂ)) ∞
      (fun y => (⟨y, A.determinantForm i y⟩ : TotalSpace (E4 →L[ℝ] ℂ)
        (fun y => TangentSpace I y →L[ℝ] Bundle.Trivial M ℂ y))) x := by
  apply BundleConnectionSmooth4.Helpers.contMDiffAt_cotangent_of_metricFrame g (q i)
  · intro a
    exact (RA.frame_smooth i a).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx)
  · intro a
    exact (RA.determinant_smooth i a).contMDiffAt ((C.isOpen_baseSet i).mem_nhds hx)

include RA in
/-- Smoothness of the actual chart pullback away from the zero section. -/
theorem chartAngularCovector_contMDiffAt (i : ι) (p : C.determinantCore.TotalSpace)
    (hp : p.proj ∈ C.baseSet i) (hz : p.snd ≠ 0) :
    ContMDiffAt (I.prod 𝓘(ℝ, ℂ)) ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, (E4 × ℂ) →L[ℝ] ℝ)) ∞
      (fun r => (⟨r, chartAngularCovector A i r⟩ : TotalSpace ((E4 × ℂ) →L[ℝ] ℝ)
        (fun r => TangentSpace (I.prod 𝓘(ℝ, ℂ)) r →L[ℝ] Bundle.Trivial C.determinantCore.TotalSpace ℝ r))) p := by
  let e := C.determinantCore.localTriv i
  let z := fun r : C.determinantCore.TotalSpace => (e r).2
  have he : ContMDiffAt (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ)) ∞ e p :=
    e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hp)
  have hzp : z p ≠ 0 := by
    intro hzero
    have hnorm := localTriv_norm_sq C i p
    change ‖z p‖ ^ 2 = ‖p.snd‖ ^ 2 at hnorm
    rw [hzero, norm_zero] at hnorm
    have hnormzero : ‖p.snd‖ = 0 := by nlinarith [norm_nonneg p.snd]
    exact hz (norm_eq_zero.mp hnormzero)
  have hzi : ContMDiffAt (I.prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun r => (z r)⁻¹) p :=
    (contDiffAt_inv ℝ hzp).contMDiffAt.comp p he.snd
  have hdz := BundleConnectionSmooth4.contMDiffAt_mvfderiv_hom he.snd
  have hlog := DeterminantConnection4.Helpers.contMDiffAt_complex_smul_cotangent hzi hdz
  have hconn := contMDiffAt_cotangent_pullback (projection_contMDiff C p)
    (determinantCoefficient_contMDiffAt A g q RA i p.proj hp)
  have hsum := hlog.add_section hconn
  have h := contMDiffAt_cotangent_postcomp ((-1 / (2 * Real.pi)) • Complex.imCLM) hsum
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hp] with r hr
  congr 1
  exact chartAngularCovector_eq_logarithmic A i r hr

include RA in
/-- Actual cotangent-bundle smoothness of the glued angular field at every
point outside the original zero section. -/
theorem angularCovector_contMDiffAt (p : C.determinantCore.TotalSpace) (hz : p.snd ≠ 0) :
    ContMDiffAt (I.prod 𝓘(ℝ, ℂ)) ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, (E4 × ℂ) →L[ℝ] ℝ)) ∞
      (fun r => (⟨r, angularCovector A r⟩ : TotalSpace ((E4 × ℂ) →L[ℝ] ℝ)
        (fun r => TangentSpace (I.prod 𝓘(ℝ, ℂ)) r →L[ℝ] Bundle.Trivial C.determinantCore.TotalSpace ℝ r))) p := by
  let i := C.indexAt p.proj
  let e := C.determinantCore.localTriv i
  have hp : p.proj ∈ C.baseSet i := C.mem_baseSet_at p.proj
  have h := chartAngularCovector_contMDiffAt A g q RA i p hp hz
  apply h.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds hp, (puncturedTotalSpace C).isOpen.mem_nhds hz]
    with r hr hrz
  congr 1
  exact angularCovector_eq_chart A i r hr hrz

/-- The actual smooth angular one-form on the original punctured determinant
bundle, constructed from the supplied connection. -/
def angularForm : DifferentialForm (I.prod 𝓘(ℝ, ℂ)) (puncturedTotalSpace C) 1 :=
  DifferentialForm.ofCotangent
    (fun p => (angularCovector A p.val).comp
      (mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ))
        (Subtype.val : puncturedTotalSpace C → C.determinantCore.TotalSpace) p))
    (fun p => contMDiffAt_cotangent_pullback
      (contMDiff_subtype_val (I := I.prod 𝓘(ℝ, ℂ)) (U := puncturedTotalSpace C) p)
      (angularCovector_contMDiffAt A g q RA p.val p.property))

/-- Evaluation uses the actual derivative of the original open-subset inclusion. -/
theorem angularForm_apply (p : puncturedTotalSpace C)
    (v : Fin 1 → TangentSpace (I.prod 𝓘(ℝ, ℂ)) p) :
    angularForm A g q RA p v = angularCovector A p.val
      (mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ))
        (Subtype.val : puncturedTotalSpace C → C.determinantCore.TotalSpace) p (v 0)) := rfl

/-- Changing auxiliary metric/frame regularity witnesses preserves the same
angular form, since its underlying covector uses only the supplied connection. -/
theorem angularForm_eq_of_regularity
    (g' : SmoothRiemannianMetric I M)
    (q' : ι → ∀ x : M, MetricTangentCoframe g' x)
    (RA' : SpinCFrameRegularity4 A g' q') :
    angularForm A g q RA = angularForm A g' q' RA' := rfl

end IndexTheory.SpinCIndex.DeterminantAngularSmooth4
