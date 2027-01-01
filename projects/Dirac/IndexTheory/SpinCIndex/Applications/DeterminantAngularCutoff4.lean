import IndexTheory.SpinCIndex.Applications.DeterminantAngularSmooth4

/-! The actual complementary angular one-form extends smoothly to the whole original determinant total space: its scalar factor vanishes on a neighborhood of every zero-section point. The integral Thom-class comparison is separate. -/

noncomputable section
open Bundle Set Filter Topology DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.DeterminantAngularCutoff4
open IndexTheory.Index IndexTheory.Index.Spin4
open DeterminantGlobalAngular4 DeterminantAngularSmooth4 DeterminantTotalSpaceGeometry4
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (RA : SpinCFrameRegularity4 A g q)
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "J" => I.prod 𝓘(ℝ, ℂ)

/-- A globally defined covector, equal to zero near the original zero section. -/
def complementaryAngularCovector (p : C.determinantCore.TotalSpace) :
    TangentSpace J p →L[ℝ] ℝ :=
  (1 - fiberCutoff C p) • angularCovector A p

include RA in
/-- Vanishing of the scalar factor removes the zero-section singularity. -/
theorem complementaryAngularCovector_contMDiff :
    ContMDiff J ((I.prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ, (E4 × ℂ) →L[ℝ] ℝ)) ∞
      (fun p => TotalSpace.mk' ((E4 × ℂ) →L[ℝ] ℝ) p (complementaryAngularCovector A p)) := by
  intro p
  by_cases hz : p.snd ≠ 0
  · exact ((contMDiffAt_const (c := (1 : ℝ))).sub (fiberCutoff_contMDiff C p)).smul_section
      (angularCovector_contMDiffAt A g q RA p hz)
  · have hzero : p.snd = 0 := not_ne_iff.mp hz
    have hpoint : p = Bundle.zeroSection ℂ C.determinantCore.Fiber p.proj := by
      cases p
      simp_all [Bundle.zeroSection]
    have hcut : fiberCutoff C =ᶠ[𝓝 p] fun _ => 1 := by
      rw [hpoint]
      exact fiberCutoff_eventually_one_zeroSection C p.proj
    have hsm := Bundle.contMDiff_zeroSection (IB := J) (n := ∞)
      (F := (E4 × ℂ) →L[ℝ] ℝ) ℝ
      (fun r : C.determinantCore.TotalSpace => TangentSpace J r →L[ℝ] ℝ)
    apply (hsm p).congr_of_eventuallyEq
    filter_upwards [hcut] with r hr
    congr 1
    simp [complementaryAngularCovector, hr]

/-- Actual smooth one-form on the WHOLE original determinant total space. -/
def complementaryAngularForm : DifferentialForm J C.determinantCore.TotalSpace 1 :=
  DifferentialForm.ofCotangent (complementaryAngularCovector A)
    (complementaryAngularCovector_contMDiff A g q RA)

theorem complementaryAngularForm_apply (p : C.determinantCore.TotalSpace)
    (v : Fin 1 → TangentSpace J p) :
    complementaryAngularForm A g q RA p v =
      (1 - fiberCutoff C p) * angularCovector A p (v 0) := rfl

theorem complementaryAngularForm_zeroSection (x : M)
    (v : Fin 1 → TangentSpace J (Bundle.zeroSection ℂ C.determinantCore.Fiber x)) :
    complementaryAngularForm A g q RA (Bundle.zeroSection ℂ C.determinantCore.Fiber x) v = 0 := by
  rw [complementaryAngularForm_apply, fiberCutoff_zeroSection, sub_self, zero_mul]

end IndexTheory.SpinCIndex.DeterminantAngularCutoff4
