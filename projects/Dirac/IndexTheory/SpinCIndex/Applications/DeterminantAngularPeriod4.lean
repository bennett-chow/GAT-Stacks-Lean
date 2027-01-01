import IndexTheory.SpinCIndex.Applications.DeterminantAngularParametrization4

/-! Exact period minus one for the constructed global angular one-form on the actual exponential circle in every original determinant fiber. The circle and its tangent velocity are constructed; no period or integral-class premise is supplied. -/

noncomputable section
open Bundle Set Filter Topology
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.DeterminantAngularPeriod4
section General
open IndexTheory.Index.Spin4 DeterminantGlobalAngular4 DeterminantAngularSmooth4
open DeterminantAngularParametrization4
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} (C : SpinCCocycle4 I M ι)
private instance (i : ι) : MemTrivializationAtlas (C.determinantCore.localTriv i) := ⟨⟨i,rfl⟩⟩

/-- Actual exponential circle in the original determinant fiber over x. -/
def fiberCircle (x : M) (R : ℝ) (t : ℝ) : C.determinantCore.TotalSpace :=
  ⟨x, circleMap 0 R t⟩

theorem fiberCircle_chart (x : M) (R t : ℝ) :
    C.determinantCore.localTriv (C.indexAt x) (fiberCircle C x R t) = (x, circleMap 0 R t) := by
  change (x, C.determinantCore.coordChange (C.indexAt x) (C.indexAt x) x (circleMap 0 R t)) = _
  rw [C.determinantCore.coordChange_self (C.indexAt x) x (C.mem_baseSet_at x)]

theorem fiberCircle_contMDiff (x : M) (R : ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℂ)) ∞ (fiberCircle C x R) := by
  intro t
  rw [(C.determinantCore.localTriv (C.indexAt x)).contMDiffAt_iff (C.mem_baseSet_at x)]
  constructor
  · exact contMDiffAt_const
  · have heq : (fun s => (C.determinantCore.localTriv (C.indexAt x) (fiberCircle C x R s)).2) =
        circleMap 0 R := by funext s; rw [fiberCircle_chart]
    rw [heq]
    exact (contDiff_circleMap 0 R).contMDiff.contMDiffAt

/-- The same actual fiber circle lands in the original punctured total space. -/
def puncturedFiberCircle (x : M) (R : ℝ) (hR : R ≠ 0) (t : ℝ) : puncturedTotalSpace C :=
  ⟨fiberCircle C x R t, circleMap_ne_center hR⟩

theorem puncturedFiberCircle_contMDiff (x : M) (R : ℝ) (hR : R ≠ 0) :
    ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℂ)) ∞ (puncturedFiberCircle C x R hR) := by
  apply (ContMDiff.subtypeVal_comp_iff (puncturedTotalSpace C) (puncturedFiberCircle C x R hR)).mp
  exact fiberCircle_contMDiff C x R

variable (A : SpinCConnectionForms4 C)
/-- Actual bundle-tangent velocity recovers the standard negative angular period density. -/
theorem angularCovector_fiberCircle_velocity (x : M) (R : ℝ) (hR : R ≠ 0) (t : ℝ) :
    angularCovector A (fiberCircle C x R t)
      (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℂ)) (fiberCircle C x R) t (1 : ℝ)) = -1 / (2 * Real.pi) := by
  have h := angularCovector_parametrization A (C.indexAt x)
    (fiberCircle_contMDiff C x R t) (C.mem_baseSet_at x) (circleMap_ne_center hR)
  have hc : (fun s => (C.determinantCore.localTriv (C.indexAt x) (fiberCircle C x R s)).2) =
      circleMap 0 R := by funext s; rw [fiberCircle_chart]
  have hb : (fun s => (fiberCircle C x R s).proj) = fun _ : ℝ => x := rfl
  rw [hc, hb, mfderiv_const, fiberCircle_chart] at h
  have hv := congrArg (fun L => L (1 : ℝ)) h
  change angularCovector A (fiberCircle C x R t)
      (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℂ)) (fiberCircle C x R) t (1 : ℝ)) =
    ComplexAngularCovector.angularCovector (circleMap 0 R t)
      (fderiv ℝ (circleMap 0 R) t 1) +
    (-1 / (2 * Real.pi)) * (A.determinantForm (C.indexAt x) x 0).im at hv
  simp only [map_zero, Complex.zero_im, mul_zero, add_zero] at hv
  rw [← deriv] at hv
  exact hv.trans (ComplexAngularCovector.angularCovector_circleVelocity R hR t)

end General
section SmoothForm
open IndexTheory.Index IndexTheory.Index.Spin4 DifferentialGeometry
open DeterminantGlobalAngular4 DeterminantAngularSmooth4
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (RA : SpinCFrameRegularity4 A g q)

theorem angularForm_fiberCircle_velocity (x : M) (R : ℝ) (hR : R ≠ 0) (t : ℝ) :
    angularForm A g q RA (puncturedFiberCircle C x R hR t)
      ![mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℂ)) (puncturedFiberCircle C x R hR) t (1 : ℝ)] =
      -1 / (2 * Real.pi) := by
  rw [angularForm_apply]
  have hd := mfderiv_comp t
    ((contMDiff_subtype_val (n := ∞) (I := I.prod 𝓘(ℝ, ℂ))
      (U := puncturedTotalSpace C) (puncturedFiberCircle C x R hR t)).mdifferentiableAt (by simp))
    ((puncturedFiberCircle_contMDiff C x R hR t).mdifferentiableAt (by simp))
  change mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℂ)) (fiberCircle C x R) t = _ at hd
  have hv := congrArg (fun L => L (1 : ℝ)) hd
  change angularCovector A (fiberCircle C x R t)
    (mfderiv (I.prod 𝓘(ℝ, ℂ)) (I.prod 𝓘(ℝ, ℂ))
      (Subtype.val : puncturedTotalSpace C → C.determinantCore.TotalSpace)
      (puncturedFiberCircle C x R hR t)
      (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℂ)) (puncturedFiberCircle C x R hR) t (1 : ℝ))) = _
  change mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℂ)) (fiberCircle C x R) t (1 : ℝ) = _ at hv
  exact (congrArg (angularCovector A (fiberCircle C x R t)) hv).symm.trans
    (angularCovector_fiberCircle_velocity C A x R hR t)

/-- Exact period of the actual global one-form on the original complex fiber circle. -/
theorem angularForm_fiberCircle_integral (x : M) (R : ℝ) (hR : R ≠ 0) :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
      angularForm A g q RA (puncturedFiberCircle C x R hR t)
        ![mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℂ)) (puncturedFiberCircle C x R hR) t (1 : ℝ)]) = -1 := by
  simp_rw [angularForm_fiberCircle_velocity A g q RA x R hR]
  change (∫ t in (0 : ℝ)..(2 * Real.pi), (-1 / (2 * Real.pi) : ℝ)) = (-1 : ℝ)
  rw [intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  field_simp
end SmoothForm

end IndexTheory.SpinCIndex.DeterminantAngularPeriod4
