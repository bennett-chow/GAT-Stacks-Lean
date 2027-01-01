import IndexTheory.Index.MetricComplexCotangent
import IndexTheory.Index.SpinorWeakChartTranspose4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.MetricRealCovectorTest4
open Bundle Set Filter DifferentialGeometry
open MetricComplexCotangent
open Spin4 Spin4.WeakChartTranspose4 Spin4.VariationWeitzenbock4
open scoped Manifold ContDiff Topology
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {ι : Type*} {g : SmoothRiemannianMetric I M}
  (Q : MetricCoframeCover g ι)

/-- Literal original real covector, using one supplied metric coframe. -/
def testValue (a p : M) (r : Fin 4) (φ : R4 → ℝ) (x : M) :
    TangentSpace I x →L[ℝ] ℝ :=
  modelTestPullback (I := I) a φ x •
    (EuclideanSpace.proj r).comp ((Q.coframe (Q.indexAt p) x).toContinuousLinearEquiv g).toContinuousLinearMap

omit [T2Space M] in
/-- The exact real evaluation has no conjugation or imaginary normalization. -/
theorem testValue_apply (a p : M) (r : Fin 4) (φ : R4 → ℝ) (x : M) (X : TangentSpace I x) :
    testValue Q a p r φ x X = modelTestPullback (I := I) a φ x *
      (((Q.coframe (Q.indexAt p) x).toContinuousLinearEquiv g) X) r := rfl

/-- The original real Hom section is genuinely smooth. Outside the pullback
support it is locally zero; on support the supplied metric frame is smooth. -/
theorem testValue_contMDiff (a p : M) (r : Fin 4) (φ : R4 → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφt : tsupport φ ⊆ (extChartAt I a).target)
    (hφQ : (extChartAt I a).symm '' tsupport φ ⊆ Q.baseSet (Q.indexAt p)) :
    ContMDiff I (I.prod 𝓘(ℝ,R4 →L[ℝ] ℝ)) ∞ (fun x =>
      (⟨x,testValue Q a p r φ x⟩ : TotalSpace (R4 →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x))) := by
  have hf := modelTestPullback_contMDiff a hφ hφc hφt
  intro x
  by_cases hx : x ∈ tsupport (modelTestPullback (I := I) a φ)
  · have hxp := hφQ (modelTestPullback_tsupport a hφc hφt hx)
    apply Spin4.BundleConnectionSmooth4.Helpers.contMDiffAt_cotangent_of_metricFrame g
      (Q.coframe (Q.indexAt p)) (testValue Q a p r φ)
    · intro j
      exact (Q.contMDiffOn_inverse (Q.indexAt p) (EuclideanSpace.single j 1)).contMDiffAt
        ((Q.isOpen_baseSet (Q.indexAt p)).mem_nhds hxp)
    · intro j
      have he : (fun y => testValue Q a p r φ y
          (((Q.coframe (Q.indexAt p) y).toContinuousLinearEquiv g).symm
            (EuclideanSpace.single j 1))) =
          fun y => modelTestPullback (I := I) a φ y * (EuclideanSpace.single j (1 : ℝ)) r := by
        funext y
        rw [testValue_apply, ContinuousLinearEquiv.apply_symm_apply]
      rw [he]
      exact hf.contMDiffAt.mul contMDiffAt_const
  · apply (0 : SmoothRealOneForm (I := I) (M := M)).contMDiff.contMDiffAt.congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    congr 1
    change testValue Q a p r φ y = 0
    simp only [testValue, hy, Pi.zero_apply, zero_smul]

/-- A constructed original smooth REAL one-form for one actual scalar test. -/
def testForm (a p : M) (r : Fin 4) (φ : R4 → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφt : tsupport φ ⊆ (extChartAt I a).target)
    (hφQ : (extChartAt I a).symm '' tsupport φ ⊆ Q.baseSet (Q.indexAt p)) :
    SmoothRealOneForm (I := I) (M := M) :=
  ⟨testValue Q a p r φ, testValue_contMDiff Q a p r φ hφ hφc hφt hφQ⟩

theorem testForm_apply (a p : M) (r : Fin 4) (φ : R4 → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφt : tsupport φ ⊆ (extChartAt I a).target)
    (hφQ : (extChartAt I a).symm '' tsupport φ ⊆ Q.baseSet (Q.indexAt p))
    (x : M) (X : TangentSpace I x) :
    testForm Q a p r φ hφ hφc hφt hφQ x X =
      modelTestPullback (I := I) a φ x *
        (((Q.coframe (Q.indexAt p) x).toContinuousLinearEquiv g) X) r := rfl

/-- Exact support before any outer cutoff, on the original tangent fibers. -/
theorem testForm_tsupport (a p : M) (r : Fin 4) (φ : R4 → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφt : tsupport φ ⊆ (extChartAt I a).target)
    (hφQ : (extChartAt I a).symm '' tsupport φ ⊆ Q.baseSet (Q.indexAt p)) :
    tsupport (fun x => ‖testForm Q a p r φ hφ hφc hφt hφQ x‖) ⊆
      (extChartAt I a).symm '' tsupport φ := by
  apply Set.Subset.trans ?_ (modelTestPullback_tsupport a hφc hφt)
  apply closure_mono
  intro x hx
  contrapose! hx
  simp only [Function.mem_support, not_not] at hx ⊢
  change ‖testValue Q a p r φ x‖ = 0
  simp only [testValue, hx, zero_smul, norm_zero]

/-- All four real local components are exactly the prescribed scalar times
one basis covector; the statement applies at every actual chart-target point. -/
theorem testForm_inverseChart_component (a p : M) (r j : Fin 4) (φ : R4 → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφt : tsupport φ ⊆ (extChartAt I a).target)
    (hφQ : (extChartAt I a).symm '' tsupport φ ⊆ Q.baseSet (Q.indexAt p))
    {y : R4} (hy : y ∈ (extChartAt I a).target) :
    testForm Q a p r φ hφ hφc hφt hφQ ((extChartAt I a).symm y)
      (((Q.coframe (Q.indexAt p) ((extChartAt I a).symm y)).toContinuousLinearEquiv g).symm
        (EuclideanSpace.single j 1)) = φ y * (EuclideanSpace.single j (1 : ℝ)) r := by
  rw [testForm_apply, ContinuousLinearEquiv.apply_symm_apply,
    modelTestPullback_inverseChart a hy]

/-- Exterior zero is a genuine whole-section equality, not an AE convention. -/
theorem testForm_zero_off_support (a p : M) (r : Fin 4) (φ : R4 → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφt : tsupport φ ⊆ (extChartAt I a).target)
    (hφQ : (extChartAt I a).symm '' tsupport φ ⊆ Q.baseSet (Q.indexAt p))
    {x : M} (hx : x ∉ (extChartAt I a).symm '' tsupport φ) :
    testForm Q a p r φ hφ hφc hφt hφQ x = 0 := by
  apply norm_eq_zero.mp
  apply image_eq_zero_of_notMem_tsupport (f := fun y => ‖testForm Q a p r φ hφ hφc hφt hφQ y‖)
  exact fun hs => hx (testForm_tsupport Q a p r φ hφ hφc hφt hφQ hs)

/-- Exact independent-frame conversion: Q need not equal the supplied frame t. -/
theorem testForm_otherFrame_component (a p : M) (r j : Fin 4) (φ : R4 → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφt : tsupport φ ⊆ (extChartAt I a).target)
    (hφQ : (extChartAt I a).symm '' tsupport φ ⊆ Q.baseSet (Q.indexAt p))
    (x : M) (t : MetricTangentCoframe g x) :
    testForm Q a p r φ hφ hφc hφt hφQ x
      ((t.toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1)) =
      modelTestPullback (I := I) a φ x *
        (((Q.coframe (Q.indexAt p) x).toContinuousLinearEquiv g)
          ((t.toContinuousLinearEquiv g).symm (EuclideanSpace.single j 1))) r := rfl

/-- The actual imaginary determinant perturbation is i times this real test;
its later Clifford action retains the independent one-half normalization. -/
theorem testForm_imaginary_apply (a p : M) (r : Fin 4) (φ : R4 → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφt : tsupport φ ⊆ (extChartAt I a).target)
    (hφQ : (extChartAt I a).symm '' tsupport φ ⊆ Q.baseSet (Q.indexAt p))
    (x : M) (X : TangentSpace I x) :
    imaginaryOneForm (testForm Q a p r φ hφ hφc hφt hφQ) x X =
      Complex.I * ((modelTestPullback (I := I) a φ x *
        (((Q.coframe (Q.indexAt p) x).toContinuousLinearEquiv g) X) r : ℝ) : ℂ) := rfl
/-- Exact whole-function coefficients in the actual metric Hermitian core,
with a real scalar column, before any outer cutoff is introduced. -/
theorem testForm_core_coordinates (a p : M) (r : Fin 4) (φ : R4 → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφt : tsupport φ ⊆ (extChartAt I a).target)
    (hφQ : (extChartAt I a).symm '' tsupport φ ⊆ Q.baseSet (Q.indexAt p)) (x : M) :
    (Q.complexCore.localTriv (Q.indexAt p)
      ⟨x,Q.fromRealForm (testForm Q a p r φ hφ hφc hφt hφQ) x⟩).2 =
        ((modelTestPullback (I := I) a φ x : ℝ) : ℂ) • EuclideanSpace.single r (1 : ℂ) := by
  ext j
  rw [Q.localTriv_fromRealForm, testForm_apply, ContinuousLinearEquiv.apply_symm_apply]
  by_cases h : j = r
  · subst j
    simp
  · simp [h, Ne.symm h]

end IndexTheory.Index.MetricRealCovectorTest4
