/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Statements.Section15
public import DifferentialGeometry.Geometry.Curvature.Product
public import DifferentialGeometry.Geometry.Curvature.DimensionOne.Flat
public import DifferentialGeometry.Geometry.Curvature.HighCurvatureModelWitnesses

/-!
# The finite-difference scalar test `prop:test` (Section 15)

This file formalizes the model data of Proposition `prop:test`
(`paper/generic-type-i.tex`, lines 16980--17000) and audits the statement
`PropTestStatement` of `GenericTypeI/Statements/Section15.lean`:

* a test pair `ScalarTestPair` and the positivity of its variance;
* the pure axial tensor `dx²` and the tangential tensor `g_S = 2 g_{S²}` of the
  round cylinder `S²_{√2} × ℝ`, with their values on the axial and tangential
  directions;
* the limiting two-column matrix `M₀` of the proof and its determinant `σ² > 0`;
* a formal refutation of `PropTestStatement` as written (the tensor `g_S` is an
  arbitrary `CylinderTensor 2`, so `g_S = 0` is allowed);
* the exact model-path computations `DR_{ḡ}(dx²) = 0` and
  `DR_{ḡ}(u g_S) = -u` for constant `u` (the constant-coefficient case of the
  manuscript's `-u - 2u''`);
* faithful corrected forms `PropTestStatementFixed` and
  `PropTestQuantitativeStatement`, stated but not proved here.

The remaining analytic core (the general axial linearized scalar-curvature
formula, the Fischer--Marsden adjoint identity and the quantitative perturbation
estimate) is not proved in this file; `the project notes` records exactly what is missing
and why.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.SpaceOfMetrics
open DifferentialGeometry.Tensor0SBundle
open scoped ENNReal Topology BigOperators Manifold ContDiff RealInnerProductSpace EuclideanSpace

namespace GenericTypeI

attribute [local instance] sphereMeasurableSpace sphereBorelSpace

def bumpFun (x : ℝ) : ℝ := Real.smoothTransition (1 - x ^ 2)

lemma bumpFun_contDiff : ContDiff ℝ ∞ bumpFun := by
  unfold bumpFun
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

def cylinderBump (p : Cylinder) : ℝ := bumpFun (axial p)

lemma cylinderBump_contMDiff : ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ cylinderBump := by
  have h : cylinderBump = bumpFun ∘ axial := rfl
  rw [h]
  exact bumpFun_contDiff.comp_contMDiff contMDiff_snd

lemma cylinderBump_nonneg (p : Cylinder) : 0 ≤ cylinderBump p :=
  Real.smoothTransition.nonneg _

lemma cylinderBump_ne_zero_iff (p : Cylinder) : cylinderBump p ≠ 0 ↔ |axial p| < 1 := by
  have h1 : cylinderBump p ≠ 0 ↔ 0 < 1 - axial p ^ 2 := by
    constructor
    · intro h
      by_contra hle
      exact h (Real.smoothTransition.zero_of_nonpos (not_lt.1 hle))
    · intro h hzero
      exact (ne_of_gt (Real.smoothTransition.pos_of_pos h)) hzero
  rw [h1, abs_lt]
  constructor
  · intro h; constructor <;> nlinarith [h]
  · intro h; nlinarith [h.1, h.2]

lemma cylinderBump_support : Function.support cylinderBump = {p : Cylinder | |axial p| < 1} := by
  ext p
  exact cylinderBump_ne_zero_iff p

lemma isCompact_cylinderSlab (R : ℝ) : IsCompact (cylinderSlab R) := by
  have hclosed : IsClosed (cylinderSlab R) := by
    have h : IsClosed {p : Cylinder | axial p ∈ Set.Icc (-R) R} :=
      isClosed_Icc.preimage continuous_snd
    simpa only [cylinderSlab, abs_le, Set.mem_Icc] using h
  have hsub : cylinderSlab R ⊆ (Set.univ : Set CylinderSphere) ×ˢ Set.Icc (-R) R := by
    intro p hp
    simp only [cylinderSlab, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, Set.mem_Icc,
      true_and] at hp ⊢
    exact abs_le.mp hp
  exact (isCompact_univ.prod isCompact_Icc).of_isClosed_subset hclosed hsub

lemma cylinderBump_hasCompactSupport : HasCompactSupport cylinderBump := by
  apply HasCompactSupport.of_support_subset_isCompact (K := cylinderSlab 1)
  · exact isCompact_cylinderSlab 1
  · intro p hp
    rw [cylinderBump_support] at hp
    simpa only [cylinderSlab, Set.mem_ofPred_eq] using (le_of_lt hp)

instance riemannianVolumeSphere_isOpenPosMeasure :
    (riemannianVolumeMeasure (I := 𝓡 2) (M := CylinderSphere) sphereMetric).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓡 2) (M := CylinderSphere) sphereMetric

instance sphereAreaMeasure_isOpenPosMeasure : sphereAreaMeasure.IsOpenPosMeasure := by
  exact MeasureTheory.Measure.isOpenPosMeasure_smul
    (μ := riemannianVolumeMeasure (I := 𝓡 2) (M := CylinderSphere) sphereMetric)
    (c := (ENNReal.ofReal (8 * Real.pi))⁻¹) (by
      simp only [ne_eq, ENNReal.inv_eq_zero]
      exact ENNReal.ofReal_ne_top)

instance gaussianReal_two_isOpenPosMeasure :
    (ProbabilityTheory.gaussianReal 0 2).IsOpenPosMeasure := by
  have h : (volume : Measure ℝ) ≪ ProbabilityTheory.gaussianReal 0 2 :=
    ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 (v := 2) (by norm_num)
  exact h.isOpenPosMeasure

instance cylinderGaussianMeasure_isOpenPosMeasure : cylinderGaussianMeasure.IsOpenPosMeasure := by
  rw [cylinderGaussianMeasure]
  infer_instance

lemma continuous_axial : Continuous (axial : Cylinder → ℝ) := by
  change Continuous (Prod.snd : CylinderSphere × ℝ → ℝ)
  exact continuous_snd

lemma cylinderBump_continuous : Continuous cylinderBump := by
  have h : Continuous (fun p : Cylinder => 1 - axial p ^ 2) :=
    continuous_const.sub (continuous_axial.pow 2)
  exact Real.smoothTransition.continuous.comp h

instance cylinderGaussianMeasure_isFiniteMeasureOnCompacts :
    IsFiniteMeasureOnCompacts cylinderGaussianMeasure where
  lt_top_of_isCompact _K _hK := by
    calc cylinderGaussianMeasure _K ≤ cylinderGaussianMeasure Set.univ :=
          measure_mono (subset_univ _)
      _ < (∞ : ℝ≥0∞) := by
          rw [cylinderGaussianMeasure_univ]
          exact ENNReal.one_lt_top

lemma cylinderBump_integrable : Integrable cylinderBump cylinderGaussianMeasure :=
  cylinderBump_continuous.integrable_of_hasCompactSupport (μ := cylinderGaussianMeasure)
    cylinderBump_hasCompactSupport

lemma integral_cylinderBump_pos : 0 < ∫ p, cylinderBump p ∂cylinderGaussianMeasure := by
  rw [integral_pos_iff_support_of_nonneg cylinderBump_nonneg cylinderBump_integrable]
  rw [cylinderBump_support]
  have hopen : IsOpen {p : Cylinder | |axial p| < 1} :=
    isOpen_lt (by simpa [axial] using continuous_snd.abs) continuous_const
  refine hopen.measure_pos cylinderGaussianMeasure ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, 0), ?_⟩
  simp only [Set.mem_ofPred_eq, axial, abs_zero]
  norm_num

noncomputable def testNormalizer : ℝ := (∫ p, cylinderBump p ∂cylinderGaussianMeasure)⁻¹

lemma testNormalizer_pos : 0 < testNormalizer :=
  inv_pos.2 integral_cylinderBump_pos

def testRho (p : Cylinder) : ℝ := testNormalizer * cylinderBump p

lemma testRho_smooth : ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ testRho := by
  unfold testRho
  exact contMDiff_const.mul cylinderBump_contMDiff

lemma testRho_nonneg (p : Cylinder) : 0 ≤ testRho p :=
  mul_nonneg testNormalizer_pos.le (cylinderBump_nonneg p)

lemma testRho_mass : ∫ p, testRho p ∂cylinderGaussianMeasure = 1 := by
  unfold testRho testNormalizer
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (ne_of_gt integral_cylinderBump_pos)

lemma testRho_support (p : Cylinder) (hp : testRho p ≠ 0) : |axial p| < 1 := by
  have hb : cylinderBump p ≠ 0 := by
    intro h
    exact hp (by simp [testRho, h])
  exact cylinderBump_ne_zero_iff p |>.1 hb

noncomputable def testScalarPair : ScalarTestPair where
  rho := testRho
  profile := axial
  rho_smooth := testRho_smooth
  rho_nonneg := testRho_nonneg
  rho_mass := testRho_mass
  support := testRho_support
  profile_eq := Or.inl (fun _ => rfl)

/-- The concrete signed-axis test pair `testScalarPair` (`P = x`) is axial and signed. -/
lemma testScalarPair_axial : IsAxialTest testScalarPair := by
  intro p q h
  simp only [testScalarPair, testRho, cylinderBump, bumpFun, h]

lemma testScalarPair_signed : IsSignedTest testScalarPair :=
  fun _ => rfl

/-- Regression: the signed-axis pair (`profile = x`) is REJECTED by `IsReflectedTest` because
`P = x` does not satisfy `P = x² - 2` (and `ψ = ρ(x - m)` is odd, not even). -/
theorem not_testScalarPair_reflected : ¬ IsReflectedTest testScalarPair := by
  intro h
  have h0 := h.2 (⟨EuclideanSpace.single 0 1, by simp⟩, (0 : ℝ))
  simp only [testScalarPair, axial] at h0
  norm_num at h0

/-- The concrete reflected-axis test pair with even density `testRho` and reflected profile
`P = x² - 2` (`paper/generic-type-i.tex`, line 16980). -/
noncomputable def testScalarPairReflected : ScalarTestPair where
  rho := testRho
  profile := fun p => axial p ^ 2 - 2
  rho_smooth := testRho_smooth
  rho_nonneg := testRho_nonneg
  rho_mass := testRho_mass
  support := testRho_support
  profile_eq := Or.inr (fun _ => rfl)

lemma testScalarPairReflected_axial : IsAxialTest testScalarPairReflected := by
  intro p q h
  simp only [testScalarPairReflected, testRho, cylinderBump, bumpFun, h]

/-- Both `ρ` and `P = x² - 2` of `testScalarPairReflected` satisfy `IsReflectedTest`, and both
tests `ρ` and `ψ = ρ(P - m)` are invariant under `(ω, x) ↦ (-ω, -x)`. -/
theorem testScalarPairReflected_reflected : IsReflectedTest testScalarPairReflected := by
  refine ⟨fun p => ?_, fun _ => rfl⟩
  simp only [testScalarPairReflected, testRho, cylinderBump, bumpFun, reflectedMap, axial]
  rw [neg_sq]

theorem testScalarPairReflected_rho_inv (p : Cylinder) :
    testScalarPairReflected.rho (reflectedMap p) = testScalarPairReflected.rho p :=
  testScalarPairReflected_reflected.1 p

theorem testScalarPairReflected_psi_inv (p : Cylinder) :
    testScalarPairReflected.psi (reflectedMap p) = testScalarPairReflected.psi p :=
  testScalarPairReflected_reflected.psi_invariant p

/-- Concrete non-vacuity witness for `IsEvenCutoffProfile`: `η(x) = smoothTransition ((4 - x²)/3)`
is smooth, even, valued in `[0, 1]`, equal to `1` on `[-1, 1]`, and `0` outside `(-2, 2)`. -/
def standardEvenCutoffProfile (x : ℝ) : ℝ :=
  Real.smoothTransition ((4 - x ^ 2) / 3)

theorem standardEvenCutoffProfile_isEvenCutoffProfile :
    IsEvenCutoffProfile standardEvenCutoffProfile := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold standardEvenCutoffProfile
    exact Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_id.pow 2)).div_const 3)
  · intro x
    simp [standardEvenCutoffProfile]
  · intro x
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro x hx
    apply Real.smoothTransition.one_of_one_le
    have h1 : x ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx]
    linarith
  · intro x hx
    apply Real.smoothTransition.zero_of_nonpos
    have h2 : 4 ≤ x ^ 2 := by
      rcases le_abs.mp hx with h | h <;> nlinarith
    linarith

lemma exists_axial_ne_of_isOpen {U : Set Cylinder} (hU : IsOpen U) (hne : U.Nonempty)
    (c : ℝ) : ∃ p ∈ U, axial p ≠ c := by
  obtain ⟨p, hp⟩ := hne
  by_cases hc : axial p = c
  · obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.mp (hU.mem_nhds hp)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hB
    refine ⟨(p.1, p.2 + ε / 2), hAB ⟨mem_of_mem_nhds hA, ?_⟩, ?_⟩
    · apply hball
      rw [Metric.mem_ball]
      rw [Real.dist_eq]
      have : p.2 + ε / 2 - p.2 = ε / 2 := by ring
      rw [this, abs_of_pos (by linarith)]
      linarith
    · simp only [axial]
      intro h
      have hp2 : p.2 = c := hc
      linarith
  · exact ⟨p, hp, hc⟩

lemma exists_axial_interval_subset {U : Set Cylinder} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ l u : ℝ, l < u ∧ ∀ t ∈ Set.Ioo l u, ∃ p ∈ U, axial p = t := by
  have hVopen : IsOpen (axial '' U) := by
    have h := (isOpenMap_snd (X := CylinderSphere) (Y := ℝ)) U hU
    have hax : (axial : Cylinder → ℝ) = Prod.snd := by funext p; rfl
    rw [hax]
    exact h
  have hVne : (axial '' U).Nonempty := hne.image axial
  obtain ⟨l, u, hlu, hI⟩ := hVopen.exists_Ioo_subset hVne
  exact ⟨l, u, hlu, fun t ht => hI ht⟩

lemma exists_profile_ne_of_isOpen (T : ScalarTestPair) {U : Set Cylinder}
    (hU : IsOpen U) (hne : U.Nonempty) (c : ℝ) :
    ∃ p ∈ U, T.profile p ≠ c := by
  rcases T.profile_eq with hP | hP
  · obtain ⟨l, u, hlu, hI⟩ := exists_axial_interval_subset hU hne
    let t1 := l + (u - l) / 3
    let t2 := l + 2 * (u - l) / 3
    have ht1 : t1 ∈ Set.Ioo l u := by
      constructor <;> dsimp only [t1] <;> linarith
    have ht2 : t2 ∈ Set.Ioo l u := by
      constructor <;> dsimp only [t2] <;> linarith
    obtain ⟨p1, hp1, hax1⟩ := hI t1 ht1
    obtain ⟨p2, hp2, hax2⟩ := hI t2 ht2
    by_contra h
    push Not at h
    have e1 : axial p1 = c := by
      have h1 := h p1 hp1
      rwa [hP p1] at h1
    have e2 : axial p2 = c := by
      have h2 := h p2 hp2
      rwa [hP p2] at h2
    have h12 : t1 = t2 := by rw [← hax1, ← hax2, e1, e2]
    dsimp only [t1, t2] at h12
    linarith
  · obtain ⟨l, u, hlu, hI⟩ := exists_axial_interval_subset hU hne
    let mid := (l + u) / 2
    let d := (u - l) / 4
    let t1 := mid - d
    let t2 := mid
    let t3 := mid + d
    have ht1 : t1 ∈ Set.Ioo l u := by
      constructor <;> dsimp only [t1, mid, d] <;> linarith
    have ht2 : t2 ∈ Set.Ioo l u := by
      constructor <;> dsimp only [t2, mid, d] <;> linarith
    have ht3 : t3 ∈ Set.Ioo l u := by
      constructor <;> dsimp only [t3, mid, d] <;> linarith
    obtain ⟨p1, hp1, hax1⟩ := hI t1 ht1
    obtain ⟨p2, hp2, hax2⟩ := hI t2 ht2
    obtain ⟨p3, hp3, hax3⟩ := hI t3 ht3
    by_contra h
    push Not at h
    have e1 : axial p1 ^ 2 - 2 = c := by
      have h1 := h p1 hp1
      rwa [hP p1] at h1
    have e2 : axial p2 ^ 2 - 2 = c := by
      have h2 := h p2 hp2
      rwa [hP p2] at h2
    have e3 : axial p3 ^ 2 - 2 = c := by
      have h3 := h p3 hp3
      rwa [hP p3] at h3
    have sq1 : t1 ^ 2 = c + 2 := by
      have h1 := e1
      rw [hax1] at h1
      linarith
    have sq2 : t2 ^ 2 = c + 2 := by
      have h2 := e2
      rw [hax2] at h2
      linarith
    have sq3 : t3 ^ 2 = c + 2 := by
      have h3 := e3
      rw [hax3] at h3
      linarith
    have h12 : t1 ^ 2 = t2 ^ 2 := by rw [sq1, sq2]
    have h23 : t2 ^ 2 = t3 ^ 2 := by rw [sq2, sq3]
    have hd : 0 < d := by dsimp only [d]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h12 with h12' | h12'
    · dsimp only [t1, t2] at h12'; linarith
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h23 with h23' | h23'
      · dsimp only [t2, t3] at h23'; linarith
      · linarith

/-- The variance `σ² = ∫ρ(P - m)² dμ̄` of a test pair is positive. This is the observation of
`paper/generic-type-i.tex`, line 17007: `P` is nonconstant on every open interval and `ρ` is
continuous, nonnegative and of mass one, so `ρ > 0` on a nonempty open set on which `P ≠ m`. -/
theorem scalarTestPair_variance_pos (T : ScalarTestPair) : 0 < T.variance := by
  let m := T.mean
  let f : Cylinder → ℝ := fun p => T.rho p * (T.profile p - m) ^ 2
  have hprofile_cont : Continuous T.profile := by
    rcases T.profile_eq with h | h
    · have hfun : T.profile = axial := funext h
      rw [hfun]
      exact continuous_axial
    · have hfun : T.profile = fun p => axial p ^ 2 - 2 := funext h
      rw [hfun]
      exact (continuous_axial.pow 2).sub continuous_const
  have hf_cont : Continuous f :=
    T.rho_smooth.continuous.mul ((hprofile_cont.sub continuous_const).pow 2)
  have hf_nonneg : ∀ p, 0 ≤ f p := by
    intro p
    exact mul_nonneg (T.rho_nonneg p) (sq_nonneg _)
  have hf_supp : Function.support f ⊆ cylinderSlab 1 := by
    intro p hp
    have hr : T.rho p ≠ 0 := by
      intro h0
      exact hp (by simp [f, h0])
    have hlt := T.support p hr
    simpa only [cylinderSlab, Set.mem_ofPred_eq] using le_of_lt hlt
  have hf_cs : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_cylinderSlab 1) hf_supp
  have hf_int : Integrable f cylinderGaussianMeasure :=
    hf_cont.integrable_of_hasCompactSupport (μ := cylinderGaussianMeasure) hf_cs
  have hUopen : IsOpen {p : Cylinder | 0 < T.rho p} :=
    isOpen_lt continuous_const T.rho_smooth.continuous
  have hUne : ({p : Cylinder | 0 < T.rho p} : Set Cylinder).Nonempty := by
    by_contra h
    have hzero : ∀ p, T.rho p = 0 := by
      intro p
      have hle : ¬ 0 < T.rho p := fun hp => h ⟨p, hp⟩
      exact le_antisymm (not_lt.1 hle) (T.rho_nonneg p)
    have hz : (∫ p, T.rho p ∂cylinderGaussianMeasure) = 0 := by
      simp [hzero]
    rw [T.rho_mass] at hz
    norm_num at hz
  obtain ⟨p0, hp0U, hp0ne⟩ := exists_profile_ne_of_isOpen T hUopen hUne m
  have hfp0 : 0 < f p0 := by
    have hr : 0 < T.rho p0 := hp0U
    have hsq : 0 < (T.profile p0 - m) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.2 hp0ne)
    exact mul_pos hr hsq
  have hVopen : IsOpen {p : Cylinder | 0 < f p} := isOpen_lt continuous_const hf_cont
  have hVne : ({p : Cylinder | 0 < f p} : Set Cylinder).Nonempty := ⟨p0, hfp0⟩
  have hVsub : {p : Cylinder | 0 < f p} ⊆ Function.support f :=
    fun p hp => ne_of_gt hp
  have hposV : 0 < cylinderGaussianMeasure {p : Cylinder | 0 < f p} :=
    hVopen.measure_pos cylinderGaussianMeasure hVne
  have hsupppos : 0 < cylinderGaussianMeasure (Function.support f) :=
    lt_of_lt_of_le hposV (measure_mono hVsub)
  change 0 < ∫ p, T.rho p * (T.profile p - T.mean) ^ 2 ∂cylinderGaussianMeasure
  exact (integral_pos_iff_support_of_nonneg hf_nonneg hf_int).2 hsupppos

@[simp] lemma tensor2Eval_zero (y : Cylinder) (v w : TangentSpace CylinderModel y) :
    tensor2Eval (0 : CylinderTensor 2) y v w = 0 := by
  simp [tensor2Eval]

lemma cylinderMetric_inner_vertical (p : Cylinder) :
    cylinderMetric.inner p (0, 1) (0, 1) = 1 := by
  have h := DifferentialGeometry.Geometry.Metric.roundCylinderMetric_inner
    (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (x := p) (v := (0, 1)) (w := (0, 1))
  have hzero : (DifferentialGeometry.Geometry.dIncl (n := 2) p.1)
      (0 : EuclideanSpace ℝ (Fin 2)) = 0 := map_zero _
  rw [hzero] at h
  simp only [inner_zero_left, mul_zero, zero_add] at h
  norm_num at h
  exact h

lemma tensor2Eval_metricTensorField_vertical (p : Cylinder) :
    tensor2Eval (metricTensorField (I := CylinderModel) cylinderMetric) p (0, 1) (0, 1) = 1 := by
  unfold tensor2Eval
  rw [metricTensorField_apply]
  simpa using cylinderMetric_inner_vertical p

lemma scalarTestFunctional_self (η : Cylinder → ℝ)
    (Q : SmoothRiemannianMetric CylinderModel Cylinder) :
    scalarTestFunctional η Q Q = 0 := by
  simp [scalarTestFunctional]

lemma twoTestMaximum_self (T : ScalarTestPair)
    (Q : SmoothRiemannianMetric CylinderModel Cylinder) :
    twoTestMaximum T Q Q = 0 := by
  simp [twoTestMaximum, scalarTestFunctional_self]

lemma l2NormTensor_zero : l2NormTensor (0 : CylinderTensor 2) = 0 := by
  rw [l2NormTensor, l2NormTensorOn]
  have h : (fun x : Cylinder => normSq0S (I := CylinderModel) cylinderMetric x 2
      ((0 : CylinderTensor 2) x)) = fun _ => 0 := by
    funext x
    exact (normSq0S_eq_zero_iff (I := CylinderModel) cylinderMetric x 2 _).2 rfl
  rw [h]
  simp

/-- Regression test on the canonical `timeTranslationCoeff`: when `G = Q = cylinderMetric`,
the cut-off metric difference `w = χ (G - Q)` vanishes identically, so
`timeTranslationCoeff χ hχ cylinderMetric cylinderMetric = 0`. This rules out the earlier
unconstrained `LemScalarStoppedTimesStatement` counterexample where arbitrary nonzero `a` was
admitted for `G = Q = cylinderMetric`. -/
theorem timeTranslationCoeff_self_eq_zero (χ : Cylinder → ℝ)
    (hχ : ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ χ)
    (Q : SmoothRiemannianMetric CylinderModel Cylinder) :
    timeTranslationCoeff χ hχ Q Q = 0 := by
  unfold timeTranslationCoeff cutoffDiffTensor l2InnerTensor
  have hsub : metricTensorField (I := CylinderModel) Q -
      metricTensorField (I := CylinderModel) Q = 0 := sub_self _
  rw [hsub]
  have hz : ∀ x : Cylinder,
      tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) χ hχ (0 : CylinderTensor 2) x = 0 := by
    intro x
    change χ x • (0 : Tensor0SSpace 2 CylinderModel x) = 0
    exact smul_zero (χ x)
  have h0 : ∀ x : Cylinder,
      inner0S (I := CylinderModel) cylinderMetric x 2
        (tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) χ hχ (0 : CylinderTensor 2) x)
        (cylinderSphereTensor x) = 0 := by
    intro x
    rw [hz x]
    unfold inner0S
    exact LinearMap.map_zero₂ _ _
  simp_rw [h0]
  simp

lemma cylinderMetric_derivNorm_tendsto :
    ∀ (k : ℕ), k ≤ 2 → ∀ η : ℝ, 0 < η → ∀ᶠ _j : ℕ in atTop,
      CheegerGromovCompactness.metricDerivNormSupOn (I := CylinderModel) (M := Cylinder)
        (axialTube 1 1 1) k cylinderMetric cylinderMetric cylinderMetric ≤ η := by
  intro k _hk η hη
  rw [CheegerGromovCompactness.metricDerivNormSupOn_self]
  exact Eventually.of_forall (fun _ => le_of_lt hη)

lemma axialOneForm_apply (p : Cylinder) (v : TangentSpace CylinderModel p) :
    axialOneForm p (fun _ : Fin 1 => v) = mvfderiv CylinderModel axial p v := by
  rw [axialOneForm, DifferentialGeometry.Geometry.Operator.duSec_apply,
    DifferentialGeometry.Geometry.Operator.differential1FormFun_apply_eq_mvfderiv]
  rfl

lemma tensor2Eval_sub (A B : CylinderTensor 2) (p : Cylinder)
    (v w : TangentSpace CylinderModel p) :
    tensor2Eval (A - B) p v w = tensor2Eval A p v w - tensor2Eval B p v w := rfl

lemma tensor2Eval_metricTensorField (A : CylinderTensor 2) (p : Cylinder)
    (v w : TangentSpace CylinderModel p)
    (hA : A = metricTensorField (I := CylinderModel) cylinderMetric) :
    tensor2Eval A p v w = cylinderMetric.inner p v w := by
  subst hA
  unfold tensor2Eval
  rw [metricTensorField_apply]
  rfl

lemma mvfderiv_axial_axialUnitVec (p : Cylinder) :
    mvfderiv CylinderModel axial p (axialUnitVec p) = 1 := by
  unfold axialUnitVec
  change mfderiv CylinderModel 𝓘(ℝ, ℝ) (Prod.snd : Cylinder → ℝ) p
    (((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) : TangentSpace CylinderModel p) = 1
  rw [mfderiv_snd]
  rfl

lemma mvfderiv_axial_horizontalVec (p : Cylinder) (v : TangentSpace (𝓡 2) p.1) :
    mvfderiv CylinderModel axial p (horizontalVec p v) = 0 := by
  unfold horizontalVec
  change mfderiv CylinderModel 𝓘(ℝ, ℝ) (Prod.snd : Cylinder → ℝ) p
    ((v, (0 : ℝ)) : TangentSpace CylinderModel p) = 0
  rw [mfderiv_snd]
  rfl

lemma tensor2Eval_cylinderDx2Tensor (p : Cylinder)
    (v w : TangentSpace CylinderModel p) :
    tensor2Eval cylinderDx2Tensor p v w =
      mvfderiv CylinderModel axial p v * mvfderiv CylinderModel axial p w := by
  unfold tensor2Eval cylinderDx2Tensor
  rw [tensor0SFieldProduct_apply, Tensor0SSpace.product_apply]
  have h1 : (![v, w] ∘ Fin.castAdd 1) = (fun _ : Fin 1 => v) := by
    funext i
    fin_cases i
    rfl
  have h2 : (![v, w] ∘ Fin.natAdd 1) = (fun _ : Fin 1 => w) := by
    funext i
    fin_cases i
    rfl
  rw [h1, h2, axialOneForm_apply, axialOneForm_apply]

lemma tensor2Eval_cylinderDx2Tensor_vertical (p : Cylinder) :
    tensor2Eval cylinderDx2Tensor p (axialUnitVec p) (axialUnitVec p) = 1 := by
  rw [tensor2Eval_cylinderDx2Tensor, mvfderiv_axial_axialUnitVec]
  ring

lemma cylinderSphereTensor_add_dx2 :
    cylinderSphereTensor + cylinderDx2Tensor =
      metricTensorField (I := CylinderModel) cylinderMetric := by
  unfold cylinderSphereTensor
  abel

lemma tensor2Eval_cylinderSphereTensor_vertical (p : Cylinder) :
    tensor2Eval cylinderSphereTensor p (axialUnitVec p) (axialUnitVec p) = 0 := by
  unfold cylinderSphereTensor
  rw [tensor2Eval_sub, tensor2Eval_metricTensorField _ _ _ _ rfl,
    tensor2Eval_cylinderDx2Tensor_vertical]
  exact sub_eq_zero.2 (tensor2Eval_metricTensorField_vertical p)

lemma tensor2Eval_cylinderSphereTensor_tangential (p : Cylinder)
    (v w : TangentSpace (𝓡 2) p.1) :
    tensor2Eval cylinderSphereTensor p (horizontalVec p v) (horizontalVec p w) =
      sphereMetric.inner p.1 v w := by
  unfold cylinderSphereTensor
  rw [tensor2Eval_sub, tensor2Eval_metricTensorField _ _ _ _ rfl,
    tensor2Eval_cylinderDx2Tensor, mvfderiv_axial_horizontalVec,
    mvfderiv_axial_horizontalVec]
  simp only [mul_zero, sub_zero]
  rw [cylinderMetric, DifferentialGeometry.Geometry.Metric.roundCylinderMetric_inner]
  simp only [sphereMetric, DifferentialGeometry.scaleMetric_inner,
    DifferentialGeometry.Geometry.roundMetric_inner, horizontalVec]
  ring


/-! ## The limiting two-column matrix of the proof -/

def propTestLimitMatrix (T : ScalarTestPair) (P'' : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(-1 : ℝ), -(T.mean) - 2 * P''; 0, -(T.variance)]

lemma propTestLimitMatrix_det (T : ScalarTestPair) (P'' : ℝ) :
    (propTestLimitMatrix T P'').det = T.variance := by
  simp [propTestLimitMatrix, Matrix.det_fin_two]

def propTestLimitMatrixInv (T : ScalarTestPair) (P'' : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(-1 : ℝ), (T.mean + 2 * P'') / T.variance; 0, -(1 / T.variance)]

lemma propTestLimitMatrix_mul_inv (T : ScalarTestPair) (P'' : ℝ) :
    propTestLimitMatrix T P'' * propTestLimitMatrixInv T P'' = 1 := by
  have hσ : T.variance ≠ 0 := ne_of_gt (scalarTestPair_variance_pos T)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [propTestLimitMatrix, propTestLimitMatrixInv, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp [hσ]
  all_goals ring

lemma propTestLimitMatrix_inv_mul (T : ScalarTestPair) (P'' : ℝ) :
    propTestLimitMatrixInv T P'' * propTestLimitMatrix T P'' = 1 := by
  have hσ : T.variance ≠ 0 := ne_of_gt (scalarTestPair_variance_pos T)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [propTestLimitMatrix, propTestLimitMatrixInv, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp [hσ]
  all_goals ring

lemma propTestLimitMatrix_inv_eq (T : ScalarTestPair) (P'' : ℝ) :
    (propTestLimitMatrix T P'')⁻¹ = propTestLimitMatrixInv T P'' :=
  Matrix.inv_eq_right_inv (propTestLimitMatrix_mul_inv T P'')

/-! ## Reflected and quantitative forms of `prop:test` -/

/-- Regression test on the canonical `PropTestStatement`: `cylinderSphereTensor` is nonzero on
every horizontal sphere tangent vector (its tangential evaluation equals `sphereMetric.inner`),
so `Csharp = 0` cannot agree with `cylinderSphereTensor`, ruling out the earlier `g_S = C♯ = 0`
counterexample. -/
theorem cylinderSphereTensor_ne_zero (p : Cylinder) (v : TangentSpace (𝓡 2) p.1) (hv : v ≠ 0) :
    tensor2Eval cylinderSphereTensor p (horizontalVec p v) (horizontalVec p v) ≠ 0 := by
  rw [tensor2Eval_cylinderSphereTensor_tangential]
  exact (sphereMetric.pos p.1 v hv).ne'

/-! ## Growing-tensor regression for compact-slab `L²` norms and `IsL2Tensor` -/

private noncomputable def cylSphereONB (y : CylinderSphere) :
    Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) y) :=
  let b := Classical.choose (Tensor0SBundle.exists_orthonormal_basis
    (I := 𝓡 2) sphereMetric y)
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 2) y) = 2 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2
    exact finrank_euclideanSpace_fin
  b.reindex (finCongr hdim)

private lemma cylSphereONB_orthonormal (y : CylinderSphere) (i j : Fin 2) :
    sphereMetric.inner y (cylSphereONB y i) (cylSphereONB y j) =
      if i = j then (1 : ℝ) else 0 := by
  have hbON := Classical.choose_spec (Tensor0SBundle.exists_orthonormal_basis
    (I := 𝓡 2) sphereMetric y)
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 2) y) = 2 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2
    exact finrank_euclideanSpace_fin
  simpa [cylSphereONB] using hbON ((finCongr hdim).symm i) ((finCongr hdim).symm j)

private def cylFrameEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3 where
  toFun := Sum.elim (fun i => Fin.succ i) (fun _ => 0)
  invFun := fun i => Fin.cases (Sum.inr 0) (fun j => Sum.inl j) i
  left_inv s := by
    rcases s with i | j
    · simp
    · simp [Fin.eq_zero j]
  right_inv i := by refine Fin.cases ?_ ?_ i <;> simp

private noncomputable def cylONB (p : Cylinder) :
    Module.Basis (Fin 3) ℝ (TangentSpace CylinderModel p) :=
  ((cylSphereONB p.1).prod (Module.Basis.singleton (Fin 1) ℝ)).reindex cylFrameEquiv

private lemma cylONB_zero (p : Cylinder) :
    cylONB p 0 = axialUnitVec p := by
  unfold cylONB axialUnitVec
  erw [Module.Basis.reindex_apply]
  change ((cylSphereONB p.1).prod (Module.Basis.singleton (Fin 1) ℝ)) (Sum.inr 0) = _
  refine Prod.ext ?_ ?_
  · simp
    rfl
  · simp

private lemma cylONB_succ (p : Cylinder) (i : Fin 2) :
    cylONB p i.succ = horizontalVec p (cylSphereONB p.1 i) := by
  unfold cylONB horizontalVec
  erw [Module.Basis.reindex_apply]
  change ((cylSphereONB p.1).prod (Module.Basis.singleton (Fin 1) ℝ)) (Sum.inl i) = _
  ext <;> simp

private lemma cylONB_orthonormal (p : Cylinder) (i j : Fin 3) :
    cylinderMetric.inner p (cylONB p i) (cylONB p j) = if i = j then (1 : ℝ) else 0 := by
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases ?_ (fun j' => ?_) j
    · rw [cylONB_zero]
      simp only [↓reduceIte]
      exact cylinderMetric_inner_vertical p
    · rw [cylONB_zero, cylONB_succ]
      have hne : (0 : Fin 3) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      simp only [hne, ↓reduceIte]
      have h0 := DifferentialGeometry.Geometry.Metric.roundCylinderMetric_inner
        (E := EuclideanSpace ℝ (Fin 3)) (n := 2) p (axialUnitVec p)
        (horizontalVec p (cylSphereONB p.1 j'))
      change (DifferentialGeometry.Geometry.Metric.roundCylinderMetric
        (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner p (axialUnitVec p)
        (horizontalVec p (cylSphereONB p.1 j')) = 0
      rw [h0]
      simp only [axialUnitVec, horizontalVec, mul_zero, add_zero]
      have hz : DifferentialGeometry.Geometry.dIncl p.1 (0 : TangentSpace (𝓡 2) p.1) = 0 :=
        map_zero _
      change 2 * inner ℝ (DifferentialGeometry.Geometry.dIncl p.1 (0 : TangentSpace (𝓡 2) p.1))
        _ = 0
      rw [hz, inner_zero_left, mul_zero]
  · refine Fin.cases ?_ (fun j' => ?_) j
    · rw [cylONB_succ, cylONB_zero]
      have hne : i'.succ ≠ (0 : Fin 3) := Fin.succ_ne_zero i'
      simp only [hne, ↓reduceIte]
      have h0 := DifferentialGeometry.Geometry.Metric.roundCylinderMetric_inner
        (E := EuclideanSpace ℝ (Fin 3)) (n := 2) p
        (horizontalVec p (cylSphereONB p.1 i')) (axialUnitVec p)
      change (DifferentialGeometry.Geometry.Metric.roundCylinderMetric
        (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner p
        (horizontalVec p (cylSphereONB p.1 i')) (axialUnitVec p) = 0
      rw [h0]
      simp only [axialUnitVec, horizontalVec, zero_mul, add_zero]
      have hz : DifferentialGeometry.Geometry.dIncl p.1 (0 : TangentSpace (𝓡 2) p.1) = 0 :=
        map_zero _
      change 2 * inner ℝ _
        (DifferentialGeometry.Geometry.dIncl p.1 (0 : TangentSpace (𝓡 2) p.1)) = 0
      rw [hz, inner_zero_right, mul_zero]
    · rw [cylONB_succ, cylONB_succ]
      have h1 : cylinderMetric.inner p (horizontalVec p (cylSphereONB p.1 i'))
          (horizontalVec p (cylSphereONB p.1 j')) =
          sphereMetric.inner p.1 (cylSphereONB p.1 i') (cylSphereONB p.1 j') := by
        have h0 := DifferentialGeometry.Geometry.Metric.roundCylinderMetric_inner
          (E := EuclideanSpace ℝ (Fin 3)) (n := 2) p
          (horizontalVec p (cylSphereONB p.1 i')) (horizontalVec p (cylSphereONB p.1 j'))
        change (DifferentialGeometry.Geometry.Metric.roundCylinderMetric
          (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner p
          (horizontalVec p (cylSphereONB p.1 i')) (horizontalVec p (cylSphereONB p.1 j')) = _
        rw [h0, sphereMetric, scaleMetric_inner, DifferentialGeometry.Geometry.roundMetric_inner]
        simp [horizontalVec]
      rw [h1, cylSphereONB_orthonormal]
      simp

private def fin2ToProd3 : (Fin 2 → Fin 3) ≃ Fin 3 × Fin 3 where
  toFun f := (f 0, f 1)
  invFun q := ![q.1, q.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv q := by rcases q with ⟨a, b⟩; rfl

/-- The pointwise squared norm `|g_S|²_ḡ` of `cylinderSphereTensor` equals `2` everywhere on the
cylinder. -/
theorem normSq0S_cylinderSphereTensor (p : Cylinder) :
    normSq0S (I := CylinderModel) cylinderMetric p 2 (cylinderSphereTensor p) = 2 := by
  let B := cylONB p
  have hinv := Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := CylinderModel)
    cylinderMetric B (cylONB_orthonormal p)
  rw [Tensor0SBundle.normSq0S_identity_eq_sum_sq (I := CylinderModel) cylinderMetric p 2 B hinv]
  have hterm : ∀ idx : Fin 2 → Fin 3,
      Tensor0SBundle.component0S B (cylinderSphereTensor p) idx ^ 2 =
      if (idx 0 = 1 ∧ idx 1 = 1) ∨ (idx 0 = 2 ∧ idx 1 = 2) then (1 : ℝ) else 0 := by
    intro idx
    have heq : (fun r : Fin 2 => B (idx r)) = ![B (idx 0), B (idx 1)] := by
      funext r; fin_cases r <;> rfl
    change (cylinderSphereTensor p (fun r => B (idx r))) ^ 2 = _
    rw [heq]
    change (tensor2Eval cylinderSphereTensor p (B (idx 0)) (B (idx 1))) ^ 2 = _
    have eval_ij : ∀ a b : Fin 3,
        tensor2Eval cylinderSphereTensor p (B a) (B b) =
        if (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 2) then (1 : ℝ) else 0 := by
      intro a b
      refine Fin.cases ?_ (fun a' => ?_) a
      · rw [cylONB_zero]
        have hax : tensor2Eval cylinderSphereTensor p (axialUnitVec p) (B b) = 0 := by
          unfold cylinderSphereTensor tensor2Eval
          simp only [ContMDiffSection.coe_sub, Pi.sub_apply, sub_apply]
          have h1 : metricTensorField (I := CylinderModel) cylinderMetric p
              ![axialUnitVec p, B b] = (B b).2 := by
            rw [metricTensorField_apply]
            have h0 := DifferentialGeometry.Geometry.Metric.roundCylinderMetric_inner
              (E := EuclideanSpace ℝ (Fin 3)) (n := 2) p (axialUnitVec p) (B b)
            change (DifferentialGeometry.Geometry.Metric.roundCylinderMetric
              (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner p (axialUnitVec p) (B b) = (B b).2
            rw [h0]
            simp only [axialUnitVec, one_mul]
            have hz : DifferentialGeometry.Geometry.dIncl p.1 (0 : TangentSpace (𝓡 2) p.1) = 0 :=
              map_zero _
            change 2 * inner ℝ
              (DifferentialGeometry.Geometry.dIncl p.1 (0 : TangentSpace (𝓡 2) p.1)) _ +
              (B b).2 = (B b).2
            rw [hz, inner_zero_left, mul_zero, zero_add]
          have h2 : cylinderDx2Tensor p ![axialUnitVec p, B b] = (B b).2 := by
            change tensor2Eval cylinderDx2Tensor p (axialUnitVec p) (B b) = _
            rw [tensor2Eval_cylinderDx2Tensor]
            have h1' : mvfderiv CylinderModel axial p (axialUnitVec p) = 1 := by
              change mfderiv CylinderModel 𝓘(ℝ, ℝ) (Prod.snd : Cylinder → ℝ) p
                (axialUnitVec p) = 1
              rw [mfderiv_snd]; rfl
            have h2' : mvfderiv CylinderModel axial p (B b) = (B b).2 := by
              change mfderiv CylinderModel 𝓘(ℝ, ℝ) (Prod.snd : Cylinder → ℝ) p (B b) = (B b).2
              rw [mfderiv_snd]; rfl
            rw [h1', h2', one_mul]
          linarith
        rw [hax]; simp
      · refine Fin.cases ?_ (fun b' => ?_) b
        · rw [cylONB_succ, cylONB_zero]
          have hax : tensor2Eval cylinderSphereTensor p
              (horizontalVec p (cylSphereONB p.1 a')) (axialUnitVec p) = 0 := by
            unfold cylinderSphereTensor tensor2Eval
            simp only [ContMDiffSection.coe_sub, Pi.sub_apply, sub_apply]
            have h1 : metricTensorField (I := CylinderModel) cylinderMetric p
                ![horizontalVec p (cylSphereONB p.1 a'), axialUnitVec p] = 0 := by
              rw [metricTensorField_apply]
              have h0 := DifferentialGeometry.Geometry.Metric.roundCylinderMetric_inner
                (E := EuclideanSpace ℝ (Fin 3)) (n := 2) p
                (horizontalVec p (cylSphereONB p.1 a')) (axialUnitVec p)
              change (DifferentialGeometry.Geometry.Metric.roundCylinderMetric
                (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner p
                (horizontalVec p (cylSphereONB p.1 a')) (axialUnitVec p) = 0
              rw [h0]
              simp only [horizontalVec, axialUnitVec, zero_mul, add_zero]
              have hz : DifferentialGeometry.Geometry.dIncl p.1 (0 : TangentSpace (𝓡 2) p.1) = 0 :=
                map_zero _
              change 2 * inner ℝ _
                (DifferentialGeometry.Geometry.dIncl p.1 (0 : TangentSpace (𝓡 2) p.1)) = 0
              rw [hz, inner_zero_right, mul_zero]
            have h2 : cylinderDx2Tensor p
                ![horizontalVec p (cylSphereONB p.1 a'), axialUnitVec p] = 0 := by
              change tensor2Eval cylinderDx2Tensor p (horizontalVec p (cylSphereONB p.1 a'))
                (axialUnitVec p) = 0
              rw [tensor2Eval_cylinderDx2Tensor]
              have h1' : mvfderiv CylinderModel axial p
                  (horizontalVec p (cylSphereONB p.1 a')) = 0 := by
                change mfderiv CylinderModel 𝓘(ℝ, ℝ) (Prod.snd : Cylinder → ℝ) p
                  (horizontalVec p (cylSphereONB p.1 a')) = 0
                rw [mfderiv_snd]; rfl
              rw [h1', zero_mul]
            linarith
          rw [hax]; simp
        · rw [cylONB_succ, cylONB_succ]
          rw [tensor2Eval_cylinderSphereTensor_tangential, cylSphereONB_orthonormal]
          fin_cases a' <;> fin_cases b' <;> simp
    rw [eval_ij]
    split_ifs <;> norm_num
  have he : (∑ idx : Fin 2 → Fin 3,
        Tensor0SBundle.component0S B (cylinderSphereTensor p) idx ^ 2) =
      ∑ q : Fin 3 × Fin 3,
        if (q.1 = 1 ∧ q.2 = 1) ∨ (q.1 = 2 ∧ q.2 = 2) then (1 : ℝ) else 0 :=
    Fintype.sum_equiv fin2ToProd3 _ _ (fun idx => hterm idx)
  rw [he, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three]
  norm_num

/-- The exponentially growing smooth tensor `C♯ = exp(x²) g_S` from the whole-cylinder
nonintegrability counterexample. -/
noncomputable def growingSphereTensor : CylinderTensor 2 :=
  tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞))
    (fun p : Cylinder => Real.exp (axial p ^ 2))
    (Real.contDiff_exp.comp (contDiff_id.pow 2) |>.comp_contMDiff
      (contMDiff_snd (I := 𝓡 2) (J := 𝓘(ℝ, ℝ)) (n := ∞)))
    cylinderSphereTensor

/-- Regression 1a: on every compact cylindrical slab `cylinderSlab R` (`1 ≤ R`), the growing
tensor `C♯ = exp(x²) g_S` has strictly positive `L²(slab)` distance from `g_S` (it cannot
degenerate to `0` by Bochner nonintegrability). -/
theorem growingSphereTensor_slab_diff_norm_pos (R : ℝ) (hR : 1 ≤ R) :
    0 < l2NormTensorOn (cylinderSlab R) (growingSphereTensor - cylinderSphereTensor) := by
  unfold l2NormTensorOn
  apply Real.sqrt_pos.mpr
  have hfun : (fun x : Cylinder => normSq0S (I := CylinderModel) cylinderMetric x 2
      ((growingSphereTensor - cylinderSphereTensor) x)) =
      fun x : Cylinder => (Real.exp (axial x ^ 2) - 1) ^ 2 * 2 := by
    funext x
    have hsub : (growingSphereTensor - cylinderSphereTensor) x =
        (Real.exp (axial x ^ 2) - 1) • cylinderSphereTensor x := by
      change Real.exp (axial x ^ 2) • cylinderSphereTensor x - cylinderSphereTensor x = _
      rw [sub_smul, one_smul]
    rw [hsub, normSq0S_smul, normSq0S_cylinderSphereTensor]
  rw [hfun]
  have hcont : Continuous (fun x : Cylinder => (Real.exp (axial x ^ 2) - 1) ^ 2 * 2) :=
    (((Real.continuous_exp.comp (continuous_axial.pow 2)).sub continuous_const).pow 2).mul
      continuous_const
  have hint : IntegrableOn (fun x : Cylinder => (Real.exp (axial x ^ 2) - 1) ^ 2 * 2)
      (cylinderSlab R) cylinderGaussianMeasure :=
    hcont.continuousOn.integrableOn_compact (isCompact_cylinderSlab R)
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun x => by positivity) hint]
  have hsub_open : {p : Cylinder | (1 / 2 : ℝ) < axial p ∧ axial p < 1} ⊆
      Function.support (fun x : Cylinder => (Real.exp (axial x ^ 2) - 1) ^ 2 * 2) ∩
        cylinderSlab R := by
    intro p hp
    refine ⟨?_, ?_⟩
    · simp only [Function.mem_support, ne_eq]
      have hpos : 0 < Real.exp (axial p ^ 2) - 1 := by
        have hsq : (0 : ℝ) < axial p ^ 2 := by nlinarith [hp.1]
        linarith [Real.one_lt_exp_iff.mpr hsq]
      positivity
    · simp only [cylinderSlab, Set.mem_ofPred_eq, abs_le]
      constructor <;> linarith [hp.1, hp.2]
  have hopen : IsOpen {p : Cylinder | (1 / 2 : ℝ) < axial p ∧ axial p < 1} :=
    (isOpen_lt continuous_const continuous_axial).inter
      (isOpen_lt continuous_axial continuous_const)
  have hne : ({p : Cylinder | (1 / 2 : ℝ) < axial p ∧ axial p < 1}).Nonempty :=
    ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, 3 / 4), by simp [axial]; norm_num⟩
  exact lt_of_lt_of_le (hopen.measure_pos cylinderGaussianMeasure hne) (measure_mono hsub_open)

/-- Regression 1b: on every compact cylindrical slab `cylinderSlab R` (`1 ≤ R`), the remainder
`r = -exp(x²) g_S` has strictly positive `L²(slab)` norm. -/
theorem neg_growingSphereTensor_slab_norm_pos (R : ℝ) (hR : 1 ≤ R) :
    0 < l2NormTensorOn (cylinderSlab R) (-growingSphereTensor) := by
  unfold l2NormTensorOn
  apply Real.sqrt_pos.mpr
  have hfun : (fun x : Cylinder => normSq0S (I := CylinderModel) cylinderMetric x 2
      ((-growingSphereTensor) x)) =
      fun x : Cylinder => (Real.exp (axial x ^ 2)) ^ 2 * 2 := by
    funext x
    have hneg : (-growingSphereTensor) x =
        (-Real.exp (axial x ^ 2)) • cylinderSphereTensor x := by
      change -(Real.exp (axial x ^ 2) • cylinderSphereTensor x) = _
      rw [neg_smul]
    rw [hneg, normSq0S_smul, neg_sq, normSq0S_cylinderSphereTensor]
  rw [hfun]
  have hcont : Continuous (fun x : Cylinder => (Real.exp (axial x ^ 2)) ^ 2 * 2) :=
    ((Real.continuous_exp.comp (continuous_axial.pow 2)).pow 2).mul continuous_const
  have hint : IntegrableOn (fun x : Cylinder => (Real.exp (axial x ^ 2)) ^ 2 * 2)
      (cylinderSlab R) cylinderGaussianMeasure :=
    hcont.continuousOn.integrableOn_compact (isCompact_cylinderSlab R)
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun x => by positivity) hint]
  have hsub_open : {p : Cylinder | |axial p| < 1} ⊆
      Function.support (fun x : Cylinder => (Real.exp (axial x ^ 2)) ^ 2 * 2) ∩
        cylinderSlab R := by
    intro p hp
    refine ⟨?_, ?_⟩
    · simp only [Function.mem_support, ne_eq]
      positivity
    · simp only [cylinderSlab, Set.mem_ofPred_eq]
      exact le_trans (le_of_lt hp) hR
  have hopen : IsOpen {p : Cylinder | |axial p| < 1} :=
    isOpen_lt continuous_axial.abs continuous_const
  have hne : ({p : Cylinder | |axial p| < 1}).Nonempty :=
    ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, 0), by simp [axial]⟩
  exact lt_of_lt_of_le (hopen.measure_pos cylinderGaussianMeasure hne) (measure_mono hsub_open)

/-- Regression 1c: the growing tensor `exp(x²) g_S` fails global `L²(dμ̄)` integrability
(`¬ IsL2Tensor growingSphereTensor`), so the finite-energy space `IsL2Tensor` / `IsH1Tensor`
rejects it cleanly. -/
theorem not_isL2Tensor_growingSphereTensor : ¬ IsL2Tensor growingSphereTensor := by
  intro hint
  unfold IsL2Tensor at hint
  have hfun : (fun x : Cylinder => normSq0S (I := CylinderModel) cylinderMetric x 2
      (growingSphereTensor x)) =
      fun x : Cylinder => 2 * Real.exp (2 * axial x ^ 2) := by
    funext x
    change normSq0S (I := CylinderModel) cylinderMetric x 2
      (Real.exp (axial x ^ 2) • cylinderSphereTensor x) = _
    rw [normSq0S_smul, normSq0S_cylinderSphereTensor, ← Real.exp_nat_mul]
    ring_nf
  rw [hfun] at hint
  have hfin : (∫⁻ p : Cylinder, ENNReal.ofReal (2 * Real.exp (2 * p.2 ^ 2))
      ∂cylinderGaussianMeasure) < ⊤ := by
    have h := hint.hasFiniteIntegral
    have hcongr : (fun p : Cylinder => ‖2 * Real.exp (2 * p.2 ^ 2)‖ₑ) =
        fun p : Cylinder => ENNReal.ofReal (2 * Real.exp (2 * p.2 ^ 2)) := by
      funext p
      exact Real.enorm_eq_ofReal (by positivity)
    change (∫⁻ p : Cylinder, ‖2 * Real.exp (2 * p.2 ^ 2)‖ₑ ∂cylinderGaussianMeasure) < ⊤ at h
    rwa [hcongr] at h
  have hprod : (∫⁻ p : Cylinder, ENNReal.ofReal (2 * Real.exp (2 * p.2 ^ 2))
      ∂cylinderGaussianMeasure) =
      ∫⁻ x : ℝ, ENNReal.ofReal (2 * Real.exp (2 * x ^ 2))
        ∂ProbabilityTheory.gaussianReal 0 2 := by
    rw [cylinderGaussianMeasure, MeasureTheory.lintegral_prod]
    · simp only [MeasureTheory.lintegral_const, sphereAreaMeasure_univ, mul_one]
    · exact (ENNReal.continuous_ofReal.comp
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_snd.pow 2))))).measurable.aemeasurable
  rw [hprod, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 (by norm_num : (2 : NNReal) ≠ 0),
    MeasureTheory.lintegral_withDensity_eq_lintegral_mul] at hfin
  · have hlower : ∀ x : ℝ,
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi * 2))⁻¹) ≤
          ProbabilityTheory.gaussianPDF 0 2 x * ENNReal.ofReal (2 * Real.exp (2 * x ^ 2)) := by
      intro x
      rw [ProbabilityTheory.gaussianPDF,
        ← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)]
      apply ENNReal.ofReal_le_ofReal
      rw [ProbabilityTheory.gaussianPDFReal_def]
      simp only [NNReal.coe_ofNat, sub_zero]
      have hpos : 0 < (Real.sqrt (2 * Real.pi * 2))⁻¹ := by positivity
      have hexp : 1 ≤ Real.exp (-(x ^ 2) / (2 * 2)) * (2 * Real.exp (2 * x ^ 2)) := by
        have h1 : Real.exp (-(x ^ 2) / (2 * 2)) * Real.exp (2 * x ^ 2) =
            Real.exp (7 / 4 * x ^ 2) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have h2 : 1 ≤ Real.exp (7 / 4 * x ^ 2) := Real.one_le_exp (by positivity)
        nlinarith
      nlinarith
    have hinf : (⊤ : ℝ≥0∞) ≤
        ∫⁻ x : ℝ, ProbabilityTheory.gaussianPDF 0 2 x *
          ENNReal.ofReal (2 * Real.exp (2 * x ^ 2)) ∂volume := by
      calc (⊤ : ℝ≥0∞)
          = ENNReal.ofReal ((Real.sqrt (2 * Real.pi * 2))⁻¹) * volume (Set.univ : Set ℝ) := by
            rw [Real.volume_univ, ENNReal.mul_top]
            exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        _ = ∫⁻ _x : ℝ, ENNReal.ofReal ((Real.sqrt (2 * Real.pi * 2))⁻¹) ∂volume := by
            rw [MeasureTheory.lintegral_const]
        _ ≤ ∫⁻ x : ℝ, ProbabilityTheory.gaussianPDF 0 2 x *
              ENNReal.ofReal (2 * Real.exp (2 * x ^ 2)) ∂volume :=
            MeasureTheory.lintegral_mono hlower
    exact not_lt_of_ge hinf hfin
  · exact ProbabilityTheory.measurable_gaussianPDF 0 2
  · exact (ENNReal.continuous_ofReal.comp
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.pow 2))))).measurable

/-- The reflected-quotient form of `prop:test`: in addition to axiality, the test density must be
even under the deck involution. -/
def PropTestStatementReflected : Prop :=
  ∀ T : ScalarTestPair, IsAxialTest T → IsReflectedTest T → PropTestCore T

/-- The quantitative form of `prop:test` (`paper/generic-type-i.tex`, lines 17037--17060) on any
compact cylindrical slab `cylinderSlab R` (`1 ≤ R`): there are `ε₀ > 0` and `C < ∞`, depending on
`(T, R)`, such that for metrics within `ε₀` of `ḡ` in `C²` and `C♯` within `ε₀` of `g_S` in
`L²(cylinderSlab R, dμ̄)`, every decomposition `G - Q = a C♯ + b dx² + q P g_S + r` on
`cylinderSlab R` satisfies
`|a| + |q| ≤ C (max_η |∫η(R(G) - R(Q))| + ‖r‖_{L²(slab)} + ω |b|)`. -/
def PropTestQuantitativeCore (T : ScalarTestPair) : Prop :=
  ∀ R : ℝ, 1 ≤ R →
    ∃ (ε0 C : ℝ), 0 < ε0 ∧ 0 < C ∧
      ∀ (Q G : SmoothRiemannianMetric CylinderModel Cylinder) (Csharp : CylinderTensor 2)
        (a b q : ℝ) (r : CylinderTensor 2),
        cylinderC2Distance Q + cylinderC2Distance G ≤ ε0 →
        l2NormTensorOn (cylinderSlab R) (Csharp - cylinderSphereTensor) ≤ ε0 →
        DecomposesOn (cylinderSlab R) (fun y => T.profile y) G Q Csharp
          cylinderDx2Tensor cylinderSphereTensor a b q r →
        |a| + |q| ≤ C * (twoTestMaximum T Q G + l2NormTensorOn (cylinderSlab R) r +
          (cylinderC2Distance Q + cylinderC2Distance G) * |b|)

/-- The product-cover quantitative form of `prop:test`. -/
def PropTestQuantitativeStatement : Prop :=
  ∀ T : ScalarTestPair, IsAxialTest T → PropTestQuantitativeCore T

/-- The reflected-quotient quantitative form of `prop:test`. -/
def PropTestQuantitativeStatementReflected : Prop :=
  ∀ T : ScalarTestPair, IsAxialTest T → IsReflectedTest T → PropTestQuantitativeCore T

/-! ## Exact linearized scalar curvature on the model cylinder -/

/-- The scalar curvature of the round `√2`-sphere factor is `1` (the metric is the unit round
metric scaled by `2`, so `Ric = (1/2) g_S` and `R = 1`). -/
lemma sphereMetric_scalar_eq_one (q : CylinderSphere) :
    metricScalarAt (I := 𝓡 2) (M := CylinderSphere) sphereMetric q = 1 := by
  have h := DifferentialGeometry.Geometry.Curvature.metricScalarAt_scaledRoundSphere_eq
    (E := EuclideanSpace ℝ (Fin 3)) (n := 2) 2 (by norm_num) (by norm_num) q
  have h' : metricScalarAt (I := 𝓡 2) (M := CylinderSphere) sphereMetric q = 2 - 1 := by
    simpa [sphereMetric] using h
  rw [h']
  norm_num

/-- The scalar curvature of the model cylinder is `1`, the sum of the scalar curvatures of the
round sphere factor and the flat line factor. -/
lemma cylinderMetric_scalar_eq_one (p : Cylinder) :
    metricScalarAt (I := CylinderModel) (M := Cylinder) cylinderMetric p = 1 := by
  have h := DifferentialGeometry.Geometry.Curvature.metricScalarAt_roundCylinderModel_eq_one p
  simpa [cylinderMetric] using h

/-- The product path `g_t = g_S + (1+t) dx²` of the cylinder, scaling the axial line factor.
Its derivative at `t = 0` is the pure axial tensor `dx²` (`paper/generic-type-i.tex`, line
17010: "The parallel tensor `dx^2` has zero scalar variation"). -/
noncomputable def cylinderDx2Path (t : ℝ) :
    SmoothRiemannianMetric CylinderModel Cylinder :=
  sphereMetric.prod
    (scaleMetric (max (1 + t) (1 / 2))
      (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
      (euclideanMetric (E := ℝ)))

/-- The scalar curvature is constant along `cylinderDx2Path`, because the line factor is flat
and scaling it does not affect the scalar curvature of the product. -/
lemma metricScalarAt_cylinderDx2Path (t : ℝ) (p : Cylinder) :
    metricScalarAt (I := CylinderModel) (M := Cylinder) (cylinderDx2Path t) p = 1 := by
  rw [cylinderDx2Path,
    DifferentialGeometry.Geometry.Curvature.metricScalarAt_productMetric]
  have hline : metricScalarAt (I := 𝓘(ℝ, ℝ)) (M := ℝ)
      (scaleMetric (max (1 + t) (1 / 2))
        (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
        (euclideanMetric (E := ℝ))) p.2 = 0 := by
    rw [DifferentialGeometry.Geometry.Curvature.metricScalarAt_scaleMetric]
    rw [DifferentialGeometry.Geometry.Curvature.metricScalarAt_eq_zero_of_finrank_le_one
      (E := ℝ) (I := 𝓘(ℝ, ℝ)) (M := ℝ) (g := euclideanMetric) (by simp) p.2]
    ring
  rw [sphereMetric_scalar_eq_one p.1, hline]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The inner product along `cylinderDx2Path`: the line factor is multiplied by `1 + t`, so the
derivative of the metric at `t = 0` is the axial tensor `dx²`. -/
lemma cylinderDx2Path_inner (t : ℝ) (ht : -(1 / 2 : ℝ) ≤ t) (p : Cylinder)
    (v w : TangentSpace CylinderModel p) :
    (cylinderDx2Path t).inner p v w =
      cylinderMetric.inner p v w + t * tensor2Eval cylinderDx2Tensor p v w := by
  rw [cylinderDx2Path, SmoothRiemannianMetric.prod_inner]
  rw [DifferentialGeometry.scaleMetric_inner]
  rw [show max (1 + t) (1 / 2) = 1 + t from max_eq_left (by linarith)]
  rw [sphereMetric, DifferentialGeometry.scaleMetric_inner,
    DifferentialGeometry.Geometry.roundMetric_inner]
  rw [cylinderMetric, DifferentialGeometry.Geometry.Metric.roundCylinderMetric_inner]
  rw [tensor2Eval_cylinderDx2Tensor]
  have hv : mvfderiv CylinderModel axial p v = v.2 := by
    change mfderiv CylinderModel 𝓘(ℝ, ℝ) (Prod.snd : Cylinder → ℝ) p v = v.2
    rw [mfderiv_snd]
    rfl
  have hw : mvfderiv CylinderModel axial p w = w.2 := by
    change mfderiv CylinderModel 𝓘(ℝ, ℝ) (Prod.snd : Cylinder → ℝ) p w = w.2
    rw [mfderiv_snd]
    rfl
  rw [hv, hw, DifferentialGeometry.euclideanMetric_inner]
  rw [Real.inner_apply]
  ring

attribute [-instance] RCLike.toInnerProductSpaceReal in
/-- Exact linearized scalar curvature in the axial direction: differentiating the scalar
curvature of the cylinder along the path whose velocity is `dx²` gives `0`. This is the
`DR_{ḡ}(dx²) = 0` computation of `paper/generic-type-i.tex`, line 17010. -/
lemma hasDerivAt_metricScalarAt_cylinderDx2Path (p : Cylinder) :
    HasDerivAt (fun t : ℝ => metricScalarAt (I := CylinderModel) (M := Cylinder)
      (cylinderDx2Path t) p) 0 0 := by
  have h : (fun t : ℝ => metricScalarAt (I := CylinderModel) (M := Cylinder)
      (cylinderDx2Path t) p) = fun _ => 1 := by
    funext t
    exact metricScalarAt_cylinderDx2Path t p
  rw [h]
  exact hasDerivAt_const (c := (1 : ℝ)) (x := (0 : ℝ))

/-- The product path `g_t = (1 + t u) g_S + dx²`, scaling the round sphere factor by `1 + t u`
for a constant `u`. Its derivative at `t = 0` is `u g_S`. -/
noncomputable def cylinderUgSPath (u t : ℝ) :
    SmoothRiemannianMetric CylinderModel Cylinder :=
  (scaleMetric (max (1 + t * u) (1 / 2))
    (lt_of_lt_of_le (by norm_num) (le_max_right _ _)) sphereMetric).prod
    (euclideanMetric (E := ℝ))

/-- The scalar curvature along `cylinderUgSPath` is `(1 + t u)⁻¹`, the scalar curvature of the
scaled sphere factor. -/
lemma metricScalarAt_cylinderUgSPath (u t : ℝ) (p : Cylinder) :
    metricScalarAt (I := CylinderModel) (M := Cylinder) (cylinderUgSPath u t) p =
      (max (1 + t * u) (1 / 2))⁻¹ := by
  rw [cylinderUgSPath, DifferentialGeometry.Geometry.Curvature.metricScalarAt_productMetric]
  rw [DifferentialGeometry.Geometry.Curvature.metricScalarAt_scaleMetric,
    sphereMetric_scalar_eq_one, mul_one]
  rw [DifferentialGeometry.Geometry.Curvature.metricScalarAt_eq_zero_of_finrank_le_one
    (E := ℝ) (I := 𝓘(ℝ, ℝ)) (M := ℝ) (g := euclideanMetric) (by simp) p.2]
  ring

lemma eventually_half_le_one_add_mul (u : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, (1 / 2 : ℝ) ≤ 1 + t * u := by
  have hcont : Continuous (fun t : ℝ => 1 + t * u) := by continuity
  have hmem : (1 / 2 : ℝ) < (fun t : ℝ => 1 + t * u) 0 := by norm_num
  have hs : Set.Ioi (1 / 2 : ℝ) ∈ 𝓝 ((fun t : ℝ => 1 + t * u) 0) :=
    isOpen_Ioi.mem_nhds hmem
  exact (hcont.continuousAt.eventually_mem hs).mono (fun t ht => le_of_lt ht)

attribute [-instance] RCLike.toInnerProductSpaceReal in
/-- Auxiliary one-variable derivative lemma, stated with the canonical `ℝ`-module structure;
the local instance removal avoids a conflicting `RCLike` path in the type of `HasDerivAt`. -/
lemma hasDerivAt_one_add_mul_local (u : ℝ) :
    HasDerivAt (fun t : ℝ => 1 + t * u) u 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t * u) u 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const u
  have h := (hasDerivAt_const (c := (1 : ℝ)) (x := (0 : ℝ))).add h1
  convert h using 1
  ring

attribute [-instance] RCLike.toInnerProductSpaceReal in
/-- Auxiliary one-variable derivative lemma for the reciprocal of `1 + t u`. -/
lemma hasDerivAt_inv_one_add_mul_local (u : ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t * u)⁻¹) (-u) 0 := by
  have h := (hasDerivAt_one_add_mul_local u).inv (by norm_num : (1 + (0 : ℝ) * u) ≠ 0)
  convert h using 1
  field_simp
  ring

/-- Exact linearized scalar curvature for a **constant** multiple of `g_S`: differentiating the
scalar curvature along the path whose velocity is `u g_S` gives `-u`. This is only the
constant-coefficient special case; it does **not** prove the manuscript's general axial formula
`DR_{ḡ}(u g_S) = -u - 2u''` for smooth axial `u(x)` (`paper/generic-type-i.tex`, line 17010),
whose `-2u''` term is absent here because `u'' = 0` for constant `u`. -/
lemma hasDerivAt_metricScalarAt_cylinderUgSPath (u : ℝ) (p : Cylinder) :
    HasDerivAt (fun t : ℝ => metricScalarAt (I := CylinderModel) (M := Cylinder)
      (cylinderUgSPath u t) p) (-u) 0 := by
  refine HasDerivAt.congr_of_eventuallyEq
    (f := fun t : ℝ => (1 + t * u)⁻¹)
    (f₁ := fun t : ℝ =>
      metricScalarAt (I := CylinderModel) (M := Cylinder) (cylinderUgSPath u t) p)
    (hasDerivAt_inv_one_add_mul_local u) ?_
  filter_upwards [eventually_half_le_one_add_mul u] with t ht
  rw [metricScalarAt_cylinderUgSPath, max_eq_left ht]


/-! ## Elementary algebraic properties of the test functionals -/

/-- The maximum of the two scalar test functionals is nonnegative. -/
lemma twoTestMaximum_nonneg (T : ScalarTestPair)
    (Q G : SmoothRiemannianMetric CylinderModel Cylinder) :
    0 ≤ twoTestMaximum T Q G :=
  le_trans (abs_nonneg _) (le_max_left _ _)

/-- Evaluation of a sum of symmetric two-tensors is the sum of the evaluations. -/
@[simp] lemma tensor2Eval_add (A B : CylinderTensor 2) (p : Cylinder)
    (v w : TangentSpace CylinderModel p) :
    tensor2Eval (A + B) p v w = tensor2Eval A p v w + tensor2Eval B p v w := by
  simp [tensor2Eval]

/-- Evaluation of a scalar multiple of a symmetric two-tensor. -/
@[simp] lemma tensor2Eval_smul (c : ℝ) (A : CylinderTensor 2) (p : Cylinder)
    (v w : TangentSpace CylinderModel p) :
    tensor2Eval (c • A) p v w = c * tensor2Eval A p v w := by
  simp [tensor2Eval]

/-- Evaluation of a function multiple of a symmetric two-tensor. -/
@[simp] lemma tensor2Eval_smulByFun (φ : Cylinder → ℝ)
    (hφ : ContMDiff CylinderModel 𝓘(ℝ, ℝ) ∞ φ) (A : CylinderTensor 2) (p : Cylinder)
    (v w : TangentSpace CylinderModel p) :
    tensor2Eval (tensor0SFieldSmulByFun (n := (∞ : WithTop ℕ∞)) φ hφ A) p v w =
      φ p * tensor2Eval A p v w := by
  simp [tensor2Eval]

/-- Evaluation of the limit tensor `b dx² + ℓ P g_S`. -/
lemma tensor2Eval_propTestLimitTensor (T : ScalarTestPair) (b ℓ : ℝ) (p : Cylinder)
    (v w : TangentSpace CylinderModel p) :
    tensor2Eval (propTestLimitTensor T b ℓ) p v w =
      b * tensor2Eval cylinderDx2Tensor p v w +
        (ℓ * T.profile p) * tensor2Eval cylinderSphereTensor p v w := by
  simp [propTestLimitTensor]

/-- The `L²` norm on any subset is homogeneous under scalar multiplication. -/
lemma l2NormTensorOn_smul (K : Set Cylinder) (c : ℝ) (A : CylinderTensor 2) :
    l2NormTensorOn K (c • A) = |c| * l2NormTensorOn K A := by
  rw [l2NormTensorOn]
  have h : (fun x : Cylinder => normSq0S (I := CylinderModel) cylinderMetric x 2
      ((c • A) x)) = fun x => c ^ 2 * normSq0S (I := CylinderModel) cylinderMetric x 2 (A x) := by
    funext x
    rw [ContMDiffSection.coe_smul, Pi.smul_apply, normSq0S_smul]
  rw [h, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  rw [l2NormTensorOn]

/-- The `L²` norm is homogeneous under scalar multiplication. -/
lemma l2NormTensor_smul (c : ℝ) (A : CylinderTensor 2) :
    l2NormTensor (c • A) = |c| * l2NormTensor A :=
  l2NormTensorOn_smul Set.univ c A


/-! ## Integrability of the test densities -/

lemma integrable_testRho (T : ScalarTestPair) :
    Integrable T.rho cylinderGaussianMeasure :=
  integrable_of_integral_eq_one T.rho_mass

/-- On the support of `ρ` (where `|x| < 1`) the profile `P = x` or `P = x² - 2` is bounded by
`3`. -/
lemma abs_profile_le_three (T : ScalarTestPair) (p : Cylinder) (hp : T.rho p ≠ 0) :
    |T.profile p| ≤ 3 := by
  have hx : |axial p| < 1 := T.support p hp
  rcases T.profile_eq with h | h
  · rw [h]
    linarith [abs_nonneg (axial p), le_of_lt hx]
  · rw [h]
    have h2 : axial p ^ 2 < 1 := by nlinarith [abs_lt.1 hx]
    have h3 : |axial p ^ 2 - 2| ≤ 3 := by
      rw [abs_le]
      constructor <;> nlinarith
    exact h3

/-- The product `ρ P` is integrable, because `ρ` is integrable and `P` is bounded on the support
of `ρ`. -/
lemma integrable_testRho_mul_profile (T : ScalarTestPair) :
    Integrable (fun p => T.rho p * T.profile p) cylinderGaussianMeasure := by
  have hcont : Continuous (fun p => T.rho p * T.profile p) :=
    T.rho_smooth.continuous.mul T.profile_smooth.continuous
  have hdom : Integrable (fun p => 3 * T.rho p) cylinderGaussianMeasure :=
    (integrable_testRho T).const_mul 3
  refine hdom.mono (hcont.aestronglyMeasurable (μ := cylinderGaussianMeasure)) ?_
  filter_upwards with p
  by_cases hp : T.rho p = 0
  · simp [hp]
  · have hle := abs_profile_le_three T p hp
    have hr : 0 ≤ T.rho p := T.rho_nonneg p
    have h3 : 0 ≤ 3 * T.rho p := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hr, Real.norm_eq_abs, abs_of_nonneg h3]
    nlinarith

/-- The test `ψ = ρ(P - m)` has mean zero, `∫ ψ dμ̄ = 0` (used in the limiting matrix of
`paper/generic-type-i.tex:17017–17022`). -/
lemma integral_psi (T : ScalarTestPair) :
    ∫ p, T.psi p ∂cylinderGaussianMeasure = 0 := by
  have h1 : Integrable (fun p => T.rho p * T.profile p) cylinderGaussianMeasure :=
    integrable_testRho_mul_profile T
  have h2 : Integrable (fun p => T.mean * T.rho p) cylinderGaussianMeasure :=
    (integrable_testRho T).const_mul T.mean
  have hsub : (fun p => T.psi p) =
      fun p => T.rho p * T.profile p - T.mean * T.rho p := by
    funext p
    simp only [ScalarTestPair.psi]
    ring
  rw [hsub, integral_sub h1 h2]
  have hm : (∫ p, T.rho p * T.profile p ∂cylinderGaussianMeasure) = T.mean := rfl
  rw [hm, integral_const_mul, T.rho_mass]
  ring

/-- The product `ρ (P - m)²` is integrable against `cylinderGaussianMeasure`. -/
lemma integrable_testRho_mul_sq_sub_mean (T : ScalarTestPair) :
    Integrable (fun p => T.rho p * (T.profile p - T.mean) ^ 2)
      cylinderGaussianMeasure := by
  have hcont : Continuous (fun p => T.rho p * (T.profile p - T.mean) ^ 2) :=
    T.rho_smooth.continuous.mul ((T.profile_smooth.continuous.sub continuous_const).pow 2)
  have hsupp : Function.support (fun p => T.rho p * (T.profile p - T.mean) ^ 2) ⊆
      cylinderSlab 1 := by
    intro p hp
    have hr : T.rho p ≠ 0 := fun h0 => hp (by simp [h0])
    simpa only [cylinderSlab, Set.mem_ofPred_eq] using le_of_lt (T.support p hr)
  exact hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_cylinderSlab 1) hsupp)

/-- The normalized early shape test `ψ_i = -T.psi / T.variance` has Gaussian mean zero
(`paper/generic-type-i.tex:14156`). -/
lemma integral_psiNormalized (T : ScalarTestPair) :
    ∫ p, T.psiNormalized p ∂cylinderGaussianMeasure = 0 := by
  have hrew : (fun p => T.psiNormalized p) = fun p => -(T.variance)⁻¹ * T.psi p := by
    funext p
    simp only [ScalarTestPair.psiNormalized]
    ring
  rw [hrew, integral_const_mul, integral_psi T, mul_zero]

/-- The normalized early shape test `T.psiNormalized` has exact shape response coefficient `+1`
(`paper/generic-type-i.tex:14152--14156`), both at the level of `propTestLimitMatrix` and in
integral form against `-(P - 2 P'')`. -/
theorem scalarTestPair_psiNormalized_response_eq_one (T : ScalarTestPair) (P'' : ℝ) :
    -(propTestLimitMatrix T P'' 1 1) / T.variance = 1 ∧
    (∫ p, T.psiNormalized p ∂cylinderGaussianMeasure = 0) ∧
    (∫ p, T.psiNormalized p * (-(T.profile p) - 2 * P'')
      ∂cylinderGaussianMeasure = 1) := by
  have hvar : T.variance ≠ 0 := ne_of_gt (scalarTestPair_variance_pos T)
  refine ⟨?_, integral_psiNormalized T, ?_⟩
  · change -(-T.variance) / T.variance = 1
    rw [neg_neg, div_self hvar]
  · have hpsi_int : Integrable T.psi cylinderGaussianMeasure := by
      have hsub : T.psi = fun p => T.rho p * T.profile p - T.mean * T.rho p := by
        funext p
        simp only [ScalarTestPair.psi]
        ring
      rw [hsub]
      exact (integrable_testRho_mul_profile T).sub ((integrable_testRho T).const_mul T.mean)
    have hrew : (fun p => T.psiNormalized p * (-(T.profile p) - 2 * P'')) =
        fun p => (T.variance)⁻¹ * (T.rho p * (T.profile p - T.mean) ^ 2 +
          (T.mean + 2 * P'') * T.psi p) := by
      funext p
      simp only [ScalarTestPair.psiNormalized, ScalarTestPair.psi]
      ring
    rw [hrew, integral_const_mul,
      integral_add (integrable_testRho_mul_sq_sub_mean T)
        (hpsi_int.const_mul (T.mean + 2 * P'')),
      integral_const_mul, integral_psi T, mul_zero, add_zero]
    change (T.variance)⁻¹ * T.variance = 1
    exact inv_mul_cancel₀ hvar

end GenericTypeI
