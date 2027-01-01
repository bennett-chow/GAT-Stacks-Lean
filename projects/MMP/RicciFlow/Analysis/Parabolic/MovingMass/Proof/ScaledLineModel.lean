/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.MovingMass.Proof.Helpers.Scaling
import RicciFlow.Analysis.Parabolic.MovingMass.ConsumerStatement

/-! A genuinely nonidentity action in the original one-dimensional physical completions. -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.TensorMetric
open scoped ContDiff ENNReal Manifold Topology
namespace Pro.MovingMass
open Pro.MovingHodge Yuan.MovingSourceTrace
universe uE uH uM
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type uM} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance physicalMeasurable : MeasurableSpace M := borel M
private local instance physicalBorel : BorelSpace M := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- A nonzero smooth compact covector has strictly positive physical L² mass. -/
theorem nativeCore_mass_pos (h : SmoothRiemannianMetric I M)
    (u : SmoothCcTensor h 0 1) (x : M) (hx : nativeCoreCovector h u x ≠ 0) :
    0 < ∫ y, covPair h y (nativeCoreCovector h u y) (nativeCoreCovector h u y)
      ∂riemannianVolumeMeasure I M h := by
  let := riemannianVolumeMeasure_isOpenPosMeasure h
  have hc : Continuous (fun y => covPair h y
      (nativeCoreCovector h u y) (nativeCoreCovector h u y)) := by
    convert u.continuous_inner_self using 1
    funext y
    exact (nativeTensorInner_covPair h y _ _).symm
  apply integral_pos_of_integrable_nonneg_nonzero hc
    (nativeCore_covPair_integrable h u u) (fun y => covPair_nonneg h y _) (x := x)
  rw [← physicalCovectorMetricData_inner]
  exact ne_of_gt ((physicalCovectorMetricData h x).inner_pos_of_ne_zero hx)

/-- Pointwise nonvanishing survives the actual physical completion map. -/
theorem nativeInteriorL2Map_ne_zero (h : SmoothRiemannianMetric I M)
    (Ω : Set M) (u : interiorCore h Ω 0 1) (x : M)
    (hx : nativeCoreCovector h u.val x ≠ 0) :
    nativeInteriorL2Map h Ω u ≠ 0 := by
  intro hz
  have hp := nativeCore_mass_pos h u.val x hx
  rw [← nativeCore_inner] at hp
  have hz' : (u.val : TensorL2 0 1 h) = 0 := congrArg Subtype.val hz
  rw [hz', inner_zero_left] at hp
  exact lt_irrefl _ hp

namespace Models
/-- A fixed compact nonzero line profile supported strictly inside the domain. -/
def lineBump : ContDiffBump (0 : ℝ) where
  rIn := 1/4
  rOut := 1/2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The actual original cotangent field uses the identity covector on the real line. -/
def lineCovector : CovectorField 𝓘(ℝ, ℝ) ℝ :=
  fun x => lineBump x • ContinuousLinearMap.id ℝ ℝ

/-- Smoothness uses the original trivial tangent bundle topology. -/
theorem lineCovector_smooth : CovSmooth lineCovector := by
  intro x
  rw [contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  simp only [lineCovector, hom_trivializationAt_apply,
    ContinuousLinearMap.inCoordinates, TangentBundle.symmL_model_space,
    Bundle.Trivial.fiberBundle_trivializationAt',
    Bundle.Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_comp]
  apply (((lineBump.contDiff.smul contDiff_const).contMDiff :
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ →L[ℝ] ℝ) ∞
        (fun y => lineBump y • ContinuousLinearMap.id ℝ ℝ)) x).congr_of_eventuallyEq
  filter_upwards with y
  ext
  rfl

/-- Actual nonzero support, not a substituted domain, lies in the compact inner ball. -/
theorem lineCovector_support :
    covectorSupport lineCovector ⊆ Metric.closedBall (0 : ℝ) (1/2) := by
  change covectorSupport lineCovector ⊆ Metric.closedBall (0 : ℝ) lineBump.rOut
  rw [← lineBump.tsupport_eq]
  apply closure_mono
  intro x hx
  change lineBump x ≠ 0
  intro hz
  apply hx
  simp only [lineCovector, hz, zero_smul]
  rfl

/-- The same support is a compact subset of the original open interval. -/
theorem lineCovector_compact : IsCompact (covectorSupport lineCovector) :=
  (isCompact_closedBall (0 : ℝ) (1/2)).of_isClosed_subset
    isClosed_closure lineCovector_support

/-- The physical line completion contains a genuinely nonzero element. -/
theorem line_native_nonzero :
    ∃ f : nativeDomainL2 (euclideanMetric (E := ℝ)) (Ioo (-1 : ℝ) 1) 0 1, f ≠ 0 := by
  let h := euclideanMetric (E := ℝ)
  let u := compactTensor h lineCovector lineCovector_smooth lineCovector_compact
  have hu : closure {x | u.toSection x ≠ 0} ⊆ Ioo (-1 : ℝ) 1 := by
    rw [← nativeCore_support_eq, nativeCore_compactTensor]
    intro x hx
    have hb := lineCovector_support hx
    simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hb
    constructor <;> linarith [le_abs_self x, neg_le_abs x]
  refine ⟨nativeInteriorL2Map h _ ⟨u, hu⟩, nativeInteriorL2Map_ne_zero h _ _ 0 ?_⟩
  rw [nativeCore_compactTensor]
  intro hz
  have hv := congrArg (fun a : ℝ →L[ℝ] ℝ => a 1) hz
  have hb : lineBump 0 = 1 := lineBump.one_of_mem_closedBall (by
    simp only [Metric.mem_closedBall, dist_self]; exact le_of_lt lineBump.rIn_pos)
  change lineBump 0 * 1 = 0 at hv
  rw [hb, one_mul] at hv
  exact one_ne_zero hv

/-- All coefficient factors are derived from the native volume-scaling formula. -/
theorem scaledLine_coefficients :
    let h := euclideanMetric (E := ℝ)
    let g := scaleMetric (4 : ℝ) (by norm_num) h
    ∀ x, density h g x = 2 ∧
      (∀ α, covCoefficient h g x α = (1/2 : ℝ) • α) ∧
      (∀ v, vecCoefficient h g x v = (8 : ℝ) • v) := by
  intro h g x
  refine ⟨?_, ?_, ?_⟩
  · norm_num [g, density_scale, Module.finrank_self]
  · intro α
    norm_num [g, covCoefficient_scale, Module.finrank_self]
  · intro v
    norm_num [g, vecCoefficient_scale, Module.finrank_self]

/-- The whole scaled-line model has produced L² and H¹₀ maps and nontrivial native mass. -/
theorem scaledLineConsumer : ScaledLineConsumer := by
  let h := euclideanMetric (E := ℝ)
  let g := scaleMetric (4 : ℝ) (by norm_num) h
  let Ω : Set ℝ := Ioo (-1) 1
  have hc : IsCompact (closure Ω) := by
    rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact isCompact_Icc
  have ha : ∀ x α, covCoefficient h g x α = (1/2 : ℝ) • α :=
    fun x => (scaledLine_coefficients x).2.1
  refine ⟨scaledLine_coefficients, ?_, ?_⟩
  · obtain ⟨A, hA, hAi⟩ := l2Multiplier h g Ω isOpen_Ioo hc
    have hAs := l2Action_eq_smul h g Ω (1/2) ha A hA
    refine ⟨A, hA, hAi, ?_, ?_⟩
    · intro f
      refine ⟨hAs f, ?_⟩
      apply A.injective
      rw [A.apply_symm_apply, map_smul, hAs, smul_smul]
      norm_num
    · obtain ⟨f, hf⟩ := line_native_nonzero
      refine ⟨f, hf, ?_⟩
      intro he
      have hh := hAs f
      rw [he] at hh
      have he' : (1 - (1/2 : ℝ)) • f = 0 := by
        rw [sub_smul, one_smul, ← hh, sub_self]
      exact hf ((smul_eq_zero.mp he').resolve_left (by norm_num))
  · intro ι hι
    obtain ⟨A, A₁, hA, _, hcom, _⟩ := h10Multiplier h g Ω isOpen_Ioo hc ι hι
    refine ⟨A₁, ?_⟩
    intro v
    have he := (hcom v).trans (l2Action_eq_smul h g Ω (1/2) ha A hA (ι v))
    refine ⟨hι.2.1 ?_, he⟩
    rw [map_smul]
    exact he

end Models
end Pro.MovingMass
