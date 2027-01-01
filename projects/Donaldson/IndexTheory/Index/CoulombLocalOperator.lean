import IndexTheory.Index.CoulombChartExtension
import IndexTheory.Index.PushedPhysicalReverse
import IndexTheory.Index.HermitianSectionNestedCutoff
import IndexTheory.Index.CoulombCutoffEnergy4
import IndexTheory.Index.ActualCoulombFinitePartition4
import Mathlib.Tactic.Linter

/-!
# P7a: the local Coulomb operator on a chart, and the physical size of chart-supported forms

For a chart `a`, a spin-frame point `b` and a cutoff `η` supported in both, there is one first-order
operator `firstOrder P Z` on `ℝ⁴` with smooth compactly supported coefficients that computes the
pulled-back fixed-frame value of `(δ, d⁺)(ρ α)` from the spin-frame chart vector of `ρ α`, for
every cutoff `ρ` supported in `tsupport η` (`exists_local_operator`).

For forms `β` with `η • β = β`, Codex's `physicalSize` is then bounded by the Euclidean L² norms
of `firstOrder P Z` applied to the chart vector and of the chart vector itself
(`exists_physicalSize_le`).
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.CoulombLocalOperator
open ActualCoulombCoefficientRegularity4 ActualCoulombChartFormula4 ActualCoulombZeroChart4
open FixedFrameCoulomb4 MetricCovectorFiniteFrame4 MetricCovectorFrameCoordinates4 Spin4.ChartCoefficients4
  FirstOrderGraphMollification CoefficientExtension CoulombCutoffSupport4
open Bundle Set Filter DifferentialGeometry MetricComplexCotangent MeasureTheory
  MetricComplexTwoForm4 Spin4 Spin4.VariationWeitzenbock4
open CovectorChartZeroExtension4 HermitianSectionChartL2 DifferentialGeometry.Analysis.Sobolev.Chart
open CoulombChartExtension PushedPhysicalReverse
open ActualCoulombFinitePartition4 CoulombCutoffEnergy4 CoulombCutoffCommutator4
  ActualCoulombFrameFormula4 CovectorCoordinateNorm4 MetricCotangentL2Real
  Spin4.ConnectionH1Comparison4 HermitianSectionL2 SmoothRealCodifferential4 SmoothDPlus4
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
local notation "R4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {κ : Type*} (Q : MetricCoframeCover g κ)

/-- **P7a.** One smooth compactly supported first-order chart operator computes the pulled-back
fixed-frame value of `(δ, d⁺)(ρ α)` for every cutoff `ρ` supported in `tsupport η`. -/
theorem exists_local_operator (a b : M) (η : C^∞⟮I,M;ℝ⟯)
    (hηa : tsupport (η : M → ℝ) ⊆ (chartAt H a).source)
    (hηb : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt b)) :
    ∃ (P : Fin (Module.finrank ℝ R4) → EuStd → R4 →L[ℝ] (ℝ × C6))
      (Z : EuStd → R4 →L[ℝ] (ℝ × C6)),
      (∀ k, ContDiff ℝ ∞ (P k)) ∧ (∀ k, HasCompactSupport (P k)) ∧
      ContDiff ℝ ∞ Z ∧ HasCompactSupport Z ∧
      ∀ (ρ : C^∞⟮I,M;ℝ⟯) (hρ : tsupport (ρ : M → ℝ) ⊆ tsupport (η : M → ℝ))
        (α : SmoothRealOneForm (I := I) (M := M)),
        pushed I a (fixedValue C g q hm hq Q (C.indexAt b) (ρ • α)) =
          firstOrder P Z (fun k => EuclideanSpace.single k 1)
            (chartZeroVector (spinMetricCover C q hq) a b ρ (hρ.trans hηb) α) := by
  have hηc : IsCompact (tsupport (η : M → ℝ)) := (isClosed_tsupport _).isCompact
  let K : Set EuStd := (fun x => toEuclidean (extChartAt I a x)) '' tsupport (η : M → ℝ)
  have hK : IsCompact K := by
    apply hηc.image_of_continuousOn
    exact toEuclidean.continuous.comp_continuousOn
      ((continuousOn_extChartAt a).mono (by simpa only [extChartAt_source] using hηa))
  have hinv : ∀ x ∈ tsupport (η : M → ℝ),
      chartInverse (I := I) a (toEuclidean (extChartAt I a x)) = x := by
    intro x hx
    have hxs : x ∈ (extChartAt I a).source := by simpa only [extChartAt_source] using hηa hx
    simp only [chartInverse, ContinuousLinearEquiv.symm_apply_apply, (extChartAt I a).left_inv hxs]
  have hKΩ : K ⊆ chartCoefficientDomain (C := C) a b := by
    rintro _ ⟨x, hx, rfl⟩
    have hxs : x ∈ (extChartAt I a).source := by simpa only [extChartAt_source] using hηa hx
    refine (mem_chartCoefficientDomain (C := C) a b _).mpr ⟨?_, ?_⟩
    · rw [ContinuousLinearEquiv.symm_apply_apply]
      exact (extChartAt I a).map_source hxs
    · rw [hinv x hx]
      exact hηb hx
  obtain ⟨η₂, hη₂, -, hη₂b, he, -⟩ := NestedChartCutoff.exists_smooth_cutoff_of_compact_subset I hηc
    (C.isOpen_baseSet (C.indexAt b)) hηb
  let η₂' : C^∞⟮I,M;ℝ⟯ := ⟨η₂, hη₂⟩
  have hone : ∀ x ∈ tsupport (η : M → ℝ), η₂' x = 1 := fun x hx => he.self_of_nhdsSet x hx
  refine ⟨extPrincipal C g q a b hK hKΩ,
    extZeroth C g q hm hq Q a b hK hKΩ (cutoffFrameForm (spinMetricCover C q hq) b η₂' hη₂b),
    extPrincipal_contDiff C g q hq a b hK hKΩ, extPrincipal_hasCompactSupport C g q a b hK hKΩ,
    extZeroth_contDiff C g q hm hq Q a b hK hKΩ _, extZeroth_hasCompactSupport C g q hm hq Q a b hK hKΩ _,
    ?_⟩
  intro ρ hρ α
  have hρK : (fun x => toEuclidean (extChartAt I a x)) '' tsupport (ρ : M → ℝ) ⊆ K :=
    image_mono hρ
  have hηK : ∀ y ∈ K, η₂' (chartInverse (I := I) a y) = 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hinv x hx]
    exact hone x hx
  exact extended_zero_chart_formula C g q hm hq Q a b ρ η₂' (hρ.trans hηa) (hρ.trans hηb) hη₂b
    (fun x hx => hone x (hρ hx)) hK hKΩ hρK hηK α

variable [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g

/-- **P7a.** For forms `β` with `η • β = β`, Codex's physical size is bounded by the Euclidean
L² norms of the local operator applied to the spin-frame chart vector and of that vector. -/
theorem exists_physicalSize_le (a b : M) (η : C^∞⟮I,M;ℝ⟯)
    (hηa : tsupport (η : M → ℝ) ⊆ (chartAt H a).source)
    (hηb : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt b))
    (P : Fin (Module.finrank ℝ R4) → EuStd → R4 →L[ℝ] (ℝ × C6))
    (Z : EuStd → R4 →L[ℝ] (ℝ × C6))
    (hPZ : ∀ α : SmoothRealOneForm (I := I) (M := M),
      pushed I a (fixedValue C g q hm hq Q (C.indexAt b) (η • α)) =
        firstOrder P Z (fun k => EuclideanSpace.single k 1)
          (chartZeroVector (spinMetricCover C q hq) a b η hηb α)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ β : SmoothRealOneForm (I := I) (M := M), η • β = β →
      physicalSize C g q hm hq Q β ≤
        A * ((eLpNorm (firstOrder P Z (fun k => EuclideanSpace.single k 1)
            (chartZeroVector (spinMetricCover C q hq) a b η hηb β)) 2 volume).toReal +
          (eLpNorm (chartZeroVector (spinMetricCover C q hq) a b η hηb β) 2 volume).toReal) := by
  have hηc : IsCompact (tsupport (η : M → ℝ)) := (isClosed_tsupport _).isCompact
  obtain ⟨C₁, hC₁, h₁⟩ := exists_eLpNorm_le_pushed (F := ℝ × C6) I g a hηc hηa
  obtain ⟨C₂, hC₂, h₂⟩ := exists_eLpNorm_le_pushed (F := R4) I g a hηc hηa
  refine ⟨2 * C₁ + C₂, by positivity, ?_⟩
  intro β hβ
  let μ := riemannianVolumeMeasure I M g
  -- the Coulomb outputs
  let u : M → ℝ × C6 := fixedValue C g q hm hq Q (C.indexAt b) (η • β)
  have hu : ContMDiff I 𝓘(ℝ, ℝ × C6) ∞ u :=
    fixed_cutoff_contMDiff C g q hm hq Q (C.indexAt b) η hηb β
  have hus : tsupport u ⊆ tsupport (η : M → ℝ) :=
    fixed_cutoff_tsupport C g q hm hq Q (C.indexAt b) η β
  have hum : MemLp u 2 μ :=
    hu.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace u)
  have hpu := pushed_memLp I a hηc hηa hus hu
  have hcu : (∫ x, ‖coulombValue C g q hm hq Q β x‖ ^ 2 ∂μ) = (eLpNorm u 2 μ).toReal ^ 2 := by
    rw [toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hum,
      Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change ‖coulombValue C g q hm hq Q β x‖ ^ 2 =
      ‖fixedValue C g q hm hq Q (C.indexAt b) (η • β) x‖ ^ 2
    rw [fixed_cutoff_norm C g q hm hq Q (C.indexAt b) η hηb β x, hβ]
  have hout := physical_outputs_le_twice_energy C g q hm hq Q β
  rw [hcu] at hout
  have hU : (eLpNorm u 2 μ).toReal ≤ C₁ *
      (eLpNorm (pushed I a u) 2 volume).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hpu.eLpNorm_ne_top) (h₁ u hu hus)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₁.le] at h
  rw [hPZ β] at hU
  -- the form itself
  let v : M → R4 := coefficientVector (spinMetricCover C q hq) b η hηb β
  have hv : ContMDiff I 𝓘(ℝ, R4) ∞ v :=
    coefficientVector_contMDiff (spinMetricCover C q hq) b η hηb β
  have hvs : tsupport v ⊆ tsupport (η : M → ℝ) :=
    coefficientVector_tsupport (spinMetricCover C q hq) b η hηb β
  have hvm : MemLp v 2 μ :=
    hv.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace v)
  have hpv := pushed_memLp I a hηc hηa hvs hv
  have hV : (eLpNorm v 2 μ).toReal ≤ C₂ * (eLpNorm (pushed I a v) 2 volume).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hpv.eLpNorm_ne_top) (h₂ v hv hvs)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₂.le] at h
  have hint : (∫ x, ‖v x‖ ^ 2 ∂μ) = ‖realSmoothEmbedding Q β‖ ^ 2 := by
    rw [covector_L2_norm_sq g Q β]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change ‖coefficientVector (spinMetricCover C q hq) b η hηb β x‖ ^ 2 = ‖Q.fromRealForm β x‖ ^ 2
    rw [coefficientVector_eq_coordinates, hβ, metric_coordinates_norm g Q]
  have hreal : ‖realSmoothEmbedding Q β‖ = (eLpNorm v 2 μ).toReal := by
    rw [toReal_eLpNorm_two_eq_sqrt_integral_norm_sq hvm, hint, Real.sqrt_sq (norm_nonneg _)]
  -- assemble
  have hδd : ‖smoothDeltaL2 Q β‖ + ‖smoothEmbedding I μ (dPlus C g q hm hq β)‖ ≤
      2 * (eLpNorm u 2 μ).toReal := by
    have h0 := norm_nonneg (smoothDeltaL2 Q β)
    have h1 := norm_nonneg (smoothEmbedding I μ (dPlus C g q hm hq β))
    have h2 := ENNReal.toReal_nonneg (a := eLpNorm u 2 μ)
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp (by
      nlinarith only [hout, h0, h1, sq_nonneg (‖smoothDeltaL2 Q β‖ -
        ‖smoothEmbedding I μ (dPlus C g q hm hq β)‖)])
  have hN₁ := ENNReal.toReal_nonneg (a := eLpNorm (firstOrder P Z (fun k => EuclideanSpace.single k 1)
    (chartZeroVector (spinMetricCover C q hq) a b η hηb β)) 2 volume)
  have hN₂ := ENNReal.toReal_nonneg (a := eLpNorm (chartZeroVector (spinMetricCover C q hq) a b η hηb β)
    2 volume)
  change ‖smoothDeltaL2 Q β‖ + ‖smoothEmbedding I μ (dPlus C g q hm hq β)‖ +
    ‖realSmoothEmbedding Q β‖ ≤ _
  rw [hreal]
  change (eLpNorm v 2 μ).toReal ≤ C₂ * (eLpNorm (chartZeroVector (spinMetricCover C q hq) a b η hηb β)
    2 volume).toReal at hV
  nlinarith only [hδd, hU, hV, hN₁, hN₂, hC₁, hC₂]

end IndexTheory.Index.CoulombLocalOperator
#lint- only unusedArguments simpNF checkType synTaut
