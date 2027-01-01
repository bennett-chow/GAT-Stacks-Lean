/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPhysicalDensity

/-! # A single normalized density bound for the physical measures -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance (Ω : TopologicalSpace.Opens M) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens M) : BorelSpace Ω := ⟨rfl⟩
open FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

/-- Normalize by the total reference mass. The same bound
works for every metric satisfying the upper speed estimate. -/
def nativeDiscNormalizedVolumeContract (h : SmoothRiemannianMetric II M) : Prop :=
  let ν := riemannianVolumeMeasure II M h
  let μ := (ν univ)⁻¹ • ν
  let ρ := ν.real univ
  IsCompact (univ : Set M) → CanonicalKahler.Hermitian h →
  ∀ (Ω : TopologicalSpace.Opens M) [SigmaCompactSpace Ω], Nonempty Ω →
    let j := (Subtype.val : Ω → M)
    let η := DifferentialForm.pullback j contMDiff_subtype_val (canonicalFundamentalForm h)
    (∀ᵐ y ∂ν, y ∈ Ω) → ∀ (W : M → ℝ) (q B : ℝ), MemLp W (ENNReal.ofReal q) ν →
    (∀ x : Ω, 0 < W x) → 0 < ρ ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ g : SmoothRiemannianMetric II Ω, CanonicalKahler.Hermitian g →
    (∀ x : Ω, 2 * Real.log (riemannianVolumeDensity (h.restrictOpen Ω) g x / W x) ≤ B) →
    ∃ f : M → ℝ, (∀ y, 0 ≤ f y) ∧ (∀ y ∉ Ω, f y = 0) ∧
      MemLp f (ENNReal.ofReal q) μ ∧ lpNorm f (ENNReal.ofReal q) μ ≤ K ∧
      ContMDiffOn II 𝓘(ℝ, ℝ) ∞ f (range j) ∧
      Measure.map j (riemannianVolumeMeasure II Ω g) =
        μ.withDensity (fun y => ENNReal.ofReal (f y)) ∧
      ∀ x : Ω, f x = ρ * volumeRatio (canonicalFundamentalForm g) η x

open private map_density from RicciFlow.Analysis.Complex.KahlerEnergyNormalization

private lemma resolution_push (h : SmoothRiemannianMetric II M)
    (Ω : TopologicalSpace.Opens M) [SigmaCompactSpace Ω] (g : SmoothRiemannianMetric II Ω)
    (G : M → ℝ) (he : ∀ x : Ω, G x = riemannianVolumeDensity (h.restrictOpen Ω) g x) :
    let ν := riemannianVolumeMeasure II M h
    let ρ := ν.real univ
    (∀ᵐ y ∂ν, y ∈ Ω) → ν univ ≠ 0 → ν univ ≠ ⊤ →
    Measure.map (Subtype.val : Ω → M) (riemannianVolumeMeasure II Ω g) =
      ((ν univ)⁻¹ • ν).withDensity (fun y => ENNReal.ofReal (ρ * G y)) := by
  intro ν ρ ha hn ht
  have hj : MeasurableEmbedding (Subtype.val : Ω → M) :=
    (show Topology.IsOpenEmbedding (Subtype.val : Ω → M) from
      Ω.isOpen.isOpenEmbedding_subtypeVal).measurableEmbedding
  let v := fun y => ENNReal.ofReal (G y)
  have hscale : (fun y => ENNReal.ofReal (ρ * G y)) = ν univ • v := by
    funext y
    rw [ENNReal.ofReal_mul (show 0 ≤ ρ from ENNReal.toReal_nonneg),
      show ENNReal.ofReal ρ = ν univ from ENNReal.ofReal_toReal ht]
    rfl
  have heq : (fun x => ENNReal.ofReal (riemannianVolumeDensity (h.restrictOpen Ω) g x)) =
      (fun x : Ω => v x) := by
    funext x
    exact congrArg ENNReal.ofReal (he x).symm
  have hmap : Measure.map (Subtype.val : Ω → M)
      (riemannianVolumeMeasure II Ω (h.restrictOpen Ω)) = ν := by
    rw [map_riemannianVolumeMeasure_restrictOpen h Ω]
    exact Measure.restrict_eq_self_of_ae_mem ha
  rw [riemannianVolumeMeasure_eq_withDensity (h.restrictOpen Ω) g, heq,
    map_density hj _ v, hmap, hscale, withDensity_smul_measure, withDensity_smul' _ _ ht,
    smul_smul, ENNReal.inv_mul_cancel hn ht, one_smul]

omit [IsManifold 𝓘(ℂ, E) ∞ M] [FiniteDimensional ℂ E] [SigmaCompactSpace M] [T2Space M] in
private lemma resolution_smooth (Ω : TopologicalSpace.Opens M) (hn : Nonempty Ω)
    (G : M → ℝ) (hG : ContMDiff II 𝓘(ℝ, ℝ) ∞ (fun x : Ω => G x)) :
    ContMDiffOn II 𝓘(ℝ, ℝ) ∞ G (range (Subtype.val : Ω → M)) := by
  let e := Ω.openPartialHomeomorphSubtypeCoe hn
  rintro _ ⟨x, rfl⟩
  have hv : ContMDiffAt II II ∞ e.symm (x : M) := by
    apply (ContMDiffAt.subtypeVal_comp_iff Ω _ _).mp
    apply contMDiffAt_id.congr_of_eventuallyEq
    filter_upwards [Ω.isOpen.mem_nhds x.property] with y hy
    exact e.right_inv (by simpa [e] using hy)
  apply ContMDiffAt.contMDiffWithinAt
  apply ((hG _).comp _ hv).congr_of_eventuallyEq
  filter_upwards [Ω.isOpen.mem_nhds x.property] with y hy
  exact congrArg G (e.right_inv (by simpa [e] using hy)).symm

omit [SigmaCompactSpace M] in
private lemma resolution_ratio (h : SmoothRiemannianMetric II M) (hh : CanonicalKahler.Hermitian h)
    (Ω : TopologicalSpace.Opens M) [SigmaCompactSpace Ω] (g : SmoothRiemannianMetric II Ω)
    (hg : CanonicalKahler.Hermitian g) (x : Ω) :
    riemannianVolumeDensity (h.restrictOpen Ω) g x = volumeRatio (canonicalFundamentalForm g)
      (DifferentialForm.pullback (Subtype.val : Ω → M) contMDiff_subtype_val
        (canonicalFundamentalForm h)) x := by
  have hm : MetricOfForm g (canonicalFundamentalForm g) := by
    intro y u w
    rw [canonicalFundamentalForm_apply _ hg, hg]
  have hh' := HolomorphicPullbackHarmonic.hermitian_restrictOpen h hh Ω
  have hm' : MetricOfForm (h.restrictOpen Ω) (canonicalFundamentalForm (h.restrictOpen Ω)) := by
    intro y u w
    rw [canonicalFundamentalForm_apply _ hh', hh']
  rw [HolomorphicPullbackHarmonic.fundamentalForm_restrictOpen,
    metricDensityRatioPOUContract E Ω (h.restrictOpen Ω) g x,
    metricDensityRatio_eq_volumeRatio g _ _ _ hm hm' x]

/-- Use the positive volume density on the open set and zero elsewhere.
The total reference volume multiplies that density exactly once. -/
theorem native_disc_normalized_volume (h : SmoothRiemannianMetric II M) :
    nativeDiscNormalizedVolumeContract h := by
  unfold nativeDiscNormalizedVolumeContract
  intro ν μ ρ hc hh Ω _ hn j η ha W q B hW hp
  let : CompactSpace M := ⟨hc⟩
  let : Nonempty M := hn.map j
  let : IsFiniteMeasure ν := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace h
  let : ν.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure h
  have hr : 0 < ρ := measureReal_univ_pos
  have hn₀ : ν univ ≠ 0 := NeZero.ne _
  let A := ρ * Real.exp (B / 2)
  have hA : 0 ≤ A := mul_nonneg hr.le (Real.exp_pos _).le
  have hu : MemLp (fun y => A * |W y|) (ENNReal.ofReal q) μ :=
    (hW.abs.const_mul A).smul_measure (ENNReal.inv_ne_top.mpr hn₀)
  refine ⟨hr, _, lpNorm_nonneg (f := fun y => A * |W y|) (p := ENNReal.ofReal q) (μ := μ), ?_⟩
  intro g hg hv
  let d := riemannianVolumeDensity (h.restrictOpen Ω) g
  let G := Function.extend j d 0
  let f := fun y => ρ * G y
  have he (x : Ω) : G x = d x := Subtype.val_injective.extend_apply d 0 x
  have hout (y : M) (hy : y ∉ Ω) : f y = 0 := by
    have hn' : ¬ ∃ x : Ω, j x = y := by
      rintro ⟨x, rfl⟩
      exact hy x.property
    unfold f G
    rw [Function.extend_apply' _ _ _ hn', Pi.zero_apply, mul_zero]
  have hd : ContMDiff II 𝓘(ℝ, ℝ) ∞ d := riemannianVolumeDensity_contMDiff _ _
  have hj : MeasurableEmbedding j :=
    (show Topology.IsOpenEmbedding j from Ω.isOpen.isOpenEmbedding_subtypeVal).measurableEmbedding
  have hm : Measurable G := hj.measurable_extend hd.continuous.measurable measurable_zero
  have hnn (y : M) : 0 ≤ f y := by
    by_cases hy : y ∈ Ω
    · let x : Ω := ⟨y, hy⟩
      exact mul_nonneg hr.le ((riemannianVolumeDensity_pos _ g x).le.trans_eq (he x).symm)
    exact (hout y hy).ge
  have hb (y : M) : ‖f y‖ ≤ A * |W y| := by
    rw [Real.norm_of_nonneg (hnn y)]
    by_cases hy : y ∈ Ω
    · let x : Ω := ⟨y, hy⟩
      have hpos : 0 < d x / W x := div_pos (riemannianVolumeDensity_pos _ g x) (hp x)
      have hl : Real.log (d x / W x) ≤ B / 2 := by
        have h' : 2 * Real.log (d x / W x) ≤ B := hv x
        linarith
      have hd' := (div_le_iff₀ (hp x)).mp ((Real.log_le_iff_le_exp hpos).mp hl)
      change ρ * G x ≤ ρ * Real.exp (B / 2) * |W x|
      rw [he, abs_of_pos (hp x), mul_assoc]
      exact mul_le_mul_of_nonneg_left hd' hr.le
    rw [hout y hy]
    exact mul_nonneg hA (abs_nonneg _)
  refine ⟨f, hnn, hout, hu.mono' (measurable_const.mul hm).aestronglyMeasurable
    (ae_of_all _ hb), lpNorm_mono_real hu hb, ?_, ?_, ?_⟩
  · apply resolution_smooth Ω hn
    rw [show (fun x : Ω => f x) = (fun x => ρ * d x) from
      funext (fun x => congrArg (ρ * ·) (he x))]
    exact contMDiff_const.mul hd
  · exact resolution_push h Ω g G he ha hn₀ (measure_ne_top _ _)
  intro x
  exact congrArg (ρ * ·) ((he x).trans (resolution_ratio h hh Ω g hg x))

end DifferentialGeometry.PDE.RicciFlow
end
