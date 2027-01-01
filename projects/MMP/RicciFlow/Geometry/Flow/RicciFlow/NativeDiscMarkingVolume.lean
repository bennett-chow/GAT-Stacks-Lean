/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingEnd

/-! # Common physical volume control in the ambient space -/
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

/-- Push a common upper measure to the ambient space on an
open set, retaining the bound at the terminal metric. -/
def nativeDiscMarkingVolumeContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [T2Space Y] [SigmaCompactSpace Y] {D : RealTimeInterval}
    (Ω : TopologicalSpace.Opens Y) [SigmaCompactSpace Ω]
    (flow : SolutionOn (I := 𝓘(ℝ, F)) (M := Ω) D)
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) (H : Y → ℝ) (a T : ℝ),
    letI : MeasurableSpace Y := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    letI : MeasurableSpace Ω := borel Ω
    letI : BorelSpace Ω := ⟨rfl⟩
    let ρ := (riemannianVolumeMeasure 𝓘(ℝ, F) Y h).withDensity (fun y => ENNReal.ofReal (H y))
    let i := (Subtype.val : Ω → Y)
    a < T → (∀ t ∈ Ico a T, ∀ x : Ω,
      riemannianVolumeDensity (h.restrictOpen Ω) (flow.family.metric t) x ≤ H x) →
    (∀ t ∈ Ico a T,
      Measure.map i (riemannianVolumeMeasure 𝓘(ℝ, F) Ω (flow.family.metric t)) ≤ ρ) ∧
    ∀ (W : TopologicalSpace.Opens Ω) (hT : SmoothRiemannianMetric 𝓘(ℝ, F) W),
      nativeTerminalMetricLimit flow T W hT →
      letI : MeasurableSpace W := borel W
      letI : BorelSpace W := ⟨rfl⟩
      let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, F) W.isOpen)
      Measure.map (i ∘ (Subtype.val : W → Ω)) (riemannianVolumeMeasure 𝓘(ℝ, F) W hT) ≤ ρ

open private map_density from RicciFlow.Analysis.Complex.KahlerEnergyNormalization

private lemma marking_map_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {i : X → Y} (hi : MeasurableEmbedding i) (μ : Measure X) (ρ : Measure Y) :
    μ.map i ≤ ρ ↔ μ ≤ ρ.comap i := by
  constructor
  · intro h
    apply Measure.le_iff.mpr
    intro s hs
    rw [Measure.comap_apply i hi.injective (fun _ h' => hi.measurableSet_image' h')
      ρ hs]
    exact (Measure.le_map_apply_image hi.measurable.aemeasurable s).trans (h _)
  intro h
  apply Measure.le_iff.mpr
  intro s hs
  rw [hi.map_apply]
  refine (h _).trans ?_
  rw [Measure.comap_apply i hi.injective (fun _ h' => hi.measurableSet_image' h') ρ
    (hi.measurable hs)]
  exact measure_mono (image_preimage_subset i s)

/-- Compare actual pushforwards, then pull the single envelope
back to the fixed open before taking the compact metric limit. -/
theorem native_disc_marking_volume : nativeDiscMarkingVolumeContract := by
  intro F _ _ _ Y _ _ _ _ _ D Ω _ flow h H a T ρ i ha hb
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  let : MeasurableSpace Ω := borel Ω
  let : BorelSpace Ω := ⟨rfl⟩
  have hi : MeasurableEmbedding i := Ω.isOpenEmbedding'.measurableEmbedding
  have hproper (t) (ht : t ∈ Ico a T) :
      Measure.map i (riemannianVolumeMeasure 𝓘(ℝ, F) Ω (flow.family.metric t)) ≤ ρ := by
    let w := fun y => ENNReal.ofReal (H y)
    rw [riemannianVolumeMeasure_eq_withDensity (h.restrictOpen Ω) (flow.family.metric t)]
    have hle := withDensity_mono (μ := riemannianVolumeMeasure 𝓘(ℝ, F) Ω (h.restrictOpen Ω))
      (Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal (hb t ht x))
    refine (Measure.map_mono hle hi.measurable).trans ?_
    rw [map_density hi _ w, map_riemannianVolumeMeasure_restrictOpen h Ω,
      ← restrict_withDensity Ω.isOpen.measurableSet]
    exact Measure.restrict_le_self
  refine ⟨hproper, ?_⟩
  intro W hT hm σ
  let : MeasurableSpace W := borel W
  let : BorelSpace W := ⟨rfl⟩
  have hj : MeasurableEmbedding (Subtype.val : W → Ω) := W.isOpenEmbedding'.measurableEmbedding
  have hk := hi.comp hj
  obtain ⟨seq, hseq⟩ := Filter.exists_seq_tendsto (𝓝[<] T)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hseq.eventually (Ico_mem_nhdsLT ha))
  let t := fun n => seq (n + N)
  have hu : Tendsto t atTop (𝓝[<] T) := hseq.comp (tendsto_add_atTop_nat N)
  let g := fun n => (flow.family.metric (t n)).restrictOpen W
  have hc (K : Set W) (hK : IsCompact K) : MetricCPConvergenceOn K 0 g hT hT := by
    intro ε hε
    obtain ⟨k, hk'⟩ := eventually_atTop.1 (hu.eventually (hm K hK (ε / 2) (half_pos hε)))
    refine ⟨k, fun n hn => lt_of_le_of_lt
      (metricDerivNormSupOn_le_of_forall K 0 (g n) hT hT (ε / 2) (half_pos hε).le ?_)
      (half_lt_self hε)⟩
    intro l hl x hx
    obtain rfl := Nat.eq_zero_of_le_zero hl
    exact hk' n hn x hx
  apply (marking_map_le hk _ ρ).mpr
  apply Geometry.Measure.volume_measure_le_of_compact_c0_limit g hT hT hc
  intro n
  apply (marking_map_le hk _ ρ).mp
  rw [← Measure.map_map hi.measurable hj.measurable,
    map_riemannianVolumeMeasure_restrictOpen (flow.family.metric (t n)) W]
  exact (Measure.map_mono Measure.restrict_le_self hi.measurable).trans
    (hproper (t n) (hN _ (Nat.le_add_left N n)))

end DifferentialGeometry.PDE.RicciFlow
end
