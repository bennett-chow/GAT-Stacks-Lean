/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundChartPotential
import DifferentialGeometry.Geometry.Measure.LocalIsometry

/-! # Density of the original measured tangent in round volume coordinates -/
noncomputable section
open RicciFlow.Analysis.Heat.SmoothKernel
open Set Filter Topology Manifold DifferentialGeometry MeasureTheory Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Measure
  (riemannianVolumeMeasure_image_eq_of_injective_local_isometry)
open DifferentialGeometry.Integral.Measure (riemannianVolumeMeasure)
open DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Entropy RicciFlow.Geometry
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u v
namespace BryantBlueprint
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
local notation "P" => ofConjugateHeatFlowSupport μ
private abbrev Cyl := (𝓡 3).prod 𝓘(ℝ, ℝ)
attribute [local instance 2] borelOf borelSpace_borelOf

/-- Maximum possible density with respect to the round cylinder's original
Riemannian volume; the source entropy determines its normalization. -/
def roundDensityCeiling (N t : ℝ) : ℝ := perelmanDensityPrefactor 4 (-t) * Real.exp (-(N + 3 / 2))

/-- The actual distinguished measure of any Borel subset of a convergence
chart is quantitatively dominated by its image's round volume. -/
theorem EntropyFlatTangent.round_chart_measure_le
    (E : EntropyFlatTangent S (P)) (B : PhysicalSourceSlabs E.toPhysicalTangentSequence)
    {ρ : ℕ → ℕ} (hρ : StrictMono ρ) {A J : Set ℝ} {H : ℝ≥0}
    {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) A}
    (hS : Setting (B.subsequencePairs ρ) C J H) (K : ConvergenceChart (B.subsequencePairs ρ) C J)
    {t : ℝ} (ht : t ∈ interior K.lim.times) (ht₀ : t < 0) {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (hQ : HasRoundThreeCylinderSlices Q) (e : Q.AEIsometry (P))
    (θ : (P).flow.Slice ⟨t, ht₀.le⟩ ≃ RoundCylinder)
    (hθ : ∀ x y, edist x y = cylinderSliceEDist ⟨t, ht₀⟩ (θ x) (θ y))
    (V : Set K.lim.Carrier) (hV : MeasurableSet V) :
    let st : K.lim.times := ⟨t, interior_subset ht⟩
    ((P).conjugate.probability ⟨t, ht₀.le⟩).toMeasure (K.lim.slice st '' V) ≤
      ENNReal.ofReal (roundDensityCeiling E.entropy t) *
        riemannianVolumeMeasure Cyl RoundCylinder (cylinderSliceMetric ⟨t, ht₀⟩)
          ((θ ∘ K.lim.slice st) '' V) := by
  classical
  let φ := K.lim
  let st : φ.times := ⟨t, interior_subset ht⟩
  by_cases hne : Nonempty φ.Carrier
  · let x := Classical.choice hne
    obtain ⟨hd,hχ,hm⟩ := regularChart_round_slice φ st ht₀ θ hθ x
    let U := fun y : φ.Carrier => pullFun K.lim id
      (nonterminalDensity (hS.ordConnected_times none) (P).conjugate) (t,y)
    let f := perelmanPotential φ.dim (-t) U
    have hpos (y : φ.Carrier) : 0 < U y :=
      φ.pullFun_nonterminalDensity_pos (P) (hS.ordConnected_times none) ht
    have heq := density_potential φ.dim U (neg_pos.mpr ht₀) hpos
    have hb (y : φ.Carrier) : U y ≤ roundDensityCeiling E.entropy t := by
      have hf := (E.potential_excess_on_round_regular_chart B hρ hS K ht ht₀ hQ e y).2
      change E.entropy + 3 / 2 ≤ f y at hf
      have hfy := congrFun heq y
      change perelmanDensityPrefactor φ.dim (-t) * Real.exp (-(f y)) = U y at hfy
      rw [← hfy, roundDensityCeiling, hd]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hf))
        (prefactor_pos _ (neg_pos.mpr ht₀)).le
    have hacc := isLeftAccumulationTime_Iic ht₀.le
    have hme := φ.measurableEmbedding_slice_of_leftAccumulation st hacc
    let Ω := ((P).conjugate.probability ⟨t, ht₀.le⟩).toMeasure
    let vol := riemannianVolumeMeasure (𝓡 φ.dim) φ.Carrier (φ.metric t)
    have hden : Ω.comap (φ.slice st) = vol.withDensity (fun y => ENNReal.ofReal (U y)) := by
      simp only [U, SmoothConvergence.pullFun, dite_eq_left (interior_subset ht), id_eq]
      exact comap_eq_withDensity_nonterminalDensity (hS.ordConnected_times none) (P).conjugate φ
        ⟨st.2, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)⟩
        (fun hg => ht₀.not_ge (hg.2 (show (0 : ℝ) ∈ (P).times from mem_Iic.mpr le_rfl)))
    have hle : vol.withDensity (fun y => ENNReal.ofReal (U y)) ≤
        ENNReal.ofReal (roundDensityCeiling E.entropy t) • vol := by
      rw [← withDensity_const]
      exact withDensity_mono (Eventually.of_forall fun y => ENNReal.ofReal_le_ofReal (hb y))
    have hv := riemannianVolumeMeasure_image_eq_of_injective_local_isometry
      (φ.metric t) (cylinderSliceMetric ⟨t, ht₀⟩) (θ ∘ φ.slice st) hχ
      (θ.injective.comp (φ.injective_slice st)) (fun y v w => (hm y v w).symm) hV
    change Ω (φ.slice st '' V) ≤ _
    calc
      Ω (φ.slice st '' V) = Ω.comap (φ.slice st) V := (hme.comap_apply Ω V).symm
      _ = (vol.withDensity (fun y => ENNReal.ofReal (U y))) V := by rw [hden]
      _ ≤ (ENNReal.ofReal (roundDensityCeiling E.entropy t) • vol) V := hle V
      _ = _ := congrArg (ENNReal.ofReal (roundDensityCeiling E.entropy t) * ·) hv
  · have hem : V = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x _ => hne ⟨x⟩
    simp [hem]

end BryantBlueprint
