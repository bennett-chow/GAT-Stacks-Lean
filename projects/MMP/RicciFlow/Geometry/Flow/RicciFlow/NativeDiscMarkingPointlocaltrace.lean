/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointscalar
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Kaehler.Basic

/-! # A finite initial test from compact traces -/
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

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

open FCapacityCanonicalApproximation

open HomogeneousLocalization

open FCapacityReferenceVolumeRicciProof

/-- The initial potential has a lower bound and the scalar converges
in L¹ on each compact. The reference measure need only be locally finite. -/
def nativeDiscPointLocalTrace {V : Type*} [TopologicalSpace V] [MeasurableSpace V]
    (μ : Measure V) (Φ : ℝ → V → ℝ) (u : V → ℝ) (K : ℝ) : Prop :=
  (∀ᵐ x ∂μ, -K ≤ u x) ∧
    ∀ C : Set V, IsCompact C →
      Tendsto (fun t => eLpNorm (Φ t - u) 1 (μ.restrict C)) (𝓝[>] 0) (𝓝 0)

/-- The test is equivalent to the original measure and chosen once.
Neither the initial potential nor the reference mass needs a global integral. -/
def nativeDiscMarkingPointlocaltraceContract : Prop :=
  ∀ {V : Type*} [TopologicalSpace V] [T2Space V] [SigmaCompactSpace V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V)
    [Measure.IsOpenPosMeasure μ] [IsLocallyFiniteMeasure μ]
    (Φ : ℝ → V → ℝ) (u : V → ℝ) (K T : ℝ), 0 < T →
    (∀ t ∈ Ioo 0 T, Continuous (Φ t)) →
    (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, |Φ t x| ≤ C) →
    nativeDiscPointLocalTrace μ Φ u K →
    ∃ ν : Measure V, IsFiniteMeasure ν ∧ Measure.IsOpenPosMeasure ν ∧
      μ ≪ ν ∧ ν ≪ μ ∧ nativeDiscPointInitial ν Φ u K

open scoped ENNReal

variable {V : Type*} [TopologicalSpace V] [MeasurableSpace V]

private lemma trace_envelope [BorelSpace V] (μ : Measure V) [IsFiniteMeasure μ]
    (Φ : ℝ → V → ℝ) (u : V → ℝ) (b T : ℝ) (hb : b ∈ Ioo 0 T)
    (hc : ∀ t ∈ Ioo 0 T, Continuous (Φ t))
    (hs : ∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, |Φ t x| ≤ C)
    (hlim : Tendsto (fun t => eLpNorm (Φ t - u) 1 μ) (𝓝[>] 0) (𝓝 0)) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ t ∈ Ioc 0 b, eLpNorm (Φ t - u) 1 μ ≤ B := by
  obtain ⟨d, hd, he⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hlim.eventually (eventually_lt_nhds (show (0 : ℝ≥0∞) < 1 from zero_lt_one)))
  let a := min d b
  have ha : 0 < a := lt_min hd hb.1
  have hab : a ≤ b := min_le_right _ _
  have h (t : ℝ) (ht : t ∈ Ioc 0 a) : eLpNorm (Φ t - u) 1 μ ≤ 1 :=
    le_of_lt (he (show t ∈ Ioc 0 d from ⟨ht.1, ht.2.trans (min_le_left _ _)⟩))
  obtain ⟨C, hC⟩ := hs a b ha hab hb.2
  refine ⟨μ univ * ENNReal.ofReal (C + C) + 1, by finiteness, ?_⟩
  intro t ht
  by_cases hta : t ≤ a
  · exact (h t ⟨ht.1, hta⟩).trans le_add_self
  have hf := (hc t ⟨ht.1, ht.2.trans_lt hb.2⟩).sub (hc a ⟨ha, hab.trans_lt hb.2⟩)
  have hnorm : ∀ᵐ x ∂μ, ‖(Φ t - Φ a) x‖ ≤ C + C := by
    refine ae_of_all _ fun x => ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (hC t ⟨le_of_not_ge hta, ht.2⟩ x)
      (hC a ⟨le_rfl, hab⟩ x))
  have hle := eLpNorm_le_of_ae_bound (p := 1) hf.aestronglyMeasurable hnorm
  rw [ENNReal.toReal_one, inv_one, ENNReal.rpow_one] at hle
  have heq : Φ t - u = (Φ t - Φ a) + (Φ a - u) := by abel
  rw [heq]
  exact (eLpNorm_add_le le_rfl).trans (add_le_add hle (h a ⟨ha, le_rfl⟩))

omit [TopologicalSpace V] in
private lemma sum_error (μ : ℕ → Measure V) (w : ℕ → ℝ≥0∞)
    (g : ℝ → V → ℝ) (B : ℕ → ℝ≥0∞) (b : ℝ) (hb : 0 < b)
    (hw : ∀ i, w i ≠ ⊤) (hB : ∀ i, B i ≠ ⊤) (hwB : ∑' i, w i * B i ≠ ⊤)
    (he : ∀ i, ∀ t ∈ Ioc 0 b, eLpNorm (g t) 1 (μ i) ≤ B i)
    (hl : ∀ i, Tendsto (fun t => eLpNorm (g t) 1 (μ i)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => eLpNorm (g t) 1 (Measure.sum fun i => w i • μ i)) (𝓝[>] 0) (𝓝 0) := by
  let F := fun t i => w i * eLpNorm (g t) 1 (μ i)
  have ht : Tendsto (fun t => ∫⁻ i, F t i ∂Measure.count) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_lintegral_filter_of_dominated_convergence
      (μ := (Measure.count : Measure ℕ)) (l := 𝓝[>] (0 : ℝ)) (F := F) (f := fun _ => 0)
      (fun i => w i * B i)
      (Eventually.of_forall fun _ => measurable_of_countable _) (by
        filter_upwards [Ioc_mem_nhdsGT hb] with t ht
        exact ae_of_all _ fun i => mul_le_mul_right (he i t ht) _)
      (by rwa [lintegral_count]) (by
        refine ae_of_all _ fun i => ?_
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul (hl i) (Or.inr (hw i)))
    simpa using h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [Ioc_mem_nhdsGT hb] with t ht
  have hm : AEStronglyMeasurable (g t) (Measure.sum fun i => w i • μ i) := by
    apply aestronglyMeasurable_sum_measure_iff.mpr
    intro i
    exact (aestronglyMeasurable_of_eLpNorm_ne_top
      (lt_of_le_of_lt (he i t ht) (lt_top_iff_ne_top.mpr (hB i))).ne).smul_measure _
  rw [eLpNorm_one_eq_lintegral_enorm hm, lintegral_sum_measure, lintegral_count]
  refine ENNReal.tsum_le_tsum fun i => ?_
  exact (lintegral_enorm_le_eLpNorm_one (f := g t)).trans (eLpNorm_one_smul_measure (w i)).le

/-- The compact pieces may have different thresholds for initial convergence.
Control them on one fixed time interval before choosing the weights. -/
theorem native_disc_marking_pointlocaltrace : nativeDiscMarkingPointlocaltraceContract := by
  intro V _ _ _ _ _ μ _ _ Φ u K T hT hc hs h
  let C := compactCovering V
  let m := fun i => μ.restrict (C i)
  have hm (i) : IsFiniteMeasure (m i) := by
    refine ⟨?_⟩
    simpa only [m, Measure.restrict_apply_univ] using
      (isCompact_compactCovering V i).measure_lt_top (μ := μ)
  obtain ⟨b, hb⟩ := exists_between hT
  have hb : b ∈ Ioo 0 T := hb
  have hl (i) : Tendsto (fun t => eLpNorm (Φ t - u) 1 (m i)) (𝓝[>] 0) (𝓝 0) :=
    h.2 _ (isCompact_compactCovering V i)
  choose B hB he using fun i => trace_envelope (m i) Φ u b T hb hc hs (hl i)
  obtain ⟨w, hw, hw'⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable
    (show (1 : ℝ≥0∞) ≠ 0 from one_ne_zero) (fun i => m i univ + B i)
    (fun i => ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, hB i⟩)
  let c := fun i => (w i : ℝ≥0∞)
  let ρ := fun i => c i • m i
  let ν := Measure.sum ρ
  have hν : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [show ν = Measure.sum ρ from rfl, Measure.sum_apply_of_countable]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun i => ?_) (hw'.trans ENNReal.one_lt_top)
    change c i * m i univ ≤ (m i univ + B i) * c i
    rw [mul_comm]
    exact mul_le_mul_left le_self_add _
  have h₁ : μ ≪ ν := by
    intro S hS
    have hz (i) : μ (S ∩ C i) = 0 := by
      have ha : m i ≪ ν := Measure.absolutelyContinuous_sum_right (μs := ρ) i
        (Measure.absolutelyContinuous_smul (ENNReal.coe_pos.mpr (hw i)).ne')
      rw [← Measure.restrict_apply' (isCompact_compactCovering V i).measurableSet]
      exact ha hS
    have hcov : S = ⋃ i, S ∩ C i := by
      rw [← inter_iUnion, show ⋃ i, C i = univ from iUnion_compactCovering V, inter_univ]
    rw [hcov]
    exact measure_iUnion_null hz
  have h₂ : ν ≪ μ :=
    Measure.absolutelyContinuous_sum_left fun i =>
      Measure.smul_absolutelyContinuous.trans Measure.absolutelyContinuous_restrict
  have hwB : ∑' i, c i * B i ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun i => ?_)
      (hw'.trans ENNReal.one_lt_top))
    rw [mul_comm]
    exact mul_le_mul_left le_add_self _
  have ha : ae ν ≤ ae μ := Measure.ae_le_iff_absolutelyContinuous.mpr h₂
  refine ⟨ν, hν, h₁.isOpenPosMeasure, h₁, h₂, h.1.filter_mono ha, ?_⟩
  exact sum_error m c (fun t => Φ t - u) B b hb.1
    (fun _ => ENNReal.coe_ne_top) hB hwB he hl

end DifferentialGeometry.PDE.RicciFlow
end
