/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import PointwiseRecoveryInputs

/-! # Fatou transfer of small-volume sets through the metric density -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)

variable [T2Space G] [CompactSpace G] [T2Space B]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

/-- Read the changing volume at one point in a fixed model basis.
Positive definiteness of the limiting metric gives a strictly positive
limit even when no lower comparison constant is yet available. -/
theorem pointwise_volume (g : ℕ → SmoothRiemannianMetric I G)
    (Ω : TopologicalSpace.Opens G) (q : SmoothRiemannianMetric I Ω) (x : Ω)
    (conv : ∀ v w : E, Tendsto (fun j => (g j).inner x.val v w) atTop (𝓝 (q.inner x v w))) :
    ∃ a : ℝ, 0 < a ∧ Tendsto (fun j => riemannianVolumeDensity (g 0) (g j) x.val)
      atTop (𝓝 a) := by
  let v := Module.finBasis ℝ E
  let A := fun j => MixedTrace.metricGram (g j) x.val v
  let B := MixedTrace.metricGram q x v
  have hp : 0 < B.det := (MixedTrace.metricGram_posDef q x v).det_pos
  have h0 : 0 < (A 0).det := (MixedTrace.metricGram_posDef (g 0) x.val v).det_pos
  have lim : Tendsto A atTop (𝓝 B) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k => conv (v i) (v k)
  have det : Tendsto (fun j => (A j).det) atTop (𝓝 B.det) :=
    (continuous_id.matrix_det.tendsto B).comp lim
  refine ⟨Real.sqrt (B.det / (A 0).det), Real.sqrt_pos.mpr (div_pos hp h0), ?_⟩
  refine (det.div_const (A 0).det).sqrt.congr (fun j => ?_)
  rw [MixedTrace.riemannianVolumeDensity_eq_gram_ratio (g 0) (g j) x.val v]

/-- Outside a null set for the fixed reference, the density times the
indicator of the bad region has lower limit zero. -/
theorem small_volume_liminf (g : ℕ → SmoothRiemannianMetric I G)
    (U : ℕ → Set G) (meas : ∀ j, MeasurableSet (U j))
    (small : Tendsto (fun j => (vol (g j)).real (U j)) atTop (𝓝 0)) :
    ∀ᵐ y ∂(vol (g 0)), liminf (fun j => (U j).indicator
      (fun x => ENNReal.ofReal (riemannianVolumeDensity (g 0) (g j) x)) y) atTop = 0 := by
  let ρ := fun j x => ENNReal.ofReal (riemannianVolumeDensity (g 0) (g j) x)
  let p := fun j => (U j).indicator (ρ j)
  have mp (j) : Measurable (p j) :=
    (ENNReal.measurable_ofReal.comp
      (riemannianVolumeDensity_contMDiff (g 0) (g j)).continuous.measurable).indicator (meas j)
  have mass (j) : (∫⁻ x, p j x ∂(vol (g 0))) =
      ENNReal.ofReal ((vol (g j)).real (U j)) := by
    have : IsFiniteMeasure (vol (g j)) := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
    rw [MeasureTheory.ofReal_measureReal, riemannianVolumeMeasure_eq_withDensity (g 0) (g j),
      withDensity_apply _ (meas j), lintegral_indicator (meas j)]
  have ht : Tendsto (fun j => ∫⁻ x, p j x ∂(vol (g 0))) atTop (𝓝 0) := by
    simp_rw [mass]
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto _).comp small
  exact (lintegral_eq_zero_iff (Measurable.liminf mp)).mp
    (le_antisymm ((lintegral_liminf_le mp).trans_eq ht.liminf_eq) bot_le)

/-- A nonempty open of the limit contains a point where the good
indices recur. The good indices can depend on that point. -/
theorem frequent_regular (g : ℕ → SmoothRiemannianMetric I G)
    (U : ℕ → Set G) (meas : ∀ j, MeasurableSet (U j))
    (small : Tendsto (fun j => (vol (g j)).real (U j)) atTop (𝓝 0))
    (Ω : TopologicalSpace.Opens G) (q : SmoothRiemannianMetric I Ω)
    (conv : ∀ (x : Ω) (v w : E), Tendsto (fun j => (g j).inner x.val v w) atTop
      (𝓝 (q.inner x v w)))
    (W : Set Ω) (op : IsOpen W) (ne : W.Nonempty) :
    ∃ x ∈ W, ∃ᶠ j in atTop, x.val ∉ U j := by
  have : (vol (g 0)).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure _
  have p := (Ω.isOpen.isOpenMap_subtype_val W op).measure_pos (vol (g 0)) (ne.image _)
  obtain ⟨_, ⟨x, hx, rfl⟩, hz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae p.ne'
    (ae_restrict_of_ae (small_volume_liminf g U meas small))
  refine ⟨x, hx, ?_⟩
  by_contra! hbad
  obtain ⟨a, ha, lim⟩ := pointwise_volume g Ω q x (conv x)
  have ht : Tendsto (fun j => (U j).indicator
      (fun y => ENNReal.ofReal (riemannianVolumeDensity (g 0) (g j) y)) x.val)
      atTop (𝓝 (ENNReal.ofReal a)) := by
    refine ((ENNReal.continuous_ofReal.tendsto a).comp lim).congr' ?_
    filter_upwards [hbad] with j hj
    rw [indicator_of_mem hj]
    rfl
  exact (ENNReal.ofReal_pos.mpr ha).ne' (ht.liminf_eq.symm.trans hz)

end MMPCheck.Projective
end
