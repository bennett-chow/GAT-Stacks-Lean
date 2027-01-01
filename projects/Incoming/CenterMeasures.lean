/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import ScalarFrameInputs
import LocalMeasure

/-! # Chart-center uniqueness without a scalar evolution -/

noncomputable section
open Set Filter Manifold ComplexManifold CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open MeasureTheory TensorProduct
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff _root_.Topology

namespace MMPCheck.LocalFrame
open MMPCheck.Projective
attribute [local instance] ComplexManifold.realIsManifold MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "pt" => IsLocalRing.closedPoint ℂ
variable {X : Scheme.{0}} [IsIntegral X] [IsLocallyNoetherian X]
    {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace V] [ChartedSpace F V]

local notation "Iₙ" => Fin (Module.finrank ℂ F)
local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
open scoped ENNReal

variable [FiniteDimensional ℂ F] [SigmaCompactSpace V]

/-- Compare measures locally on open sets, without global finiteness. -/
private theorem le_of_neighborhoods (μ ν : Measure V)
    (local_le : ∀ x, ∃ U : Set V, IsOpen U ∧ x ∈ U ∧ μ.restrict U ≤ ν.restrict U) : μ ≤ ν := by
  classical
  choose U hu hx h using local_le
  obtain ⟨T, hc, ht⟩ := LindelofSpace.elim_nhds_subcover U (fun x => (hu x).mem_nhds (hx x))
  apply inf_eq_left.mp
  apply Measure.ext_of_biUnion_eq_univ hc ht
  intro x _
  have step := Measure.restrict_sInf_eq_sInf_restrict
    (m := {μ, ν}) (Set.insert_nonempty _ _) (hu x).measurableSet
  simpa only [sInf_pair, Set.image_insert_eq, Set.image_singleton, inf_eq_left.mpr (h x)]
    using step

omit [NormedSpace ℂ F] [FiniteDimensional ℂ F] [SigmaCompactSpace V] in
/-- Pass a comparison of the two restricted chart images back to a
neighborhood of the source point. -/
private theorem source_comparison (μ ν : Measure V) (x : V) (a : ℝ≥0∞)
    {s : Set F} (hs : IsOpen s) (hx : chartAt F x x ∈ s)
    (he : ((μ.restrict (chartAt F x).source).map (chartAt F x)).restrict s ≤
      a • ((ν.restrict (chartAt F x).source).map (chartAt F x)).restrict s) :
    ∃ U : Set V, IsOpen U ∧ x ∈ U ∧ μ.restrict U ≤ (a • ν).restrict U := by
  classical
  let c := chartAt F x
  let U := c.source ∩ c ⁻¹' s
  refine ⟨U, c.isOpen_inter_preimage hs, ⟨mem_chart_source F x, hx⟩, ?_⟩
  rw [Measure.restrict_smul]
  apply Measure.le_iff.mpr
  intro A hA
  let g : F → V := c.target.piecewise c.symm (fun _ => x)
  have hg : Measurable g :=
    c.symm.continuousOn.measurable_piecewise continuous_const.continuousOn
      c.open_target.measurableSet
  have hgc (y : V) (hy : y ∈ c.source) : g (c y) = y := by
    unfold g
    rw [Set.piecewise_eq_of_mem _ _ _ (c.map_source hy), c.left_inv hy]
  let B := g ⁻¹' A
  have hB : MeasurableSet B := hA.preimage hg
  have hset : c ⁻¹' (B ∩ s) ∩ c.source = A ∩ U := by
    ext y
    change (g (c y) ∈ A ∧ c y ∈ s) ∧ y ∈ c.source ↔ y ∈ A ∧ y ∈ c.source ∧ c y ∈ s
    constructor
    · rintro ⟨⟨ha, hz⟩, hy⟩
      rw [hgc y hy] at ha
      exact ⟨ha, hy, hz⟩
    · rintro ⟨ha, hy, hz⟩
      rw [hgc y hy]
      exact ⟨⟨ha, hz⟩, hy⟩
  have test (ρ : Measure V) :
      (((ρ.restrict c.source).map c).restrict s) B = (ρ.restrict U) A := by
    rw [Measure.restrict_apply hB, Measure.map_apply_of_aemeasurable
      (c.continuousOn.aemeasurable c.open_source.measurableSet) (hB.inter hs.measurableSet),
      Measure.restrict_apply' c.open_source.measurableSet, hset, Measure.restrict_apply hA]
  change μ.restrict U A ≤ a * ν.restrict U A
  rw [← test, ← test]
  exact Measure.le_iff'.mp he B

omit [FiniteDimensional ℂ F] in
/-- Continuous positive densities that agree at each chart center
determine the whole Borel measure. No atlas of jointly chosen densities
or differentiability in the choice of center is required. -/
theorem center_measure_le (μ ν : Measure V) (E : Module.Basis Iₙ ℂ F)
    (h : ∀ x : V, ∃ P Q : F → ℝ, ContinuousAt P (chartAt F x x) ∧
      ContinuousAt Q (chartAt F x x) ∧ HasVolumeGerm μ E x P ∧ HasVolumeGerm ν E x Q ∧
      0 < Q (chartAt F x x) ∧ P (chartAt F x x) ≤ Q (chartAt F x x)) : μ ≤ ν := by
  have step (a : ℝ) (ha : 1 < a) : μ ≤ ENNReal.ofReal a • ν := by
    apply le_of_neighborhoods
    intro x
    obtain ⟨P, Q, cp, cq, ⟨s, hs, hx, left⟩, ⟨t, ht, hy, right⟩, pos, le⟩ := h x
    have strict := le.trans_lt (lt_mul_of_one_lt_left pos ha)
    have near := cp.eventually_lt (cq.const_mul a) strict
    obtain ⟨U, sub, op, mem⟩ := mem_nhds_iff.mp
      (inter_mem ((hs.inter ht).mem_nhds ⟨hx, hy⟩) near)
    apply source_comparison μ ν x _ op mem
    rw [← Measure.restrict_restrict_of_subset (show U ⊆ s from fun _ h => (sub h).1.1),
      left, Measure.restrict_restrict_of_subset (show U ⊆ s from fun _ h => (sub h).1.1),
      ← Measure.restrict_restrict_of_subset (show U ⊆ t from fun _ h => (sub h).1.2)
        (μ := (ν.restrict (chartAt F x).source).map (chartAt F x)), right,
      Measure.restrict_restrict_of_subset (show U ⊆ t from fun _ h => (sub h).1.2),
      restrict_withDensity op.measurableSet, restrict_withDensity op.measurableSet,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem op.measurableSet] with z hz
    change ENNReal.ofReal (P z) ≤ ENNReal.ofReal a * ENNReal.ofReal (Q z)
    rw [← ENNReal.ofReal_mul (zero_le_one.trans ha.le)]
    exact ENNReal.ofReal_le_ofReal (sub hz).2.le
  intro A
  have tend : Tendsto (fun a : ℝ => ENNReal.ofReal a) (𝓝[>] 1) (𝓝 1) := by
    simpa using ENNReal.continuous_ofReal.continuousWithinAt
      (s := Set.Ioi 1) (x := (1 : ℝ)) |>.tendsto
  have lim := ENNReal.Tendsto.mul_const (b := ν A) tend (Or.inl one_ne_zero)
  rw [one_mul] at lim
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact Measure.le_iff'.mp (step a ha) A

end MMPCheck.LocalFrame
end
