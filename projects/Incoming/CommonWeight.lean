/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu volume comparison.
-/
import AdaptedGenerators
import DescendChart
import ProjectiveSectionBound

/-! # The common-open weight for the prescribed outgoing measure -/

noncomputable section
open AlgebraicGeometry CategoryTheory Filter Manifold ComplexManifold
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff _root_.Topology

namespace MMPCheck.Projective
attribute [local instance] ComplexManifold.realIsManifold
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "pt" => IsLocalRing.closedPoint ℂ

open MeasureTheory DifferentialGeometry.Integral.Measure

set_option maxHeartbeats 1500000 in
-- The same two structure maps occur in the topology and the field comparisons.
/-- Give the log-ratio input for every continuous positive density representing
the outgoing measure. The two original model ratios use the same reference
metric and independent Cartier norms and normalization constants. -/
theorem common_adapted_weight : CommonAdaptedWeight := by
  intro X Z Y _ _ _ _ _ _ _ _ _ _ p r s t u hp hr i j l iX iZ iY _ _ _ hi hj hl
    e f he hf onto small hy hx hz
  let := ordinaryTopology s
  let := ordinaryTopology t
  intro O _ _ F V _ _ _ _ _ _ _ _
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  intro Q a b E h R S A B ca label ho span cs μ hμ q cq hq hq'
  have cx := (ordinary_section_values s iX hi).1
  have cz := (ordinary_section_values t iZ hj).1
  have hs := fun v => onto_over_open p O ((a v).val pt) (ho v)
  have ht (v : V) : Function.Surjective (r.stalkMap ((b v).val pt)) := by
    apply onto_over_open r O
    change ((b v).val ≫ r) pt ∈ O
    rw [← label v]
    exact ho v
  have charts (v : V) : Nonempty (KltChart (fun w => (a w).val ≫ p) E v) := by
    obtain ⟨c⟩ := (A.ratio v).2.1
    exact descend_chart p (fun w => (a w).val) (cx.comp ca) (hs v) c
  have test := adapted_to_generators p r e f Q a b E h R S A B he hf hx cx cz
    label hs ht charts span
  have hS := fun v => (B.ratio v).1
  rw [unique_weight h q S cq cs hq hS (hq'.symm.trans hμ)]
  exact projective_section_bound p r s t u hp hr iX iZ iY hi hj hl e f he hf onto small
    hy hz Q a b R S label (fun v => (A.ratio v).1) hS test

end MMPCheck.Projective
end
