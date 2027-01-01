/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.AllPoleRoundSlab
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MarkedStationaryPast
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldSingularEntropyTest

/-! # An entropy-controlled closed-flow sequence at the prescribed raw orbifold pole -/
noncomputable section
open Set Filter Metric MeasureTheory Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow RicciFlow.Bamler.Entropy
open BryantBlueprint BryantBlueprint.SphericalEnd Real
open scoped Topology Manifold ContDiff ENNReal NNReal
universe u
namespace BryantOrbifold
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {X : Type u} [MetricSpace X] {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}

/-- Choosing any spatial orbifold point before selecting the closed-flow subsequence
fixes the pole for its Nash floor, its radius atlas, and its geometric presentation. -/
theorem CylindricalModel.exists_marked_round_slab (H : CylindricalModel g f) (x : X)
    (b : Iio (0 : ℝ)) {a : ℝ} (ha : a < b) :
    ∃ (S : ClosedFlowSource.{u}) (P : MetricFlowPair.{u} (Iio (0 : ℝ)))
      (hdom : Iio (0 : ℝ) ⊆ P.times) (e : SliceCoordinates X (P.flow.restrict hdom)),
      IsGeometricPresentation e (fun _ => g.lengthEDist) (SmoothOnLifts A)
        (fun _ => driftedHeatOperator g f) ∧ P.flow.IsHConcentrated (bamlerHn 4) ∧
      ∃ (t : ℕ → Ico 0 S.endTime) (p : ∀ n, S.flow.Slice (t n)) (l : ℕ → ℝ≥0)
        (_ : ∀ n, NeZero (l n)) (B : FirstBlowupSlab S t p l a b),
        let hW : Ioc a (b : ℝ) ⊆ P.times := fun _ hs => hdom (hs.2.trans_lt b.2)
        let ν := P.closedPointedPastMeasure ⟨b,hdom b.2⟩ (e b x) hW B.greatest
        let Q := ofConjugateHeatFlowSupport ν
        (∃ y : Q.flow.Slice ⟨b,B.greatest.1⟩, Nonempty (B.RadiusAtlas ν y)) ∧
        ∀ s ∈ Ioo a (b : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
          log 2 + log π / 2 - 3 / 2 - ε < pointedNashEntropy (B.metric n)
            (B.normalizedKernel n (B.kernel n)) s b (B.physicalPole n) := by
  let : CompleteSpace X := H.complete
  let : ProperSpace X := properSpace_of_complete_chain_metric H.length
  obtain ⟨P,⟨S,hB⟩,⟨s,q,Q,hQ,hround⟩,hdom,e,he⟩ := H.limits
  have hcut (K U : Set X) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
      ∃ φ : X → ℝ, SmoothOnLifts A φ ∧ Continuous φ ∧ HasCompactSupport φ ∧
        EqOn φ 1 K ∧ Function.support φ ⊆ U ∧ ∀ y, φ y ∈ Icc 0 1 := by
    obtain ⟨φ,hcomp,hone,hsup,h01⟩ := A.exists_smooth_cutoff hK hU hKU
    exact ⟨φ,φ.smooth_lift,φ.continuous,hcomp,hone,subset_closure.trans hsup,h01⟩
  obtain ⟨t,p,l,hl,_,hc⟩ := hB.2
  let := hl
  obtain ⟨B,_,hD,hfloor⟩ := exists_round_entropy_radiusAtlas_at_every_pole hB hdom he hcut hc
    hQ hround ⟨b,hdom b.2⟩ (e b x) ha
  refine ⟨S,P,hdom,e,he,S.isHConcentrated_of_stationary_presentation hB hdom he hcut,
    t,p,l,hl,B,hD,?_⟩
  intro v hv ε hε
  simpa only [sub_sub_cancel] using hfloor ((b : ℝ)-v) (sub_pos.mpr hv.2)
    (by simpa only [sub_sub_cancel] using hv.1.le) ε hε

end BryantOrbifold
