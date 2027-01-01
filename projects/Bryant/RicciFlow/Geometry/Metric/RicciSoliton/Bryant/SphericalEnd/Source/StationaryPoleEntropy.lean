/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationaryTangentRebase
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationarySeedRigidity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RecenteredNashScale

/-! # One measured round seed supplies a physical entropy floor at every spacetime pole -/
noncomputable section
open Set Filter Function Topology TopologicalSpace MeasureTheory Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped ENNReal NNReal Topology
universe u
namespace BryantBlueprint.SphericalEnd
variable {X : Type u} [TopologicalSpace X] {P : MetricFlowPair.{u} (Iio (0 : ℝ))}
    (hdom : Iio (0 : ℝ) ⊆ P.times) {e : SliceCoordinates X (P.flow.restrict hdom)}
    {d : X → X → ℝ≥0∞} {sm : (X → ℝ) → Prop} {L : (X → ℝ) → X → ℝ}
    (he : IsGeometricPresentation e (fun _ => d) sm (fun _ => L))
    (hcut : ∀ (K U : Set X), IsCompact K → IsOpen U → K ⊆ U →
      ∃ φ : X → ℝ, sm φ ∧ Continuous φ ∧ HasCompactSupport φ ∧
        EqOn φ 1 K ∧ support φ ⊆ U ∧ ∀ x, φ x ∈ Icc 0 1)
include hdom he hcut in
/-- The full set of measured tangents at infinity is the same at every spacetime
point of the original ancient stationary metric-flow pair. -/
theorem stationary_tangent_at_infinity_iff {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (s : P.times) (p : P.flow.Slice s) (t : P.times) (q : P.flow.Slice t) :
    P.IsTangentFlowAtInfinity s p Q ↔ P.IsTangentFlowAtInfinity t q Q := by
  let a : Iio (0 : ℝ) := ⟨s,P.subset s.2⟩
  let b : Iio (0 : ℝ) := ⟨t,P.subset t.2⟩
  let x := (e a).symm p
  let q' : P.flow.Slice t := e b x
  let G := P.flow.restrict hdom
  let : MetrizableSpace X := (e a).isEmbedding.metrizableSpace
  let : SecondCountableTopology X := (e a).isEmbedding.secondCountableTopology
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  let : WeaklyLocallyCompactSpace X := ⟨fun x => by
    obtain ⟨φ,_,hc,hK,hone,_,_⟩ := hcut {x} univ isCompact_singleton isOpen_univ (subset_univ _)
    have hx : φ x = 1 := hone (mem_singleton x)
    refine ⟨tsupport φ,hK,?_⟩
    apply Filter.mem_of_superset ((isOpen_Ioi.preimage hc).mem_nhds
      (show 0 < φ x by rw [hx]; norm_num))
    exact fun _ h => subset_closure (Function.mem_support.mpr (ne_of_gt h))⟩
  have hsup (r : Iio (0 : ℝ)) : G.sliceSupport r = univ := by
    have hr : (r : ℝ) < 0 := r.2
    let r' : Iio (0 : ℝ) := ⟨(r : ℝ)/2,div_neg_of_neg_of_pos hr (by norm_num)⟩
    let μ := P.conjugate.restrict P.flow hdom
    have hrr : r < r' := by change (r : ℝ) < (r : ℝ)/2; linarith only [hr]
    exact (μ.support_eq_sliceSupport G r r' hrr).symm.trans (P.fullSupport ⟨r,hdom r.2⟩)
  have hx : e a x = p := (e a).apply_symm_apply p
  have htime := stationary_tangentFlowAtInfinity_iff_change_time he hcut hsup a b x Q
  rw [hx] at htime
  exact (MetricFlowPair.isTangentFlowAtInfinity_iff.trans
    ((P.flow.isTangentFlowAtInfinity_restrict_of_eq hdom P.subset a p Q).symm.trans
      (htime.trans ((P.flow.isTangentFlowAtInfinity_restrict_of_eq hdom P.subset b q' Q).trans
        MetricFlowPair.isTangentFlowAtInfinity_iff.symm)))).trans
    (P.isTangentFlowAtInfinity_iff_of_same_time t q' q Q)

include hdom he hcut in
/-- At every spacetime pole and for any prescribed original first blowup sequence,
the round-seed realization can be chosen together with an anchored first entropy
floor, and all blowdowns at this pole realize exactly that same physical entropy. -/
theorem exists_seed_entropy_profile_at_every_spacetime_point
    {S : ClosedFlowSource.{u}} {t₀ : ℕ → Ico 0 S.endTime}
    {p₀ : ∀ n, S.flow.Slice (t₀ n)} {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)]
    (hc : FConvergesOnCompactIntervals
      (fun n => S.flow.rescaledPointedPair (t₀ n) (p₀ n) (l n)) P)
    (hP : P.flow.IsHConcentrated (bamlerHn 4)) {s : P.times} {p : P.flow.Slice s}
    {Q₀ : MetricFlowPair.{u} (Iic (0 : ℝ))} (h₀ : P.IsTangentFlowAtInfinity s p Q₀)
    (t : P.times) (q : P.flow.Slice t) :
    ∃ E₀ : EntropyFlatTangent S Q₀, Nonempty (FirstScaleNashProfile S P t q t₀ p₀ l E₀.entropy) ∧
      ∀ Q : MetricFlowPair.{u} (Iic (0 : ℝ)), P.IsTangentFlowAtInfinity t q Q →
        ∃ E : EntropyFlatTangent S Q, E.entropy = E₀.entropy :=
  exists_seed_entropy_profile_at_every_point hc hP
    ((stationary_tangent_at_infinity_iff hdom he hcut s p t q).mp h₀) q

end BryantBlueprint.SphericalEnd
