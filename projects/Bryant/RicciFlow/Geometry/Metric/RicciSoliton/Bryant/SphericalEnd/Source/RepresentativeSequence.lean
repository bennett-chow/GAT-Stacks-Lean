/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.TangentRepresentative
import RicciFlow.Bamler.MetricFlow.PairConvergenceUniqueness
import RicciFlow.Bamler.MetricFlow.PairQuotientDistance

/-! # Realizing physical convergence to the future-continuous tangent

Local pair distances are intrinsic, so replacing the measured limit by an
almost-always isometric representative costs zero on each compact interval.
Bamler II, journal Theorem 6.6, realizes the resulting convergence in a
complete separable correspondence that embeds every actual time of the new limit.
-/
noncomputable section
open Set Filter MeasureTheory Bamler TopologicalSpace
open scoped Topology ENNReal NNReal
universe u v
namespace Bamler.MetricFlowPair
variable {K₁ K₂ : Set ℝ}

/-- Restriction of the same almost-always isometry to a time window. Extracted
from Bennett Chow's `EuclideanFlowTangent.lean`, revision `f563ae1b`. -/
def AEIsometry.restrictWindow {P : MetricFlowPair.{u} K₁} {Q : MetricFlowPair.{u} K₂}
    (φ : AEIsometry P Q) {W : Set ℝ} (h₁ : W ⊆ K₁) (h₂ : W ⊆ K₂) :
    AEIsometry (P.restrict h₁) (Q.restrict h₂) where
  times := W ∩ φ.times
  subset_left _ ht := ⟨ht.1, φ.subset_left ht.2⟩
  subset_right _ ht := ⟨ht.1, φ.subset_right ht.2⟩
  null_left := by
    refine measure_mono_null ?_ φ.null_left
    exact fun _ ht => ⟨ht.1.2, fun h => ht.2 ⟨ht.1.1, h⟩⟩
  null_right := by
    refine measure_mono_null ?_ φ.null_right
    exact fun _ ht => ⟨ht.1.2, fun h => ht.2 ⟨ht.1.1, h⟩⟩
  iso :=
    { slice := fun t => φ.iso.slice ⟨t, t.2.2⟩
      map_kernel := fun s t hst x => φ.iso.map_kernel ⟨s, s.2.2⟩ ⟨t, t.2.2⟩ hst x }
  map_probability t := φ.map_probability ⟨t, t.2.2⟩

/-- Replace the limit of a compact-window convergence by an almost-always
isometric measured pair in a correspondence covering its full actual domain. -/
theorem ConvergesWithinOnCompacts.exists_representative_correspondence
    {I : Option ℕ → Set ℝ} {A : Set ℝ} {P : ∀ i, MetricFlowPair.{u} (I i)}
    {C : MetricFlow.Correspondence.{u, v} (fun i => (P i).flow) A}
    (hc : ConvergesWithinOnCompacts P C ∅) (hI : (I none).OrdConnected)
    (W : ∀ i, MetricFlowPair.{u} (I i)) (hn : ∀ n, W (some n) = P (some n))
    (e : (P none).AEIsometry (W none)) :
    ∃ D : MetricFlow.Correspondence.{u, u} (fun i => (W i).flow) (I none),
      (∀ t, CompleteSpace (D.Space t)) ∧ (∀ t, SeparableSpace (D.Space t)) ∧
      D.times none = (W none).times ∧ ConvergesWithinOnCompacts W D ∅ := by
  apply exists_convergesWithinOnCompacts W hI
  intro a b hab ε hε
  obtain ⟨hz, hwin, hd⟩ := hc a b hab
  filter_upwards [hwin, hd.eventually_lt_const hε] with n hsub hdist
  refine ⟨hsub.1, ?_⟩
  rw [hn]
  have he : ((P none).restrict hab).IsAEIsometricOn ((W none).restrict hab) (∅ ∩ Icc a b) :=
    ⟨e.restrictWindow hab hab, by simp [AEIsometry.IsFullyDefinedOn]⟩
  rw [← he.fDistance_eq_right]
  exact (fDistance_restrict_le_fDistanceWithin P C n hsub.1 hab hz).trans_lt hdist

end Bamler.MetricFlowPair
namespace BryantBlueprint.PhysicalTangentSequence
open MetricFlowPair Bamler.SmoothFlow
variable {S : ClosedFlowSource.{u}} {Q V : MetricFlowPair.{u} (Iic (0 : ℝ))}
attribute [local instance] scale_ne secondScale_ne

/-- An almost-always measure-preserving isometry retaining the pole produces
a physical realization at exactly the same finite indices, poles and scales. -/
theorem nonempty_of_tangent_isometry (R : PhysicalTangentSequence S Q)
    (e : Q.AEIsometry V) (hz : 0 ∈ e.times) : Nonempty (PhysicalTangentSequence S V) := by
  let W := rescaledPairFamily (fun n =>
    (S.flow.rescaledPointedPair (R.time n) (R.pole n) (R.scale n)).pointedPast
      ⟨R.secondTime, R.actual n⟩ (R.secondPole n)) R.secondTime V R.secondScale
  obtain ⟨D, hcomplete, hsep, htimes, hconv⟩ :=
    R.converges.exists_representative_correspondence ordConnected_Iic W (fun _ => rfl) e
  exact ⟨{ R with
    terminal := (e.hasSingletonSlice_iff ⟨0, hz⟩).mp R.terminal
    correspondence := D
    complete := hcomplete
    separable := hsep
    times_eq := htimes
    converges := hconv }⟩

/-- The original closed physical flows also converge to a future-continuous
representative with the same a.e. round slices and true terminal pole. -/
theorem exists_realized_futureContinuous_tangent (R : PhysicalTangentSequence S Q) :
    ∃ (V : MetricFlowPair.{u} (Iic (0 : ℝ))) (e : Q.AEIsometry V),
      0 ∈ e.times ∧ Nonempty (PhysicalTangentSequence S V) ∧ V.times = Iic 0 ∧
      V.HasSingletonSlice 0 ∧ V.flow.IsHConcentrated (bamlerHn 4) ∧
      V.flow.IsFutureContinuous ∧ ∀ t : V.times, V.conjugate.variance t ≤
        ENNReal.ofReal ((bamlerHn 4 : ℝ) * -(t : ℝ)) := by
  obtain ⟨V,e,hz,hV,hVz,hc,hf,hv⟩ := R.exists_futureContinuous_tangent
  exact ⟨V,e,hz,R.nonempty_of_tangent_isometry e hz,hV,hVz,hc,hf,hv⟩

end BryantBlueprint.PhysicalTangentSequence

namespace Bamler.MetricFlow
variable {I : Set ℝ} {F : MetricFlow.{u} I} {t : I} {p : F.Slice t}
    {Q V : MetricFlowPair.{u} (Iic (0 : ℝ))} {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)]

/-- A representative isometry retaining the vertex transports the original
physical tangent convergence at every depth and at exactly the same scales. -/
theorem IsTangentFlowAlong.of_aeIsometry (h : F.IsTangentFlowAlong t p Q l)
    (e : Q.AEIsometry V) (he : 0 ∈ e.times) : F.IsTangentFlowAlong t p V l := by
  refine ⟨(e.hasSingletonSlice_iff ⟨0, he⟩).mp h.1, ?_, h.2.2⟩
  intro T hT
  apply (h.2.1 T hT).congr
  intro n
  exact (e.restrictWindow (tangentWindow_subset_Iic I t (l n) T) _).fDistance_eq_right
    (empty_subset _) _

end Bamler.MetricFlow
