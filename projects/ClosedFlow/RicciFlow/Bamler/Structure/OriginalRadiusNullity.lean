/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AllCenterLimitParabolicMass
import RicciFlow.Bamler.Structure.ParabolicCoverNullity
import RicciFlow.Bamler.Structure.OriginalTailMassInputs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.OuterMeasure.Basic

/-! # Local nullity of the original-limit radius-zero set

Finite sublevel covers and the all-center terminal-probability estimate give
measurable real-time majorants.  Their integrated decay yields almost-everywhere
nullity; the stronger pointwise decay yields nullity at every time in the band.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open Bamler Bamler.MetricFlow Bamler.SmoothFlow Bamler.MetricFlow.Correspondence
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators

attribute [local instance] Classical.propDecidable

universe u v
namespace RicciFlow.Bamler.Structure

private local instance {n : ℕ} [NeZero n] :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

variable {n Δ : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, CompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    {D : ℕ → RealTimeInterval}

private local instance (i : ℕ) : MeasurableSpace (M i) := borel (M i)
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩

/-- A small-radius sublevel cover of the original-limit radius-zero locus has
zero mass for the original terminal probability, almost everywhere in time;
with two additional powers of decay it has zero mass at every evaluated time. -/
theorem radius_zero_local_nullity_of_original_sequence_sublevel_covers
    (S : ∀ i, SolutionOn (I := 𝓡 n) (M := M i) (D i))
    (hi : ∀ i, OrdConnected (D i).carrier)
    (hregular : ∀ i, interior (D i).carrier ⊆ (D i).regular)
    (hf : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (S i).base.metric (D i).carrier)
    {K : ∀ i, KernelFunction (M i)}
    (hK : ∀ i, IsEvolvingHeatKernelOn (S i).base.metric (D i).carrier (K i))
    {a u v T Y L δ m σ r₀ C₀ η : ℝ}
    (hT : ∀ i, IsGreatest (D i).carrier T)
    (hslab : ∀ i, Icc a T ⊆ (D i).carrier)
    (huv : u ≤ v) (hδ : 0 < δ) (hbuffer : δ ≤ u - a)
    (hspan : T - u ≤ L) (hm : 0 < m) (hgap : m ≤ T - v)
    (hσ : 0 < σ) (p : ∀ i, M i)
    (hN : ∀ i, -Y ≤ pointedNashEntropy (S i).base.metric (K i) u T (p i))
    (hr₀ : 0 < r₀) (hC₀ : 0 ≤ C₀) (hη : 0 < η) (hηΔ : η < (Δ : ℝ)) :
    ∀ {Iinf 𝓐 J : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf),
      let sources : ∀ i, MetricFlowPair.{u} (D i).carrier := fun i =>
        MetricFlowPair.ofConjugateHeatFlowSupport
          ((metricFlowOfRicciFlowOn (hi i) (hf i) (hK i)).conjugateHeatKernelOfGreatest
            (hT i) (p i))
      let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun i => (D i).carrier)
      let P : ∀ o, MetricFlowPair.{u} (domains o) := fun o =>
        match o with | none => Pinf | some i => sources i
      ∀ (C : Correspondence.{u, v} (fun o => (P o).flow) 𝓐),
        MetricFlowPair.ConvergesWithinOnCompacts P C J →
        OrdConnected Iinf → OrdConnected Pinf.times → a ∈ Pinf.times →
        ∀ {Hc : ℝ≥0}, Pinf.flow.IsHConcentrated Hc →
        ∀ (w : Pinf.times), v < (w : ℝ) →
        ∀ (R : Pinf.flow.SpaceTime → ℝ≥0∞) (U : Set Pinf.flow.SpaceTime),
          (∀ z ∈ U, a + σ ≤ (z.time : ℝ)) →
          (∀ (r : ℝ≥0), (r : ℝ) ∈ Ioc (0 : ℝ) r₀ →
            ∃ c : Finset Pinf.flow.SpaceTime,
              (c : Set _) ⊆ {z | z ∈ U ∧ R z ≤ (r : ℝ≥0∞)} ∧
              (c.card : ℝ) ≤ C₀ * (r : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - η) ∧
              ∀ z ∈ U, R z ≤ (r : ℝ≥0∞) →
                ∃ q ∈ c, ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Pinf.times,
                  z ∈ Pinf.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb) →
          (∃ G : Set ℝ, MeasurableSet G ∧ volume Gᶜ = 0 ∧
            ∀ s : Pinf.times, (s : ℝ) ∈ Icc u v → (s : ℝ) ∈ G →
              (Pinf.conjugate.probability s : Measure (Pinf.flow.Slice s))
                {y | (⟨s, y⟩ : Pinf.flow.SpaceTime) ∈ U ∧
                  R (⟨s, y⟩ : Pinf.flow.SpaceTime) = 0} = 0) ∧
          (η < (Δ : ℝ) - 2 →
            ∀ s : Pinf.times, (s : ℝ) ∈ Icc u v →
              (Pinf.conjugate.probability s : Measure (Pinf.flow.Slice s))
                {y | (⟨s, y⟩ : Pinf.flow.SpaceTime) ∈ U ∧
                  R (⟨s, y⟩ : Pinf.flow.SpaceTime) = 0} = 0) := by
  intro Iinf 𝓐 J Pinf sources domains P C hconv hIinf hTimes ha Hc hH w hw
  have hTuv : u < T := by linarith only [huv, hm, hgap]
  have hL : 0 ≤ L := by linarith only [hspan, hTuv]
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let Cmass : ℝ := transportSliceKernelMassConstant n Y L δ (m / 2) 3 2 3 1
  have hCmass : 0 < Cmass :=
    transportSliceKernelMassConstant_pos hn Y 3 2 3 hL hδ (by linarith only [hm]) (by norm_num)
  have massFactory := exists_unitParabolicNeighborhood_mass_bound_at_every_limit_point
    S hi hregular hf hK hT hslab huv hδ hbuffer hspan hm hgap hσ p hN
    Pinf C hconv hIinf hTimes ha hH w hw
  intro R U hU hcover
  exact radius_zero_local_nullity_of_sublevel_covers Pinf.flow Pinf.conjugate
    hTimes ha hσ hr₀ hC₀ hCmass hη hηΔ R U
    (fun q hq s hs r hcap => by
      simpa only [Cmass, finrank_euclideanSpace_fin] using
        massFactory q (hU q hq) s hs r hcap)
    hU hcover

/-- The local nullity estimate on the same selected limit and the same radius
needs entropy anchors only eventually. A single source tail is chosen before
all centers and radii, and the target probability is retained. -/
theorem radius_zero_local_nullity_of_eventual_original_sequence_sublevel_covers
    (S : ∀ i, SolutionOn (I := 𝓡 n) (M := M i) (D i))
    (hi : ∀ i, OrdConnected (D i).carrier)
    (hregular : ∀ i, interior (D i).carrier ⊆ (D i).regular)
    (hf : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (S i).base.metric (D i).carrier)
    {K : ∀ i, KernelFunction (M i)}
    (hK : ∀ i, IsEvolvingHeatKernelOn (S i).base.metric (D i).carrier (K i))
    {a u v T τ₀ Y L δ m σ r₀ C₀ η : ℝ}
    (hT : ∀ i, IsGreatest (D i).carrier T)
    (hτ₀ : 0 < τ₀) (hanchor : ∀ᶠ i in atTop, T - τ₀ ∈ (D i).carrier)
    (huv : u ≤ v) (hδ : 0 < δ) (hbuffer : δ ≤ u - a)
    (hspan : T - u ≤ L) (hm : 0 < m) (hgap : m ≤ T - v)
    (hσ : 0 < σ) (p : ∀ i, M i)
    (hN : ∀ᶠ i in atTop, -Y ≤
      pointedNashEntropy (S i).base.metric (K i) (T - τ₀) T (p i))
    (hr₀ : 0 < r₀) (hC₀ : 0 ≤ C₀) (hη : 0 < η) (hηΔ : η < (Δ : ℝ)) :
    ∀ {Iinf 𝓐 J : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf),
      let sources : ∀ i, MetricFlowPair.{u} (D i).carrier := fun i =>
        MetricFlowPair.ofConjugateHeatFlowSupport
          ((metricFlowOfRicciFlowOn (hi i) (hf i) (hK i)).conjugateHeatKernelOfGreatest
            (hT i) (p i))
      let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun i => (D i).carrier)
      let P : ∀ o, MetricFlowPair.{u} (domains o) := fun o =>
        match o with | none => Pinf | some i => sources i
      ∀ (C : Correspondence.{u, v} (fun o => (P o).flow) 𝓐),
        MetricFlowPair.ConvergesWithinOnCompacts P C J →
        OrdConnected Iinf → OrdConnected Pinf.times → a ∈ Pinf.times →
        IsGreatest Pinf.times T →
        ∀ {Hc : ℝ≥0}, Pinf.flow.IsHConcentrated Hc →
        ∀ (w : Pinf.times), v < (w : ℝ) →
        ∀ (R : Pinf.flow.SpaceTime → ℝ≥0∞) (U : Set Pinf.flow.SpaceTime),
          (∀ z ∈ U, a + σ ≤ (z.time : ℝ)) →
          (∀ (r : ℝ≥0), (r : ℝ) ∈ Ioc (0 : ℝ) r₀ →
            ∃ c : Finset Pinf.flow.SpaceTime,
              (c : Set _) ⊆ {z | z ∈ U ∧ R z ≤ (r : ℝ≥0∞)} ∧
              (c.card : ℝ) ≤ C₀ * (r : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - η) ∧
              ∀ z ∈ U, R z ≤ (r : ℝ≥0∞) →
                ∃ q ∈ c, ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Pinf.times,
                  z ∈ Pinf.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb) →
          (∃ G : Set ℝ, MeasurableSet G ∧ volume Gᶜ = 0 ∧
            ∀ s : Pinf.times, (s : ℝ) ∈ Icc u v → (s : ℝ) ∈ G →
              (Pinf.conjugate.probability s : Measure (Pinf.flow.Slice s))
                {y | (⟨s, y⟩ : Pinf.flow.SpaceTime) ∈ U ∧
                  R (⟨s, y⟩ : Pinf.flow.SpaceTime) = 0} = 0) ∧
          (η < (Δ : ℝ) - 2 →
            ∀ s : Pinf.times, (s : ℝ) ∈ Icc u v →
              (Pinf.conjugate.probability s : Measure (Pinf.flow.Slice s))
                {y | (⟨s, y⟩ : Pinf.flow.SpaceTime) ∈ U ∧
                  R (⟨s, y⟩ : Pinf.flow.SpaceTime) = 0} = 0) := by
  intro Iinf 𝓐 J Pinf sources domains P C hconv hIinf hTimes ha hTInf Hc hH w hw R U hU hcover
  have hslabInf : Icc a T ⊆ Pinf.times := hTimes.out ha hTInf.1
  have hincl : ∀ c d, Icc c d ⊆ Pinf.times →
      ∀ᶠ k in atTop, Icc c d ⊆ (D k).carrier := by
    intro c d hcd
    exact (hconv c d (hcd.trans Pinf.subset)).2.1.mono fun k hk => hk.1
  obtain ⟨N, hκ, hsource, hNu, _⟩ :=
    exists_tail_allCenter_source_inputs_of_eventual_anchor S hi hregular hf hK Pinf
      hτ₀ hanchor hincl p hN id strictMono_id hslabInf huv hδ hbuffer hm hgap
  let κ : ℕ → ℕ := fun k => k + N
  let Ctail := C.reindex (Option.map κ)
  have hconvTail := hconv.comp_strictMono hκ
  have hslab : ∀ k, Icc a T ⊆ (D (κ k)).carrier := by
    intro k t ht
    exact hsource k ⟨(min_le_left a (T - τ₀)).trans ht.1, ht.2⟩
  exact radius_zero_local_nullity_of_original_sequence_sublevel_covers.{u, v}
    (fun k => S (κ k)) (fun k => hi (κ k)) (fun k => hregular (κ k))
    (fun k => hf (κ k)) (fun k => hK (κ k)) (fun k => hT (κ k)) hslab
    huv hδ hbuffer hspan hm hgap hσ (fun k => p (κ k)) hNu hr₀ hC₀ hη hηΔ
    Pinf (by
      convert Ctail using 1
      · funext o; cases o <;> rfl
      · apply Function.hfunext
        · rfl
        · intro o o' hoo
          cases hoo
          cases o <;> rfl) (by
      convert hconvTail using 1
      · funext o; cases o <;> rfl
      · apply Function.hfunext
        · rfl
        · intro o o' hoo
          cases hoo
          cases o <;> rfl
      · exact cast_heq _ Ctail) hIinf hTimes ha hH w hw R U hU hcover

end RicciFlow.Bamler.Structure
