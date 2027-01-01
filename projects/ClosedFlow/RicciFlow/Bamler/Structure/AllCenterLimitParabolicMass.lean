/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalLimitUnitParabolicMass
import RicciFlow.Bamler.MetricFlow.PointApproximationFullTimes
import RicciFlow.Bamler.MetricFlow.ConcentrationMonotonicity
import RicciFlow.Bamler.MetricFlow.RicciFlowConcentration

/-! # Uniform mass bounds at every actual limit center

Completed Bamler II point representation supplies the approximating family;
source concentration is derived from the original Ricci flows. The actual
target's concentration and admitted future time remain explicit.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open Bamler Bamler.MetricFlow Bamler.SmoothFlow Bamler.MetricFlow.Correspondence
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.Bamler.Structure
universe u v
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]
  [∀ k, IsManifold I ∞ (M k)] [∀ k, T2Space (M k)] [∀ k, CompactSpace (M k)]
private local instance (k : ℕ) : MeasurableSpace (M k) := borel (M k)
private local instance (k : ℕ) : BorelSpace (M k) := ⟨rfl⟩

/-- Every actual limit center with the prescribed past margin has the SAME explicit bound.
No source-point family or point-convergence premise is supplied. -/
theorem exists_unitParabolicNeighborhood_mass_bound_at_every_limit_point
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := I) (M := M k) (D k))
    (hinterval : ∀ k, OrdConnected (D k).carrier)
    (hregular : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hflow : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {a u v T Y L δ m σ : ℝ}
    (hT : ∀ k, IsGreatest (D k).carrier T) (hslab : ∀ k, Icc a T ⊆ (D k).carrier)
    (huv : u ≤ v) (hδ : 0 < δ) (hbuffer : δ ≤ u - a) (hspan : T - u ≤ L)
    (hm : 0 < m) (hgap : m ≤ T - v) (hσ : 0 < σ) (p : ∀ k, M k)
    (hN : ∀ k, -Y ≤ pointedNashEntropy (S k).base.metric (K k) u T (p k)) :
    have haT : a < T := by linarith only [huv, hδ, hbuffer, hm, hgap]
    haveI : ∀ k, PreconnectedSpace (M k) :=
      fun k => (hK k a T haT (hslab k)).preconnectedSpace haT
    haveI : ∀ k, ConnectedSpace (M k) := fun k => ⟨⟨p k⟩⟩
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hinterval k) (hflow k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (p k))
    ∀ {Iinf 𝓐 J : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf),
      let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
      let P : ∀ o, MetricFlowPair.{u} (domains o) :=
        fun o => match o with | none => Pinf | some k => sources k
      ∀ (C : Correspondence.{u, v} (fun o => (P o).flow) 𝓐),
        MetricFlowPair.ConvergesWithinOnCompacts P C J →
        OrdConnected Iinf → OrdConnected Pinf.times → a ∈ Pinf.times →
        ∀ {Hc : ℝ≥0}, Pinf.flow.IsHConcentrated Hc →
          ∀ (w : Pinf.times), v < (w : ℝ) →
          ∀ (z : Pinf.flow.SpaceTime), a + σ ≤ (z.time : ℝ) →
            ∀ (s : Pinf.times), (s : ℝ) ∈ Icc u v →
              ∀ (r : ℝ≥0), (r : ℝ) ^ 2 ≤ σ / 4 →
                ∃ hb : (z.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Pinf.times,
                  (Pinf.conjugate.probability s : Measure _) {y |
                    (⟨s, y⟩ : Pinf.flow.SpaceTime) ∈
                      parabolicNeighborhood Pinf.flow z r (r ^ 2) (r ^ 2) hb} ≤
                    ENNReal.ofReal (transportSliceKernelMassConstant (Module.finrank ℝ E)
                      Y L δ (m / 2) 3 2 3 1 * (r : ℝ) ^ Module.finrank ℝ E)
 := by
  intro haT sources Iinf 𝓐 J Pinf domains P C hconv hI hTimes ha Hc hH w hw z hcenter s hs r hcap
  let : ∀ k, PreconnectedSpace (M k) :=
    fun k => (hK k a T haT (hslab k)).preconnectedSpace haT
  let : ∀ k, ConnectedSpace (M k) := fun k => ⟨⟨p k⟩⟩
  have hsource (k : ℕ) : (P (some k)).flow.IsHConcentrated
      (bamlerHn (Module.finrank ℝ E)) :=
    MetricFlow.IsHConcentrated.restrictSupport _
      (isHConcentrated_metricFlowOfRicciFlowOn (hinterval k) (hflow k) (hK k))
  have hall : ∀ o, (P o).flow.IsHConcentrated
      (max Hc (bamlerHn (Module.finrank ℝ E))) := by
    rintro (_ | k)
    · exact hH.mono (le_max_left _ _)
    · exact (hsource k).mono (le_max_right _ _)
  obtain ⟨x, hx0, hx, _⟩ :=
    (hconv.mono (empty_subset J)).exists_pointConvergesWithin_of_full_times hI
      (fun _ => Subset.rfl) (fun k => ⟨T, (hT k).1⟩) hall z
  have hmass := exists_unitParabolicNeighborhood_mass_bound_of_original_sequence
    S hinterval hregular hflow hK hT hslab huv hδ hbuffer hspan hm hgap hσ p hN
    Pinf C hconv hI hTimes ha hH w hw x hx (by simpa only [hx0] using hcenter) s hs r hcap
  subst z
  exact hmass

end RicciFlow.Bamler.Structure
