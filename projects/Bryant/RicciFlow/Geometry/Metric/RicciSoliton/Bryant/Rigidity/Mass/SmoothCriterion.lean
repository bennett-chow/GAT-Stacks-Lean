/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.MatchedIntegrability

/-! # Smooth matched-end Bryant rigidity from the positive mass theorem

The external assertion below is the four-dimensional smooth, boundaryless, Euclidean-end
equality case. It is applied to an arbitrary metric and its actual Riemannian volume.
See Schoen–Yau, Lee–Parker (Theorem 10.1 and Lemma 10.7), and the isolated-orbifold
formulation of Ju–Viaclovsky (Theorem 1.9).
-/

open Set Filter Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
noncomputable section
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "δ" => euclideanMetric (E := Euc 4)

variable (M : Type*) [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The smooth special case of the positive mass input, with order-two coordinates and zero
ADM mass. The chart covers the entire complement of a compact set at every larger radius. -/
def SmoothPositiveMassRigidity : Prop :=
  ∀ (g : SmoothRiemannianMetric I₄ M) (e : PartialDiffeomorph I₄ I₄ (Euc 4) M ∞)
    (r₀ : ℝ), ConnectedSpace M → RiemannianMetricComplete g →
    0 < r₀ → e.source = {y | r₀ < ‖y‖} → (∀ S > r₀, IsCompact (e '' {y | S < ‖y‖})ᶜ) →
    (∀ x, 0 ≤ metricScalarAt g x) →
    Integrable (metricScalarAt g) (riemannianVolumeMeasure (I := I₄) (M := M) g) →
    let G := fun i j y => chartForm g e y (coordinateAxis i) (coordinateAxis j)
    (∀ k : ℕ, ∃ C > 0, ∃ S ≥ r₀, ∀ z : Euc 4, S < ‖z‖ → ∀ i j : Fin 4,
      ‖iteratedFDeriv ℝ k (fun y => G i j y - if i = j then 1 else 0) z‖ ≤
        C * ‖z‖ ^ (-((2 : ℝ) + k))) →
    HasADMMass G 0 → ∃ E : M ≃ₘ⟮I₄, I₄⟯ Euc 4, Diffeomorph.pullbackMetricCross δ E = g

variable {M}

/-- All hypotheses about the modified metric are discharged before invoking mass rigidity. -/
theorem BryantModel.smoothCriterion (m : BryantModel) (hPM : SmoothPositiveMassRigidity M) :
    SmoothCriterionFor (M := M) m.metric m.potential m.polar := by
  intro g f hsol c hm
  have hB0 := m.profiles.tip_scalar m.radial
  have hB' := m.profiles.tip_scalar_deriv m.radial
  have hc := hm.phase_nonneg hsol m.reference m.profiles.scalar_smooth hB0 hB'.deriv
  have hs := hm.slide hsol m.reference m.profiles.scalar_smooth hB0
  rw [max_eq_right hc] at hs
  have hsign (x : M) : 0 ≤ metricScalarAt (m.shiftedMetric g f c) x :=
    (hsol.scalar_conformal_shift_nonneg_iff m.profiles.logFactor_smooth hB0 hB'
      (fun _ hz => (m.reference.range_pos hz).2) m.mass_profile_ode hc x).mpr (hs x)
  have hcomp := hsol.complete_conformal_shift m.profiles.logFactor_smooth m.logFactor_mono hc
  have hint := m.integrable_shifted_scalar hsol hm
  obtain ⟨s, e, h₀, hz, he, ht, hf, _, _, hG⟩ := hm
  let χ := (m.massChart h₀ hz).trans e
  have hrapid := m.massChart_metric_rapid h₀ hz e he hf hG
  have haxes (i j : Fin 4) : RapidJetDecay (fun y => chartForm (m.shiftedMetric g f c) χ y
      (coordinateAxis i) (coordinateAxis j) - if i = j then 1 else 0) := by
    simpa only [inner_coordinateAxis] using hrapid (coordinateAxis i) (coordinateAxis j)
  obtain ⟨E, hE⟩ := hPM (m.shiftedMetric g f c) χ (m.massRadius (s + c)) hsol.1 hcomp
    (m.massRadius_pos hz) (m.massComposite_source h₀ hz e he)
    (fun _ hS => m.massChart_compact_complement h₀ hz e he ht hf hsol.2.2.2.2.1
      hsol.2.2.2.2.2.1 hS) hsign hint (order_two_of_rapid haxes _) (zero_adm_of_rapid haxes)
  apply m.identifies_of_euclidean_pullback hsol _ E hE
  exact ⟨s, e, h₀, hz, he, ht, hf, ‹_›, ‹_›, hG⟩

end BryantBlueprint
