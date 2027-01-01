/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ReferenceUpperInputs
import LabelDistance
import LabelForm
import DominatedUpper

/-! # The upper comparison on the prescribed incoming labels -/

noncomputable section
open Set Filter Manifold Bundle MeasureTheory Metric ComplexManifold
open ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open DifferentialGeometry.DifferentialForm (pullback)
open scoped Topology ContDiff Manifold

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (W V N S : Type)
    [TopologicalSpace W] [ChartedSpace E W] [IsManifold 𝓘(ℂ, E) ∞ W] [T2Space W]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space V] [SigmaCompactSpace V]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    [TopologicalSpace S] [ChartedSpace E S] [IsManifold 𝓘(ℂ, E) ∞ S] [ConnectedSpace S]

local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)

set_option maxHeartbeats 1700000 in
-- Match the two restrictions with the given forms on the same regular labels.
/-- The resulting comparison uses the original terminal metric and
the full positive time distance. No distance bound is imposed on the lift. -/
theorem reference_upper : ReferenceUpper E W V N S := by
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  intro Y α ι _ _ _ w P p₀ q cp cq B A χ hb ha i hi β res h kT m U σ a c C hin
    l k hk hpr mark D _ d lab
  let : ConnectedSpace D := d.symm.surjective.connectedSpace d.symm.continuous
  let : MeasurableSpace D := borel D
  let : BorelSpace D := ⟨rfl⟩
  intro T hT μ φ g sol initial r tr dom lower O _ _ _ _ g₀ j hj iso D₁ b agree a₀ gS
  let : T2Space S := d.toHomeomorph.t2Space
  have hw := (precompose_lift d k hk hpr).1
  have eq := restart_form cp cq hb ha i hi res D (k ∘ d) hw.1
    (fun x => (mark (d x)).trans (lab x).symm)
  obtain ⟨-, -, -, -, hkT, hm, hp, -, -, _, hu, -, form, -⟩ := hin.restrictOpen D
  rw [← eq] at form
  obtain ⟨h₀, δ, hd, ht⟩ := lower
  have up : PairUpper (fun t x y => (riemannianEDistOf (g t) ((k ∘ d) x) ((k ∘ d) y)).toReal)
      (fun x y => (riemannianEDistOf (kT.restrictOpen D) x y).toReal) := by
    refine dominated_upper E D V (k ∘ d) hw hT sol (kT.restrictOpen D) h₀
      _ hu hkT.1 form ?_ (h.restrictOpen D) _ hm hp r tr dom ?_
    · obtain ⟨ε, hε, ht⟩ := initial
      refine ⟨ε, hε, ?_⟩
      filter_upwards [ht] with t bound
      intro x
      change |φ t (k (d x)) - U (p₀ (i x.val))| ≤ ε t
      rw [lab x]
      exact bound (d x)
    · exact fun _ _ => ⟨δ, hd, ht.mono fun _ h x _ => h x⟩
  let f : D ≃ₘ⟮II, II⟯ D₁ :=
    ⟨(d.trans b.symm).toEquiv, SchwarzPotential.contMDiff_real_of_complex
      (d.trans b.symm).contMDiff, SchwarzPotential.contMDiff_real_of_complex
      (d.trans b.symm).symm.contMDiff⟩
  intro x y
  obtain ⟨u, rfl⟩ := d.surjective x
  obtain ⟨v, rfl⟩ := d.surjective y
  have e : riemannianEDistOf gS (d u) (d v) =
      riemannianEDistOf (kT.restrictOpen D) u v := by
    unfold gS
    rw [riemannianEDistOf_pullbackMetricCross]
    exact (label_distance kT g₀ j hj iso D D₁ f agree u v).symm
  dsimp only
  erw [e]
  exact up u v

set_option maxHeartbeats 1700000 in
-- The given terminal form determines a second choice of horizontal reference.
/-- Use the incoming metric of the background when the horizontal inequality
is available for that form itself. -/
theorem label_upper : LabelUpper E W V N S := by
  let : MeasurableSpace V := borel V
  let : BorelSpace V := ⟨rfl⟩
  let : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  intro Y α ι _ _ _ w P p₀ q cp cq B A χ hb ha i hi β res h kT kβ m U σ a c C hin repr
    l k hk hpr mark D _ d lab
  let : ConnectedSpace D := d.symm.surjective.connectedSpace d.symm.continuous
  let : MeasurableSpace D := borel D
  let : BorelSpace D := ⟨rfl⟩
  intro T hT μ φ g sol initial r tr dom lower
  refine reference_upper E W V N S cp cq hb ha i hi res h kT m U hin l k hk hpr mark D d lab
    hT sol initial r tr dom ?_
  obtain ⟨δ, hd, ht⟩ := lower
  refine ⟨kβ.restrictOpen D, δ, hd, ?_⟩
  have hw := (precompose_lift d k hk hpr).1
  have eq := restart_form cp cq hb ha i hi res D (k ∘ d) hw.1
    (fun x => (mark (d x)).trans (lab x).symm)
  filter_upwards [ht] with t bound
  intro x v
  have e := label_form D (k ∘ d) hw.1 kβ β repr A eq x v
  rw [e, tr t x v v]
  exact bound (d x) _

end MMPCheck.Projective
end
