/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Geometry.Metric.HeatBridgeLipschitz
import RicciFlow.Topology.MetricSpace.OutgoingMarkedLimit

/-!
# Ordered heat-test comparison of incoming and outgoing terminal metrics

Physical energy and trace producers remain inputs. The test bound, literal
row supremum bound and terminal metric order follow in that order.
-/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open scoped ENNReal NNReal Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric.HeatBridgeOrder

variable {A X Y : Type*}

/-- Literal normalized incoming distance tests on the fixed original compact carrier. -/
def UnitTest (tauA : TopologicalSpace A) (d : MetricSpace A) (a0 : A)
    (f : @ContinuousMap A ℝ tauA inferInstance) : Prop :=
  f a0 = 0 ∧ ∀ p q : A, |f p - f q| ≤ d.dist p q

/-- The actual probability-row dual quantity, with the test supremum written out. -/
def RowDual {N : Type*} [MeasurableSpace N]
    (tauA : TopologicalSpace A) (d : MetricSpace A) (a0 : A)
    (e : N → A) (nu : Y → ProbabilityMeasure N) (y y' : Y) : ℝ :=
  sSup {r : ℝ | ∃ f : @ContinuousMap A ℝ tauA inferInstance,
    UnitTest tauA d a0 f ∧
    r = |(∫ p, f (e p) ∂(nu y : Measure N)) -
      (∫ p, f (e p) ∂(nu y' : Measure N))|}


/-- A fixed completed test passes through its initial trace and actual marked distance limit. -/
theorem fixed_test_le_of_marked_limit
    {b : ℝ} (hb : 0 < b) (d : ℝ → MetricSpace X) (rho : MetricSpace Y)
    (pi : X → Y) (hpi : Function.Surjective pi) (F : Y → ℝ) (Fout : ℝ → X → ℝ)
    (hmark : Metric.OutgoingMarkedLimit.MarkedConverges (𝓝[Ioc 0 b] 0) d pi rho)
    (htrace : ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ t in 𝓝[Ioc 0 b] 0,
      ∀ x, |Fout t x - F (pi x)| < epsilon)
    (hunit : ∀ t ∈ Ioc 0 b, ∀ x x', |Fout t x - Fout t x'| ≤ (d t).dist x x') :
    ∀ y y', |F y - F y'| ≤ rho.dist y y' := by
  let : NeBot (𝓝[Ioc (0 : ℝ) b] 0) := left_nhdsWithin_Ioc_neBot hb
  intro y y'
  obtain ⟨x, rfl⟩ := hpi y
  obtain ⟨x', rfl⟩ := hpi y'
  apply le_of_forall_pos_le_add
  intro epsilon he
  have hthird : 0 < epsilon / 3 := div_pos he (by norm_num)
  have hmem : ∀ᶠ t in 𝓝[Ioc (0 : ℝ) b] 0, t ∈ Ioc 0 b := self_mem_nhdsWithin
  obtain ⟨t, ht, htr, hm⟩ :=
    (hmem.and ((htrace _ hthird).and (hmark _ hthird))).exists
  have h1 := htr x
  have h2 := htr x'
  have h3 := (abs_lt.mp (hm x x')).2
  have hu := hunit t ht x x'
  have ha := abs_sub_le (F (pi x)) (Fout t x) (F (pi x'))
  have hb' := abs_sub_le (Fout t x) (Fout t x') (F (pi x'))
  rw [abs_sub_comm (F (pi x)) (Fout t x)] at ha
  linarith

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N]
variable {E' H' M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]

/-- Conditional geometric bridge with the two limits and literal test supremum in source order.
The negative incoming coordinate is original proper time minus its terminal time.
All carrier topologies are bound before their metric records. -/
theorem incoming_le_outgoing :
  I.Boundaryless → T2Space N → LindelofSpace N → BorelSpace N →
  ∀ (tauA : TopologicalSpace A) (tauX : TopologicalSpace X) (tauY : TopologicalSpace Y),
  @CompactSpace A tauA → @CompactSpace X tauX → @CompactSpace Y tauY →
  Nonempty Y →
  ∀ (a b : ℝ), 0 < a → 0 < b →
  ∀ (din : ℝ → MetricSpace A) (dout : ℝ → MetricSpace X)
    (deltaIn deltaOut : MetricSpace Y),
  (∀ s ∈ Ioo (-a) 0, Metric.OutgoingMarkedLimit.Compatible tauA (din s)) →
  (∀ t ∈ Ioc 0 b, Metric.OutgoingMarkedLimit.Compatible tauX (dout t)) →
  Metric.OutgoingMarkedLimit.Compatible tauY deltaIn →
  Metric.OutgoingMarkedLimit.Compatible tauY deltaOut →
  ∀ (a0 : A)
    (g : ℝ → SmoothRiemannianMetric I N)
    (h : ℝ → SmoothRiemannianMetric J M)
    (ein : N → A) (iout : ℝ → M → X)
    (pi : @ContinuousMap X Y tauX tauY),
  Function.Surjective pi →
  (∀ s ∈ Ioo (-a) 0, ∀ p q,
    riemannianEDistOf (g s) p q = (din s).edist (ein p) (ein q)) →
  (∀ t ∈ Ioc 0 b, @DenseRange X tauX M (iout t)) →
  (∀ t ∈ Ioc 0 b, ∀ p q,
    riemannianEDistOf (h t) p q = (dout t).edist (iout t p) (iout t q)) →
  Metric.OutgoingMarkedLimit.MarkedConverges (𝓝[Ioc 0 b] 0) dout pi deltaOut →
  ∀ (nu : ℝ → Y → ProbabilityMeasure N)
    (Q : ℝ → @ContinuousMap A ℝ tauA inferInstance →
      @ContinuousMap Y ℝ tauY inferInstance)
    (S : ℝ → @ContinuousMap Y ℝ tauY inferInstance →
      @ContinuousMap X ℝ tauX inferInstance),
  (∀ s ∈ Ioo (-a) 0, ∀ f : @ContinuousMap A ℝ tauA inferInstance,
    ∀ y, Q s f y = ∫ p, f (ein p) ∂(nu s y : Measure N)) →
  (∀ F : @ContinuousMap Y ℝ tauY inferInstance, ∀ epsilon : ℝ, 0 < epsilon →
    ∀ᶠ t in 𝓝[Ioc 0 b] 0, ∀ x, |S t F x - F (pi x)| < epsilon) →
  (∀ s ∈ Ioo (-a) 0, ∀ f : @ContinuousMap A ℝ tauA inferInstance,
    UnitTest tauA (din s) a0 f → ∀ t ∈ Ioc 0 b,
      ContMDiff J 𝓘(ℝ, ℝ) 1 (fun p => S t (Q s f) (iout t p))) →
  (∀ s ∈ Ioo (-a) 0, ∀ f : @ContinuousMap A ℝ tauA inferInstance,
    UnitTest tauA (din s) a0 f → ∀ t ∈ Ioc 0 b, ∀ p,
      (h t).inner p (gradFun (h t) (fun q => S t (Q s f) (iout t q)) p)
        (gradFun (h t) (fun q => S t (Q s f) (iout t q)) p) ≤
      sSup (range (fun y => ∫ q, normGradSqFun (g s) (fun z => f (ein z)) q
        ∂(nu s y : Measure N)))) →
  (∀ y y', Tendsto (fun s => RowDual tauA (din s) a0 ein (nu s) y y')
    (𝓝[Ioo (-a) 0] 0) (𝓝 (deltaIn.dist y y'))) →
  (∀ s ∈ Ioo (-a) 0, ∀ f : @ContinuousMap A ℝ tauA inferInstance,
    UnitTest tauA (din s) a0 f → ∀ y y',
      |Q s f y - Q s f y'| ≤ deltaOut.dist y y') ∧
  (∀ s ∈ Ioo (-a) 0, ∀ y y', RowDual tauA (din s) a0 ein (nu s) y y' ≤
    deltaOut.dist y y') ∧
  (∀ y y', deltaIn.dist y y' ≤ deltaOut.dist y y')
 := by
  intro hboundary ht2 hlind hborel tauA tauX tauY _hcompactA _hcompactX _hcompactY
    hnonempty a b ha hb din dout deltaIn deltaOut _hdin hdout _hdeltaIn _hdeltaOut
    a0 g h ein iout pi hpi hin hden hout hmark nu Q S hQ htrace hsmooth henergy hterminal
  let := hboundary
  let := ht2
  let := hlind
  let := hborel
  let := hnonempty
  have htest (s : ℝ) (hs : s ∈ Ioo (-a) 0)
      (f : @ContinuousMap A ℝ tauA inferInstance) (hf : UnitTest tauA (din s) a0 f) :
      ∀ y y', |Q s f y - Q s f y'| ≤ deltaOut.dist y y' := by
    apply fixed_test_le_of_marked_limit hb dout deltaOut pi hpi (Q s f)
      (fun t => S t (Q s f)) hmark (htrace (Q s f))
    intro t ht
    have hraw (p q : N) : edist (f (ein p)) (f (ein q)) ≤ riemannianEDistOf (g s) p q := by
      rw [hin s hs]
      let : MetricSpace A := din s
      change edist (f (ein p)) (f (ein q)) ≤ edist (ein p) (ein q)
      simpa only [edist_dist, Real.dist_eq] using ENNReal.ofReal_le_ofReal (hf.2 (ein p) (ein q))
    have hc := hdout t ht
    cases hc
    let : MetricSpace X := dout t
    exact (DifferentialGeometry.Geometry.Metric.completed_heat_test_lipschitz
      (g s) (h t) (iout t) (hden t ht) (hout t ht) (nu s)
      (fun p => f (ein p)) hraw (S t (Q s f))
      (hsmooth s hs f hf t ht) (henergy s hs f hf t ht)).2.2.2.2.2
  have hdual (s : ℝ) (hs : s ∈ Ioo (-a) 0) (y y' : Y) :
      RowDual tauA (din s) a0 ein (nu s) y y' ≤ deltaOut.dist y y' := by
    apply csSup_le
    · refine ⟨0, ?_⟩
      refine ⟨⟨fun _ => 0, continuous_const⟩, ⟨rfl, ?_⟩, ?_⟩
      · intro p q
        simp
      · simp
    · rintro r ⟨f, hf, rfl⟩
      simpa only [← hQ s hs f y, ← hQ s hs f y'] using htest s hs f hf y y'
  refine ⟨htest, hdual, ?_⟩
  intro y y'
  let : NeBot (𝓝[Ioo (-a) (0 : ℝ)] 0) := right_nhdsWithin_Ioo_neBot (by linarith)
  apply le_of_tendsto (hterminal y y')
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hdual s hs y y'

end DifferentialGeometry.Geometry.Metric.HeatBridgeOrder
