/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Uniform marked limits from probability-row comparison

The probability rows and their two ordered traces are inputs. The comparison of every
realized candidate, uniqueness, and full-time marked convergence are conclusions.
All metrics are on the original carriers with explicit topology compatibility.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace Metric.OutgoingMarkedLimit
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Equality with the original compact carrier topology, rather than a replacement carrier. -/
def Compatible {Z : Type*} (tau : TopologicalSpace Z) (m : MetricSpace Z) : Prop :=
  m.toUniformSpace.toTopologicalSpace = tau

/-- Uniform distortion at the same actual marks, along the specified filter. -/
def MarkedConverges {ι : Type*} (l : Filter ι) (d : ι → MetricSpace X)
    (pi : X → Y) (rho : MetricSpace Y) : Prop :=
  ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ t in l, ∀ x x' : X,
    |(d t).dist x x' - rho.dist (pi x) (pi x')| < epsilon

/-- A candidate is actually realized by positive proper times, with the retained upper bound. -/
def Candidate (tauY : TopologicalSpace Y) (b : ℝ) (d : ℝ → MetricSpace X) (pi : X → Y)
    (D rho : MetricSpace Y) : Prop :=
  Compatible tauY rho ∧ (∀ y y', rho.dist y y' ≤ D.dist y y') ∧
  ∃ a : ℕ → ℝ, (∀ j, a j ∈ Ioc (0 : ℝ) b) ∧ Tendsto a atTop (𝓝 0) ∧
    MarkedConverges atTop (fun j => d (a j)) pi rho

/-- Actual probability marginals; no chosen optimal coupling or measurable family selection. -/
def IsCoupling {Z : Type*} [MeasurableSpace Z]
    (gamma : ProbabilityMeasure (Z × Z)) (mu nu : ProbabilityMeasure Z) : Prop :=
  gamma.map Prod.fst = mu ∧ gamma.map Prod.snd = nu

/-- Only the original proper-row coupling and the two separately ordered continuous-test traces. -/
def RowInputs (tauY : TopologicalSpace Y) (b : ℝ) (d : ℝ → MetricSpace X) (pi : X → Y)
    (kappa : ℝ → ℝ → X → ProbabilityMeasure X) (nu : ℝ → X → ProbabilityMeasure Y) : Prop :=
  (∀ s t : ℝ, 0 < s → s < t → t ≤ b →
    ∀ x x' : X, ∀ epsilon : ℝ, 0 < epsilon →
      ∃ gamma : ProbabilityMeasure (X × X),
        IsCoupling gamma (kappa s t x) (kappa s t x') ∧
        (∫ z, (d s).dist z.1 z.2 ∂(gamma : Measure (X × X))) ≤
          (d t).dist x x' + epsilon) ∧
  (∀ t ∈ Ioc (0 : ℝ) b, ∀ f : @ContinuousMap Y ℝ tauY inferInstance,
    ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ s in 𝓝[Ioi (0 : ℝ)] 0, ∀ x : X,
      |(∫ z, f (pi z) ∂(kappa s t x : Measure X)) -
        (∫ y, f y ∂(nu t x : Measure Y))| < epsilon) ∧
  (∀ f : @ContinuousMap Y ℝ tauY inferInstance, ∀ epsilon : ℝ, 0 < epsilon →
    ∀ᶠ t in 𝓝[Ioc (0 : ℝ) b] 0, ∀ x : X,
      |(∫ y, f y ∂(nu t x : Measure Y)) - f (pi x)| < epsilon)

section CompactTests
variable {Z : Type*} [MetricSpace Z] [CompactSpace Z]

/-- Compactness gives finite nets of normalized distance tests in the uniform norm. -/
theorem exists_normalized_distance_net (z0 : Z) {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ S : Finset Z, ∀ z : Z, ∃ w ∈ S, ∀ q : Z,
      |(dist z q - dist z z0) - (dist w q - dist w z0)| < epsilon := by
  classical
  obtain ⟨S, _, hS, hcover⟩ :=
    finite_cover_balls_of_compact (X := Z) isCompact_univ (half_pos he)
  refine ⟨hS.toFinset, fun z => ?_⟩
  obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_univ z))
  refine ⟨w, hS.mem_toFinset.mpr hw, fun q => ?_⟩
  have hdist : dist z w < epsilon / 2 := hzw
  have hq := abs_dist_sub_le z w q
  have h0 := abs_dist_sub_le z w z0
  calc
    |(dist z q - dist z z0) - (dist w q - dist w z0)| =
        |(dist z q - dist w q) - (dist z z0 - dist w z0)| := by congr 1; ring
    _ ≤ |dist z q - dist w q| + |dist z z0 - dist w z0| := abs_sub _ _
    _ ≤ dist z w + dist z w := add_le_add hq h0
    _ < epsilon := by linarith

end CompactTests

section Probability
variable {Z Z' : Type*} [MeasurableSpace Z] [MeasurableSpace Z']

/-- Mapping both coordinates of an actual coupling maps its two marginals. -/
theorem IsCoupling.map {gamma : ProbabilityMeasure (Z × Z)}
    {mu nu : ProbabilityMeasure Z} (h : IsCoupling gamma mu nu)
    {f : Z → Z'} (hf : Measurable f) :
    IsCoupling (gamma.map (fun z : Z × Z => (f z.1, f z.2))) (mu.map f) (nu.map f) := by
  have hm : Measurable (fun z : Z × Z => (f z.1, f z.2)) :=
    (hf.comp measurable_fst).prodMk (hf.comp measurable_snd)
  constructor
  · apply Subtype.ext
    change ((gamma : Measure (Z × Z)).map _).map _ = (mu : Measure Z).map f
    rw [Measure.map_map measurable_fst hm]
    have he : (mu : Measure Z) = (gamma : Measure (Z × Z)).map Prod.fst :=
      congrArg ProbabilityMeasure.toMeasure h.1.symm
    rw [he, Measure.map_map hf measurable_fst]
    rfl
  · apply Subtype.ext
    change ((gamma : Measure (Z × Z)).map _).map _ = (nu : Measure Z).map f
    rw [Measure.map_map measurable_snd hm]
    have he : (nu : Measure Z) = (gamma : Measure (Z × Z)).map Prod.snd :=
      congrArg ProbabilityMeasure.toMeasure h.2.symm
    rw [he, Measure.map_map hf measurable_snd]
    rfl

end Probability

private theorem compact_integrable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] [CompactSpace Z] {f : Z → ℝ} (hf : Continuous f)
    (mu : ProbabilityMeasure Z) : Integrable f (mu : Measure Z) :=
  (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩).integrable _

section CouplingCosts
variable {Z Z' : Type*} [MetricSpace Z] [MetricSpace Z']
  [MeasurableSpace Z] [MeasurableSpace Z'] [BorelSpace Z] [BorelSpace Z']
  [CompactSpace Z] [CompactSpace Z']

/-- A Lipschitz test is bounded by the actual cost of any coupling. -/
theorem IsCoupling.test_le {gamma : ProbabilityMeasure (Z × Z)}
    {mu nu : ProbabilityMeasure Z} (h : IsCoupling gamma mu nu)
    (f : C(Z, ℝ)) (hf : ∀ z w, |f z - f w| ≤ dist z w) :
    |(∫ z, f z ∂(mu : Measure Z)) - (∫ z, f z ∂(nu : Measure Z))| ≤
      ∫ z, dist z.1 z.2 ∂(gamma : Measure (Z × Z)) := by
  have hfst : (∫ z, f z.1 ∂(gamma : Measure (Z × Z))) = ∫ z, f z ∂(mu : Measure Z) := by
    rw [← h.1, ProbabilityMeasure.toMeasure_map]
    exact (integral_map measurable_fst.aemeasurable
      f.continuous.measurable.aestronglyMeasurable).symm
  have hsnd : (∫ z, f z.2 ∂(gamma : Measure (Z × Z))) = ∫ z, f z ∂(nu : Measure Z) := by
    rw [← h.2, ProbabilityMeasure.toMeasure_map]
    exact (integral_map measurable_snd.aemeasurable
      f.continuous.measurable.aestronglyMeasurable).symm
  have hi1 : Integrable (fun z : Z × Z => f z.1) (gamma : Measure (Z × Z)) :=
    compact_integrable (f.continuous.comp continuous_fst) gamma
  have hi2 : Integrable (fun z : Z × Z => f z.2) (gamma : Measure (Z × Z)) :=
    compact_integrable (f.continuous.comp continuous_snd) gamma
  rw [← hfst, ← hsnd, ← integral_sub hi1 hi2]
  exact abs_integral_le_integral_abs.trans (integral_mono
    (compact_integrable ((f.continuous.comp continuous_fst).sub
      (f.continuous.comp continuous_snd)).abs gamma)
    (compact_integrable (continuous_fst.dist continuous_snd) gamma) (fun z => hf z.1 z.2))

/-- Uniform distortion controls the cost of the pushed coupling with coefficient one. -/
theorem integral_map_dist_le (gamma : ProbabilityMeasure (Z × Z))
    {pi : Z → Z'} (hpi : Continuous pi) {epsilon : ℝ}
    (he : ∀ z w, dist (pi z) (pi w) ≤ dist z w + epsilon) :
    (∫ q, dist q.1 q.2 ∂(gamma.map (fun z : Z × Z => (pi z.1, pi z.2)) : Measure (Z' × Z'))) ≤
      (∫ z, dist z.1 z.2 ∂(gamma : Measure (Z × Z))) + epsilon := by
  rw [ProbabilityMeasure.toMeasure_map, integral_map (φ := fun z : Z × Z => (pi z.1, pi z.2))
    ((hpi.measurable.comp measurable_fst).prodMk
      (hpi.measurable.comp measurable_snd)).aemeasurable
    (continuous_fst.dist continuous_snd).measurable.aestronglyMeasurable]
  calc
    (∫ z, dist (pi z.1) (pi z.2) ∂(gamma : Measure (Z × Z))) ≤
        ∫ z, dist z.1 z.2 + epsilon ∂(gamma : Measure (Z × Z)) :=
      integral_mono (compact_integrable ((hpi.comp continuous_fst).dist
        (hpi.comp continuous_snd)) gamma)
        (compact_integrable ((continuous_fst.dist continuous_snd).add continuous_const) gamma)
        (fun z => he z.1 z.2)
    _ = _ := by rw [integral_add (compact_integrable (continuous_fst.dist continuous_snd) gamma)
          (integrable_const epsilon)]; simp

end CouplingCosts

omit [MeasurableSpace Y] in
/-- Finite normalized distance nets use the original topology of the target. -/
theorem normalized_distance_net (tau : TopologicalSpace Y) (rho : MetricSpace Y)
    (hc : Compatible tau rho) (hcompact : @CompactSpace Y tau)
    (y0 : Y) {epsilon : ℝ} (he : 0 < epsilon) :
    ∃ S : Finset Y, ∀ y : Y, ∃ z ∈ S, ∀ w : Y,
      |(rho.dist y w - rho.dist y y0) - (rho.dist z w - rho.dist z y0)| < epsilon := by
  cases hc
  let := hcompact
  exact exists_normalized_distance_net y0 he

/-- Uniform marked distortion pushes genuine proper couplings at a fixed terminal time. -/
theorem eventually_pushed_coupling
    (tauX : TopologicalSpace X) (tauY : TopologicalSpace Y)
    (hcompactX : @CompactSpace X tauX) (hcompactY : @CompactSpace Y tauY)
    (hborelX : @BorelSpace X tauX inferInstance) (hborelY : @BorelSpace Y tauY inferInstance)
    {b : ℝ} {d : ℝ → MetricSpace X} {pi : X → Y}
    (hpi : @Continuous X Y tauX tauY pi)
    (hd : ∀ t ∈ Ioc (0 : ℝ) b, Compatible tauX (d t))
    {kappa : ℝ → ℝ → X → ProbabilityMeasure X} {nu : ℝ → X → ProbabilityMeasure Y}
    (hrows : RowInputs tauY b d pi kappa nu)
    (rho : MetricSpace Y) (hrho : Compatible tauY rho)
    {a : ℕ → ℝ} (ha : ∀ j, a j ∈ Ioc (0 : ℝ) b) (halim : Tendsto a atTop (𝓝 0))
    (hmark : MarkedConverges atTop (fun j => d (a j)) pi rho)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) b) {epsilon : ℝ} (he : 0 < epsilon) :
    ∀ᶠ j in atTop, ∀ x x' : X, ∃ gamma : ProbabilityMeasure (X × X),
      IsCoupling gamma (kappa (a j) t x) (kappa (a j) t x') ∧
      IsCoupling (gamma.map (fun z : X × X => (pi z.1, pi z.2)))
        ((kappa (a j) t x).map pi) ((kappa (a j) t x').map pi) ∧
      (∫ z, rho.dist z.1 z.2
        ∂(gamma.map (fun z : X × X => (pi z.1, pi z.2)) : Measure (Y × Y))) ≤
        (d t).dist x x' + epsilon := by
  filter_upwards [halim.eventually (gt_mem_nhds ht.1),
    hmark (epsilon / 2) (half_pos he)] with j hj hm
  intro x x'
  obtain ⟨gamma, hgamma, hcost⟩ :=
    hrows.1 (a j) t (ha j).1 hj ht.2 x x' (epsilon / 2) (half_pos he)
  have hs := hd (a j) (ha j)
  cases hs
  cases hrho
  let : MetricSpace X := d (a j)
  let := hcompactX
  let := hcompactY
  let := hborelX
  let := hborelY
  refine ⟨gamma, hgamma, hgamma.map hpi.measurable, ?_⟩
  have hc := integral_map_dist_le gamma hpi (epsilon := epsilon / 2) (fun z w => by
    have h := (abs_lt.mp (hm z w)).1
    change rho.dist (pi z) (pi w) ≤ (d (a j)).dist z w + epsilon / 2
    linarith)
  exact hc.trans (by linarith)


/-- The source-time limit transfers every fixed continuous Lipschitz test to the initial rows. -/
theorem initial_row_test_le
    (tauX : TopologicalSpace X) (tauY : TopologicalSpace Y)
    (hcompactX : @CompactSpace X tauX) (hcompactY : @CompactSpace Y tauY)
    (hborelX : @BorelSpace X tauX inferInstance) (hborelY : @BorelSpace Y tauY inferInstance)
    {b : ℝ} {d : ℝ → MetricSpace X} {pi : X → Y}
    (hpi : @Continuous X Y tauX tauY pi)
    (hd : ∀ t ∈ Ioc (0 : ℝ) b, Compatible tauX (d t))
    {kappa : ℝ → ℝ → X → ProbabilityMeasure X} {nu : ℝ → X → ProbabilityMeasure Y}
    (hrows : RowInputs tauY b d pi kappa nu)
    (rho : MetricSpace Y) (hrho : Compatible tauY rho)
    {a : ℕ → ℝ} (ha : ∀ j, a j ∈ Ioc (0 : ℝ) b) (halim : Tendsto a atTop (𝓝 0))
    (hmark : MarkedConverges atTop (fun j => d (a j)) pi rho)
    (f : @ContinuousMap Y ℝ tauY inferInstance)
    (hf : ∀ y y', |f y - f y'| ≤ rho.dist y y')
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) b) (x x' : X) :
    |(∫ y, f y ∂(nu t x : Measure Y)) -
      (∫ y, f y ∂(nu t x' : Measure Y))| ≤ (d t).dist x x' := by
  apply le_of_forall_pos_le_add
  intro epsilon he
  have hthird : 0 < epsilon / 3 := by positivity
  have haw : Tendsto a atTop (𝓝[Ioi (0 : ℝ)] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨halim, Eventually.of_forall (fun j => (ha j).1)⟩
  have hcoupling := eventually_pushed_coupling tauX tauY hcompactX hcompactY
    hborelX hborelY hpi hd hrows rho hrho ha halim hmark ht hthird
  have htrace := haw.eventually (hrows.2.1 t ht f (epsilon / 3) hthird)
  obtain ⟨j, hjc, hjt⟩ := (hcoupling.and htrace).exists
  obtain ⟨gamma, _, hgamma, hcost⟩ := hjc x x'
  cases hrho
  let : TopologicalSpace X := tauX
  let := hborelX
  let := hcompactY
  let := hborelY
  have htest := (hgamma.test_le f hf).trans hcost
  have hmap (mu : ProbabilityMeasure X) :
      (∫ y, f y ∂(mu.map pi : Measure Y)) = ∫ z, f (pi z) ∂(mu : Measure X) := by
    exact integral_map hpi.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable
  rw [hmap, hmap] at htest
  have hx := abs_lt.mp (hjt x)
  have hx' := abs_lt.mp (hjt x')
  have htest' := abs_le.mp htest
  apply abs_le.mpr
  constructor <;> linarith


section Concentration
variable [Nonempty X] [MetricSpace Y] [CompactSpace Y] [BorelSpace Y]

omit [MeasurableSpace X] [Nonempty X] in
private theorem distance_integrals_bdd (pi : X → Y) (nu : X → ProbabilityMeasure Y) :
    BddAbove (Set.range (fun x => ∫ y, dist (pi x) y ∂(nu x : Measure Y))) := by
  let f : C(Y × Y, ℝ) := ⟨fun z => dist z.1 z.2, continuous_fst.dist continuous_snd⟩
  refine ⟨‖f‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  calc
    (∫ y, dist (pi x) y ∂(nu x : Measure Y)) ≤ ∫ _, ‖f‖ ∂(nu x : Measure Y) := by
      apply integral_mono (compact_integrable (continuous_const.dist continuous_id) (nu x))
        (integrable_const _)
      intro y
      exact (le_abs_self _).trans (f.norm_coe_le_norm (pi x, y))
    _ = ‖f‖ := by simp

omit [MeasurableSpace X] in
/-- Initial continuous-test convergence gives uniform concentration at the actual marks. -/
theorem exists_uniform_concentration {b : ℝ} (pi : X → Y)
    (nu : ℝ → X → ProbabilityMeasure Y)
    (htrace : ∀ f : C(Y, ℝ), ∀ epsilon : ℝ, 0 < epsilon →
      ∀ᶠ t in 𝓝[Ioc (0 : ℝ) b] 0, ∀ x : X,
        |(∫ y, f y ∂(nu t x : Measure Y)) - f (pi x)| < epsilon) :
    ∃ e : ℝ → ℝ, (∀ t, 0 ≤ e t) ∧
      Tendsto e (𝓝[Ioc (0 : ℝ) b] 0) (𝓝 0) ∧
      ∀ t x, Integrable (fun y => dist (pi x) y) (nu t x : Measure Y) ∧
        (∫ y, dist (pi x) y ∂(nu t x : Measure Y)) ≤ e t := by
  classical
  let e : ℝ → ℝ := fun t => ⨆ x, ∫ y, dist (pi x) y ∂(nu t x : Measure Y)
  have hle t x : (∫ y, dist (pi x) y ∂(nu t x : Measure Y)) ≤ e t :=
    le_ciSup (distance_integrals_bdd pi (nu t)) x
  have hnonneg t : 0 ≤ e t :=
    (integral_nonneg (fun _ => dist_nonneg)).trans (hle t (Classical.arbitrary X))
  refine ⟨e, hnonneg, ?_, fun t x =>
    ⟨compact_integrable (continuous_const.dist continuous_id) (nu t x), hle t x⟩⟩
  apply Metric.tendsto_nhds.mpr
  intro epsilon he
  have he4 : 0 < epsilon / 4 := by positivity
  obtain ⟨S, _, hS, hcover⟩ :=
    finite_cover_balls_of_compact (X := Y) isCompact_univ he4
  have ht : ∀ᶠ t in 𝓝[Ioc (0 : ℝ) b] 0, ∀ z ∈ hS.toFinset, ∀ x : X,
      |(∫ y, dist z y ∂(nu t x : Measure Y)) - dist z (pi x)| < epsilon / 4 := by
    apply (eventually_all_finset _).mpr
    intro z _
    exact htrace ⟨fun y => dist z y, continuous_const.dist continuous_id⟩ _ he4
  filter_upwards [ht] with t ht
  have he_bound : e t ≤ 3 * epsilon / 4 := by
    apply ciSup_le
    intro x
    obtain ⟨z, hz, hdist⟩ := Set.mem_iUnion₂.mp (hcover (Set.mem_univ (pi x)))
    have hdist' : dist (pi x) z < epsilon / 4 := hdist
    have htest := (abs_lt.mp (ht z (hS.mem_toFinset.mpr hz) x)).2
    have hbound : (∫ y, dist (pi x) y ∂(nu t x : Measure Y)) ≤
        dist (pi x) z + ∫ y, dist z y ∂(nu t x : Measure Y) := by
      calc
        _ ≤ ∫ y, dist (pi x) z + dist z y ∂(nu t x : Measure Y) :=
          integral_mono (compact_integrable (continuous_const.dist continuous_id) (nu t x))
            (compact_integrable (continuous_const.add
              (continuous_const.dist continuous_id)) (nu t x)) (fun y => dist_triangle _ _ _)
        _ = _ := by
          rw [integral_add (f := fun _ : Y => dist (pi x) z) (g := fun y => dist z y)
            (integrable_const _) (compact_integrable
              (continuous_const.dist continuous_id) (nu t x))]
          simp
    rw [dist_comm z (pi x)] at htest
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg t)]
  linarith

omit [MeasurableSpace X] [Nonempty X] in
private theorem distance_le_of_row_tests (pi : X → Y) (nu : X → ProbabilityMeasure Y)
    (d : X → X → ℝ) (e : ℝ)
    (hrow : ∀ f : C(Y, ℝ), (∀ y y', |f y - f y'| ≤ dist y y') → ∀ x x',
      |(∫ y, f y ∂(nu x : Measure Y)) - (∫ y, f y ∂(nu x' : Measure Y))| ≤ d x x')
    (he : ∀ x, (∫ y, dist (pi x) y ∂(nu x : Measure Y)) ≤ e) (x x' : X) :
    dist (pi x) (pi x') ≤ d x x' + 2 * e := by
  let f : C(Y, ℝ) := ⟨fun y => dist (pi x) y, continuous_const.dist continuous_id⟩
  have hf : ∀ y y', |f y - f y'| ≤ dist y y' := by
    intro y y'
    simpa only [f, ContinuousMap.coe_mk, dist_comm (pi x)] using abs_dist_sub_le y y' (pi x)
  have htest := (abs_le.mp (hrow f hf x x')).1
  have hi1 : Integrable (fun y => dist (pi x) y) (nu x' : Measure Y) :=
    compact_integrable (continuous_const.dist continuous_id) (nu x')
  have hi2 : Integrable (fun y => dist (pi x') y) (nu x' : Measure Y) :=
    compact_integrable (continuous_const.dist continuous_id) (nu x')
  have htriangle : dist (pi x) (pi x') ≤ (∫ y, dist (pi x) y ∂(nu x' : Measure Y)) +
      ∫ y, dist (pi x') y ∂(nu x' : Measure Y) := by
    calc
      _ = ∫ _, dist (pi x) (pi x') ∂(nu x' : Measure Y) := by simp
      _ ≤ ∫ y, dist (pi x) y + dist (pi x') y ∂(nu x' : Measure Y) := by
        apply integral_mono (integrable_const _) (hi1.add hi2)
        intro y
        simpa only [Pi.add_apply, dist_comm y (pi x')] using dist_triangle (pi x) y (pi x')
      _ = _ := integral_add hi1 hi2
  change -(d x x') ≤ (∫ y, dist (pi x) y ∂(nu x : Measure Y)) -
    (∫ y, dist (pi x) y ∂(nu x' : Measure Y)) at htest
  linarith [he x, he x']

end Concentration

/-- Each realized target has all-time lower comparison, using the same source-zero rows. -/
theorem candidate_comparison
    (tauX : TopologicalSpace X) (tauY : TopologicalSpace Y)
    (hcompactX : @CompactSpace X tauX) (hcompactY : @CompactSpace Y tauY)
    (hborelX : @BorelSpace X tauX inferInstance) (hborelY : @BorelSpace Y tauY inferInstance)
    [Nonempty X] {b : ℝ} {d : ℝ → MetricSpace X} {pi : X → Y}
    (hpi : @Continuous X Y tauX tauY pi)
    (hd : ∀ t ∈ Ioc (0 : ℝ) b, Compatible tauX (d t))
    {kappa : ℝ → ℝ → X → ProbabilityMeasure X} {nu : ℝ → X → ProbabilityMeasure Y}
    (hrows : RowInputs tauY b d pi kappa nu)
    (D rho : MetricSpace Y) (hrho : Candidate tauY b d pi D rho) :
    (∀ f : @ContinuousMap Y ℝ tauY inferInstance,
      (∀ y y', |f y - f y'| ≤ rho.dist y y') →
      ∀ t ∈ Ioc (0 : ℝ) b, ∀ x x' : X,
        |(∫ y, f y ∂(nu t x : Measure Y)) -
          (∫ y, f y ∂(nu t x' : Measure Y))| ≤ (d t).dist x x') ∧
    ∃ e : ℝ → ℝ, (∀ t ∈ Ioc (0 : ℝ) b, 0 ≤ e t) ∧
      Tendsto e (𝓝[Ioc (0 : ℝ) b] 0) (𝓝 0) ∧
      (∀ t ∈ Ioc (0 : ℝ) b, ∀ x : X,
        Integrable (fun y => rho.dist (pi x) y) (nu t x : Measure Y) ∧
        (∫ y, rho.dist (pi x) y ∂(nu t x : Measure Y)) ≤ e t) ∧
      ∀ t ∈ Ioc (0 : ℝ) b, ∀ x x' : X,
        rho.dist (pi x) (pi x') ≤ (d t).dist x x' + 2 * e t := by
  obtain ⟨hcompat, _, a, ha, halim, hmark⟩ := hrho
  have htest := initial_row_test_le tauX tauY hcompactX hcompactY hborelX hborelY
    hpi hd hrows rho hcompat ha halim hmark
  refine ⟨htest, ?_⟩
  cases hcompat
  let := hcompactY
  let := hborelY
  obtain ⟨e, he0, helim, he⟩ := exists_uniform_concentration pi nu hrows.2.2
  refine ⟨e, fun t _ => he0 t, helim, fun t _ x => he t x, ?_⟩
  intro t ht x x'
  exact distance_le_of_row_tests pi (nu t) (d t).dist (e t)
    (fun f hf x x' => htest f hf ht x x') (fun x => (he t x).2) x x'


omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- Marked convergence includes convergence of each distance at the same marks. -/
theorem MarkedConverges.tendsto_dist {ι : Type*} {l : Filter ι}
    {d : ι → MetricSpace X} {pi : X → Y} {rho : MetricSpace Y}
    (h : MarkedConverges l d pi rho) (x x' : X) :
    Tendsto (fun t => (d t).dist x x') l (𝓝 (rho.dist (pi x) (pi x'))) := by
  apply Metric.tendsto_nhds.mpr
  intro epsilon he
  exact (h epsilon he).mono (fun t ht => by simpa only [Real.dist_eq] using ht x x')

omit [MeasurableSpace X] [MeasurableSpace Y] in
private theorem eq_of_candidate_comparisons
    {tauY : TopologicalSpace Y} {b : ℝ} {d : ℝ → MetricSpace X} {pi : X → Y}
    {D : MetricSpace Y} (hsurj : Function.Surjective pi)
    (hcomp : ∀ rho : MetricSpace Y, Candidate tauY b d pi D rho →
      ∃ e : ℝ → ℝ, Tendsto e (𝓝[Ioc (0 : ℝ) b] 0) (𝓝 0) ∧
        ∀ t ∈ Ioc (0 : ℝ) b, ∀ x x', rho.dist (pi x) (pi x') ≤ (d t).dist x x' + 2 * e t)
    {rho rho' : MetricSpace Y} (hrho : Candidate tauY b d pi D rho)
    (hrho' : Candidate tauY b d pi D rho') : rho = rho' := by
  have hle (r r' : MetricSpace Y) (hr : Candidate tauY b d pi D r)
      (hr' : Candidate tauY b d pi D r') (y y' : Y) : r.dist y y' ≤ r'.dist y y' := by
    obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨x', rfl⟩ := hsurj y'
    obtain ⟨e, helim, he⟩ := hcomp r hr
    obtain ⟨_, _, a, ha, halim, hmark⟩ := hr'
    have haw : Tendsto a atTop (𝓝[Ioc (0 : ℝ) b] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨halim, Eventually.of_forall ha⟩
    have hlim := (hmark.tendsto_dist x x').add ((helim.comp haw).const_mul 2)
    have hbound := ge_of_tendsto hlim (Eventually.of_forall (fun j => he (a j) (ha j) x x'))
    simpa only [mul_zero, add_zero] using hbound
  apply MetricSpace.ext
  apply congrArg Dist.mk
  funext y y'
  exact le_antisymm (hle rho rho' hrho hrho' y y') (hle rho' rho hrho' hrho y y')


omit [MeasurableSpace X] [MeasurableSpace Y] in
private theorem full_limit_of_candidate_unique
    {tauY : TopologicalSpace Y} {b : ℝ} {d : ℝ → MetricSpace X} {pi : X → Y}
    {D : MetricSpace Y} (hb : 0 < b)
    (hpre : ∀ a : ℕ → ℝ, (∀ j, a j ∈ Ioc (0 : ℝ) b) → Tendsto a atTop (𝓝 0) →
      ∃ (n : ℕ → ℕ) (rho : MetricSpace Y), StrictMono n ∧ Compatible tauY rho ∧
        (∀ y y', rho.dist y y' ≤ D.dist y y') ∧
        MarkedConverges atTop (fun j => d (a (n j))) pi rho)
    (hunique : ∀ rho rho' : MetricSpace Y, Candidate tauY b d pi D rho →
      Candidate tauY b d pi D rho' → rho = rho') :
    ∃ delta : MetricSpace Y, Candidate tauY b d pi D delta ∧
      MarkedConverges (𝓝[Ioc (0 : ℝ) b] 0) d pi delta ∧
      ∀ y y', delta.dist y y' ≤ D.dist y y' := by
  have hclosure : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) b) := by
    rw [closure_Ioc hb.ne]
    exact ⟨le_rfl, hb.le⟩
  obtain ⟨a, ha, halim⟩ := mem_closure_iff_seq_limit.mp hclosure
  obtain ⟨n, delta, hn, hcompat, hupper, hmark⟩ := hpre a ha halim
  have hdelta : Candidate tauY b d pi D delta :=
    ⟨hcompat, hupper, a ∘ n, fun j => ha (n j), halim.comp hn.tendsto_atTop, hmark⟩
  refine ⟨delta, hdelta, ?_, hupper⟩
  intro epsilon he
  by_contra hnot
  have hfreq : ∃ᶠ t in 𝓝 (0 : ℝ),
      (¬ ∀ x x', |(d t).dist x x' - delta.dist (pi x) (pi x')| < epsilon) ∧
        t ∈ Ioc (0 : ℝ) b :=
    frequently_nhdsWithin_iff.mp (not_eventually.mp hnot)
  obtain ⟨a', ha', halim'⟩ := mem_closure_iff_seq_limit.mp hfreq.mem_closure
  obtain ⟨n', rho, hn', hcompat', hupper', hmark'⟩ :=
    hpre a' (fun j => (ha' j).2) halim'
  have hrho : Candidate tauY b d pi D rho :=
    ⟨hcompat', hupper', a' ∘ n', fun j => (ha' (n' j)).2,
      halim'.comp hn'.tendsto_atTop, hmark'⟩
  have heq := hunique rho delta hrho hdelta
  subst rho
  obtain ⟨j, hj⟩ := (hmark' epsilon he).exists
  exact (ha' (n' j)).1 hj

/-- Every-sequence marked precompactness and the actual row traces select one full-time limit. -/
theorem exists_unique_marked_limit
    (tauX : TopologicalSpace X) (tauY : TopologicalSpace Y)
    (hcompactX : @CompactSpace X tauX) (hcompactY : @CompactSpace Y tauY)
    (hborelX : @BorelSpace X tauX inferInstance) (hborelY : @BorelSpace Y tauY inferInstance)
    [Nonempty X] {b : ℝ} {d : ℝ → MetricSpace X} {pi : X → Y}
    (hb : 0 < b) (hpi : @Continuous X Y tauX tauY pi) (hsurj : Function.Surjective pi)
    (hd : ∀ t ∈ Ioc (0 : ℝ) b, Compatible tauX (d t))
    {kappa : ℝ → ℝ → X → ProbabilityMeasure X} {nu : ℝ → X → ProbabilityMeasure Y}
    (hrows : RowInputs tauY b d pi kappa nu) (D : MetricSpace Y)
    (hpre : ∀ a : ℕ → ℝ, (∀ j, a j ∈ Ioc (0 : ℝ) b) → Tendsto a atTop (𝓝 0) →
      ∃ (n : ℕ → ℕ) (rho : MetricSpace Y), StrictMono n ∧ Compatible tauY rho ∧
        (∀ y y', rho.dist y y' ≤ D.dist y y') ∧
        MarkedConverges atTop (fun j => d (a (n j))) pi rho) :
    (∀ rho rho' : MetricSpace Y, Candidate tauY b d pi D rho →
      Candidate tauY b d pi D rho' → rho = rho') ∧
    ∃ delta : MetricSpace Y, Candidate tauY b d pi D delta ∧
      MarkedConverges (𝓝[Ioc (0 : ℝ) b] 0) d pi delta ∧
      ∀ y y', delta.dist y y' ≤ D.dist y y' := by
  have hcomp (rho : MetricSpace Y) (hrho : Candidate tauY b d pi D rho) :=
    candidate_comparison tauX tauY hcompactX hcompactY hborelX hborelY
      hpi hd hrows D rho hrho
  have hunique : ∀ rho rho' : MetricSpace Y, Candidate tauY b d pi D rho →
      Candidate tauY b d pi D rho' → rho = rho' := by
    intro rho rho' hrho hrho'
    apply eq_of_candidate_comparisons hsurj _ hrho hrho'
    intro r hr
    obtain ⟨e, _, he, _, hbound⟩ := (hcomp r hr).2
    exact ⟨e, he, hbound⟩
  exact ⟨hunique, full_limit_of_candidate_unique hb hpre hunique⟩

end Metric.OutgoingMarkedLimit
