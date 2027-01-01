/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Topology.MetricSpace.OutgoingMarkedLimit
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Sequences

/-!
# Actual marked subsequential metrics

Horizontal lower bounds and vanishing uniform upper excess produce strict marked
metric subsequences on the original target carrier. The geometric producers of
those bounds remain inputs.
-/
noncomputable section
open Set Filter
open scoped Topology BoundedContinuousFunction

namespace Metric.MarkedSubsequence

private theorem compact_subsequence_of_asymptotic_modulus
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    (f : ℕ → Z →ᵇ ℝ) (q : Z → Z → ℝ)
    (hq : ∀ z, ContinuousAt (q z) z) (hqzero : ∀ z, q z z = 0)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hmod : ∀ n z w, dist (f n z) (f n w) ≤ q z w + 2 * e n)
    (R : ℝ) (hbound : ∀ n z, f n z ∈ Icc 0 R) :
    ∃ F : Z →ᵇ ℝ, ∃ n : ℕ → ℕ, StrictMono n ∧
      Tendsto (f ∘ n) atTop (𝓝 F) := by
  have heq : Equicontinuous (fun n z => f n z) := by
    intro z
    rw [Metric.equicontinuousAt_iff_right]
    intro epsilon hepsilon
    have het : ∀ᶠ n in atTop, e n < epsilon / 4 :=
      he.eventually (gt_mem_nhds (by linarith))
    obtain ⟨N, hN⟩ := eventually_atTop.1 het
    have hprefix : ∀ᶠ w in 𝓝 z, ∀ n : Fin N, dist (f n z) (f n w) < epsilon := by
      apply Filter.eventually_all.2
      intro n
      have hc : ContinuousAt (fun w => dist (f n z) (f n w)) z :=
        (continuous_const.dist (f n).continuous).continuousAt
      have hl : Tendsto (fun w => dist (f n z) (f n w)) (𝓝 z) (𝓝 0) := by
        simpa only [ContinuousAt, dist_self] using hc
      exact hl.eventually (gt_mem_nhds hepsilon)
    have htail : ∀ᶠ w in 𝓝 z, q z w < epsilon / 2 := by
      have hz : q z z < epsilon / 2 := by rw [hqzero]; linarith
      exact (hq z).eventually (gt_mem_nhds hz)
    filter_upwards [hprefix, htail] with w hw hqw
    intro n
    by_cases hn : n < N
    · exact hw ⟨n, hn⟩
    · have hen := hN n (le_of_not_gt hn)
      have hm := hmod n z w
      linarith
  have hset : Equicontinuous (fun g : range f => (g : Z →ᵇ ℝ)) := by
    intro z
    rw [Metric.equicontinuousAt_iff_right]
    intro epsilon hepsilon
    have hz := (Metric.equicontinuousAt_iff_right.mp (heq z)) epsilon hepsilon
    filter_upwards [hz] with w hw
    rintro ⟨g, n, rfl⟩
    exact hw n
  have hc := BoundedContinuousFunction.arzela_ascoli (Icc 0 R) isCompact_Icc (range f)
    (by rintro g z ⟨n, rfl⟩; exact hbound n z) hset
  obtain ⟨F, _hF, n, hn, hconv⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  exact ⟨F, n, hn, hconv⟩

private theorem exists_distance_subsequence
    {X Y : Type*} [tauX : TopologicalSpace X] [CompactSpace X]
    [MetricSpace Y] [CompactSpace Y]
    (d : ℕ → MetricSpace X) (hd : ∀ n, Metric.OutgoingMarkedLimit.Compatible tauX (d n))
    (pi : C(X, Y)) (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hupper : ∀ n x x', (d n).dist x x' ≤ dist (pi x) (pi x') + e n) :
    ∃ F : (X × X) →ᵇ ℝ, ∃ n : ℕ → ℕ, StrictMono n ∧
      (∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ j in atTop, ∀ x x',
        |(d (n j)).dist x x' - F (x, x')| < epsilon) := by
  let f : ℕ → (X × X) →ᵇ ℝ := fun n =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun z => (d n).dist z.1 z.2, by
        have hn := hd n
        cases hn
        let : MetricSpace X := d n
        exact continuous_fst.dist continuous_snd⟩
  obtain ⟨B, hB⟩ := Metric.isBounded_iff.mp (isCompact_univ : IsCompact (univ : Set Y)).isBounded
  obtain ⟨K, hK⟩ := (Metric.isBounded_range_of_tendsto e he).bddAbove
  have hbound (n : ℕ) (z : X × X) : f n z ∈ Icc 0 (B + K) := by
    constructor
    · exact @dist_nonneg X (d n).toPseudoMetricSpace z.1 z.2
    · exact (hupper n z.1 z.2).trans
        (add_le_add (hB (mem_univ _) (mem_univ _)) (hK (mem_range_self n)))
  let q : (X × X) → (X × X) → ℝ := fun z w =>
    dist (pi z.1) (pi w.1) + dist (pi z.2) (pi w.2)
  have hq (z : X × X) : ContinuousAt (q z) z := by
    exact ((continuous_const.dist (pi.continuous.comp continuous_fst)).add
      (continuous_const.dist (pi.continuous.comp continuous_snd))).continuousAt
  have hmod (n : ℕ) (z w : X × X) : dist (f n z) (f n w) ≤ q z w + 2 * e n := by
    have htriangle := @dist_dist_dist_le X (d n).toPseudoMetricSpace z.1 z.2 w.1 w.2
    have h1 := hupper n z.1 w.1
    have h2 := hupper n z.2 w.2
    change dist ((d n).dist z.1 z.2) ((d n).dist w.1 w.2) ≤
      dist (pi z.1) (pi w.1) + dist (pi z.2) (pi w.2) + 2 * e n
    linarith
  obtain ⟨F, n, hn, hconv⟩ := compact_subsequence_of_asymptotic_modulus f q hq
    (by intro z; simp [q]) e he hmod (B + K) hbound
  refine ⟨F, n, hn, ?_⟩
  intro epsilon hepsilon
  have hnear := (Metric.tendsto_nhds.mp hconv) epsilon hepsilon
  filter_upwards [hnear] with j hj
  intro x x'
  convert! lt_of_le_of_lt
    (BoundedContinuousFunction.dist_coe_le_dist (f := f (n j)) (g := F) (x, x')) hj using 1

variable {X Y : Type*}

/-- Uniform marked metric subsequences constructed from horizontal lower bounds and
vanishing upper excess on the original compact carriers. No geodesic input is used. -/
theorem exists_marked_subsequence :
  ∀ (tauX : TopologicalSpace X) (tauY : TopologicalSpace Y),
  @CompactSpace X tauX → @CompactSpace Y tauY → Nonempty Y →
  ∀ (b C : ℝ), 0 < b → 0 < C →
  ∀ (d : ℝ → MetricSpace X) (dAmbient D : MetricSpace Y)
    (pi : @ContinuousMap X Y tauX tauY),
  Function.Surjective pi →
  (∀ t ∈ Ioc 0 b, Metric.OutgoingMarkedLimit.Compatible tauX (d t)) →
  Metric.OutgoingMarkedLimit.Compatible tauY dAmbient →
  Metric.OutgoingMarkedLimit.Compatible tauY D →
  ∀ e : ℝ → ℝ,
  (∀ t ∈ Ioc 0 b, 0 ≤ e t) → Tendsto e (𝓝[Ioc 0 b] 0) (𝓝 0) →
  (∀ t ∈ Ioc 0 b, ∀ x x', dAmbient.dist (pi x) (pi x') ≤ C * (d t).dist x x') →
  (∀ t ∈ Ioc 0 b, ∀ x x', (d t).dist x x' ≤ D.dist (pi x) (pi x') + e t) →
  ∀ a : ℕ → ℝ, (∀ n, a n ∈ Ioc 0 b) → Tendsto a atTop (𝓝 0) →
  ∃ (n : ℕ → ℕ) (rho : MetricSpace Y),
    StrictMono n ∧ Metric.OutgoingMarkedLimit.Compatible tauY rho ∧
    (∀ y y', dAmbient.dist y y' ≤ C * rho.dist y y') ∧
    (∀ y y', rho.dist y y' ≤ D.dist y y') ∧
    Metric.OutgoingMarkedLimit.MarkedConverges atTop (fun j => d (a (n j))) pi rho ∧
    Metric.OutgoingMarkedLimit.Candidate tauY b d pi D rho := by
  classical
  intro tauX tauY hcompactX hcompactY hnonempty b C _hb hC d dAmbient D pi hpi hd
    hAmbient hD e _henonneg he hlower hupper a hamem ha
  let : TopologicalSpace X := tauX
  let : CompactSpace X := hcompactX
  have hDt : D.toUniformSpace.toTopologicalSpace = tauY := hD
  cases hDt
  let : MetricSpace Y := D
  let : CompactSpace Y := hcompactY
  let : Nonempty Y := hnonempty
  have hat : Tendsto a atTop (𝓝[Ioc 0 b] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, Eventually.of_forall hamem⟩
  have hea : Tendsto (fun j => e (a j)) atTop (𝓝 0) := he.comp hat
  obtain ⟨F, n, hn, hconv⟩ := exists_distance_subsequence (fun j => d (a j))
    (fun j => hd (a j) (hamem j)) pi (fun j => e (a j)) hea
    (fun j => hupper (a j) (hamem j))
  have hlim (x x' : X) : Tendsto (fun j => (d (a (n j))).dist x x') atTop (𝓝 (F (x, x'))) := by
    apply Metric.tendsto_nhds.mpr
    intro epsilon hepsilon
    filter_upwards [hconv epsilon hepsilon] with j hj
    exact hj x x'
  have hnonneg (x x' : X) : 0 ≤ F (x, x') := by
    apply ge_of_tendsto (hlim x x')
    exact Eventually.of_forall (fun j => @dist_nonneg X (d (a (n j))).toPseudoMetricSpace x x')
  have hzero (x : X) : F (x, x) = 0 := by
    apply tendsto_nhds_unique (hlim x x)
    convert tendsto_const_nhds (x := (0 : ℝ)) (f := atTop) using 1
    funext j
    exact (d (a (n j))).dist_self x
  have hcomm (x x' : X) : F (x, x') = F (x', x) := by
    apply tendsto_nhds_unique (hlim x x')
    convert hlim x' x using 1
    funext j
    exact (d (a (n j))).dist_comm x x'
  have htriangle (x y z : X) : F (x, z) ≤ F (x, y) + F (y, z) := by
    apply le_of_tendsto_of_tendsto (hlim x z) ((hlim x y).add (hlim y z))
    exact Eventually.of_forall (fun j => (d (a (n j))).dist_triangle x y z)
  have hupperF (x x' : X) : F (x, x') ≤ dist (pi x) (pi x') := by
    have hu : Tendsto (fun j => dist (pi x) (pi x') + e (a (n j))) atTop
        (𝓝 (dist (pi x) (pi x'))) := by
      convert! (tendsto_const_nhds (x := dist (pi x) (pi x')) (f := atTop)).add
        (hea.comp hn.tendsto_atTop) using 1
      simp only [add_zero]
    exact le_of_tendsto_of_tendsto (hlim x x') hu
      (Eventually.of_forall (fun j => hupper (a (n j)) (hamem (n j)) x x'))
  have hlowerF (x x' : X) : dAmbient.dist (pi x) (pi x') ≤ C * F (x, x') := by
    exact ge_of_tendsto (tendsto_const_nhds.mul (hlim x x'))
      (Eventually.of_forall (fun j => hlower (a (n j)) (hamem (n j)) x x'))
  choose lift hlift using hpi
  let r : Y → Y → ℝ := fun y y' => F (lift y, lift y')
  have hfibre (x z : X) (hxz : pi x = pi z) : F (x, z) = 0 := by
    apply le_antisymm _ (hnonneg x z)
    simpa only [hxz, dist_self] using hupperF x z
  have hdesc (x x' : X) : r (pi x) (pi x') = F (x, x') := by
    have h1 := hfibre (lift (pi x)) x (hlift (pi x))
    have h2 := hfibre x' (lift (pi x')) (hlift (pi x')).symm
    have h3 := htriangle (lift (pi x)) x (lift (pi x'))
    have h4 := htriangle x x' (lift (pi x'))
    have h5 := htriangle x (lift (pi x)) x'
    have h6 := htriangle (lift (pi x)) (lift (pi x')) x'
    have h1' : F (x, lift (pi x)) = 0 := (hcomm _ _).trans h1
    have h2' : F (lift (pi x'), x') = 0 := (hcomm _ _).trans h2
    change F (lift (pi x), lift (pi x')) = F (x, x')
    linarith
  have hrupper (y y' : Y) : r y y' ≤ dist y y' := by
    simpa only [hlift] using hupperF (lift y) (lift y')
  have hrlower (y y' : Y) : dAmbient.dist y y' ≤ C * r y y' := by
    simpa only [hlift] using hlowerF (lift y) (lift y')
  have htop (s : Set Y) : IsOpen s ↔ ∀ y ∈ s, ∃ epsilon > 0,
      ∀ y', r y y' < epsilon → y' ∈ s := by
    constructor
    · intro hs y hy
      have hsA : @IsOpen Y dAmbient.toUniformSpace.toTopologicalSpace s := by
        rw [hAmbient]
        exact hs
      obtain ⟨epsilon, hepsilon, hball⟩ :=
        (@Metric.isOpen_iff Y dAmbient.toPseudoMetricSpace s).mp hsA y hy
      refine ⟨epsilon / C, div_pos hepsilon hC, ?_⟩
      intro y' hy'
      apply hball
      change dAmbient.dist y' y < epsilon
      rw [dAmbient.dist_comm]
      have hbound := hrlower y y'
      have hh := (lt_div_iff₀ hC).mp hy'
      nlinarith
    · intro hs
      apply Metric.isOpen_iff.mpr
      intro y hy
      obtain ⟨epsilon, hepsilon, hball⟩ := hs y hy
      refine ⟨epsilon, hepsilon, ?_⟩
      intro y' hy'
      apply hball y'
      exact lt_of_le_of_lt (hrupper y y') (by simpa only [mem_ball, dist_comm] using hy')
  let rho : MetricSpace Y := MetricSpace.ofDistTopology r
    (fun y => hzero (lift y)) (fun y y' => hcomm (lift y) (lift y'))
    (fun x y z => htriangle (lift x) (lift y) (lift z)) htop (by
      intro y y' heq
      have hh := hrlower y y'
      rw [heq, mul_zero] at hh
      exact @eq_of_dist_eq_zero Y dAmbient y y'
        (le_antisymm hh (@dist_nonneg Y dAmbient.toPseudoMetricSpace y y')))
  have hrho : Metric.OutgoingMarkedLimit.Compatible D.toUniformSpace.toTopologicalSpace rho := rfl
  have hmark : Metric.OutgoingMarkedLimit.MarkedConverges atTop (fun j => d (a (n j))) pi rho := by
    intro epsilon hepsilon
    filter_upwards [hconv epsilon hepsilon] with j hj
    intro x x'
    change |(d (a (n j))).dist x x' - r (pi x) (pi x')| < epsilon
    rw [hdesc]
    exact hj x x'
  refine ⟨n, rho, hn, hrho, hrlower, hrupper, hmark, ?_⟩
  exact ⟨hrho, hrupper, (fun j => a (n j)), (fun j => hamem (n j)),
    ha.comp hn.tendsto_atTop, hmark⟩

end Metric.MarkedSubsequence
