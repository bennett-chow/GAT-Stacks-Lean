/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Topology.MetricSpace.MarkedSubsequence
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Literal marked excess from fixed dense cores

Fixed compact cores that are eventually dense for the current source metric,
and uniform upper comparison on each such core, yield a vanishing global
positive-part excess. The same excess controls fibres and supplies the actual
marked subsequence construction. Geometric production of the cores is retained.
-/
noncomputable section
open Set Filter
open scoped Topology

namespace Metric.MarkedExcess
variable {X Y : Type*}

/-- The literal nonnegative global upper excess at the actual common marks. -/
def globalExcess (d : MetricSpace X) (pi : X → Y) (D : MetricSpace Y) : ℝ :=
  sSup (range (fun z : X × X => max (d.dist z.1 z.2 - D.dist (pi z.1) (pi z.2)) 0))

private theorem excess_range_bddAbove
    (tauX : TopologicalSpace X) (tauY : TopologicalSpace Y)
    (hcompactX : @CompactSpace X tauX)
    (d : MetricSpace X) (D : MetricSpace Y)
    (pi : @ContinuousMap X Y tauX tauY)
    (hd : OutgoingMarkedLimit.Compatible tauX d)
    (hD : OutgoingMarkedLimit.Compatible tauY D) :
    BddAbove (range (fun z : X × X => max (d.dist z.1 z.2 - D.dist (pi z.1) (pi z.2)) 0)) := by
  have hdt : d.toUniformSpace.toTopologicalSpace = tauX := hd
  have hDt : D.toUniformSpace.toTopologicalSpace = tauY := hD
  cases hdt
  cases hDt
  let : MetricSpace X := d
  let : MetricSpace Y := D
  let : CompactSpace X := hcompactX
  apply IsCompact.bddAbove
  apply isCompact_range
  exact ((continuous_fst.dist continuous_snd).sub
    ((pi.continuous.comp continuous_fst).dist (pi.continuous.comp continuous_snd))).max
    continuous_const

private theorem compatible_modulus
    (tauY : TopologicalSpace Y) (hcompactY : @CompactSpace Y tauY)
    (dAmbient D : MetricSpace Y)
    (hAmbient : OutgoingMarkedLimit.Compatible tauY dAmbient)
    (hD : OutgoingMarkedLimit.Compatible tauY D)
    (eta : ℝ) (heta : 0 < eta) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ y y', dAmbient.dist y y' < delta → D.dist y y' < eta := by
  have hc : @Continuous Y Y dAmbient.toUniformSpace.toTopologicalSpace
      D.toUniformSpace.toTopologicalSpace id := by
    rw [show dAmbient.toUniformSpace.toTopologicalSpace = tauY from hAmbient,
      show D.toUniformSpace.toTopologicalSpace = tauY from hD]
    exact @continuous_id Y tauY
  let hcompactA : @CompactSpace Y dAmbient.toUniformSpace.toTopologicalSpace := by
    rw [show dAmbient.toUniformSpace.toTopologicalSpace = tauY from hAmbient]
    exact hcompactY
  have hu := @CompactSpace.uniformContinuous_of_continuous Y Y
    dAmbient.toUniformSpace D.toUniformSpace hcompactA id hc
  exact (@Metric.uniformContinuous_iff Y Y dAmbient.toPseudoMetricSpace D.toPseudoMetricSpace id).mp
    hu eta heta

/-- Fixed current-metric dense cores produce the literal vanishing excess,
uniform fibre collapse, and a marked metric subsequence on the original target. -/
theorem globalExcess_tendsto_and_subsequence :
  ∀ (tauX : TopologicalSpace X) (tauY : TopologicalSpace Y),
  @CompactSpace X tauX → @CompactSpace Y tauY → Nonempty Y →
  ∀ (b C : ℝ), 0 < b → 0 < C →
  ∀ (d : ℝ → MetricSpace X) (dAmbient D : MetricSpace Y)
    (pi : @ContinuousMap X Y tauX tauY),
  Function.Surjective pi →
  (∀ t ∈ Ioc 0 b, Metric.OutgoingMarkedLimit.Compatible tauX (d t)) →
  Metric.OutgoingMarkedLimit.Compatible tauY dAmbient →
  Metric.OutgoingMarkedLimit.Compatible tauY D →
  (∀ t ∈ Ioc 0 b, ∀ x x', dAmbient.dist (pi x) (pi x') ≤ C * (d t).dist x x') →
  (∀ epsilon : ℝ, 0 < epsilon → ∃ K : Set X, @IsCompact X tauX K ∧
    (∀ᶠ t in 𝓝[Ioc 0 b] 0, ∀ x : X, ∃ k ∈ K, (d t).dist x k < epsilon) ∧
    (∀ eta : ℝ, 0 < eta → ∀ᶠ t in 𝓝[Ioc 0 b] 0,
      ∀ k ∈ K, ∀ l ∈ K, (d t).dist k l ≤ D.dist (pi k) (pi l) + eta)) →
  let e : ℝ → ℝ := fun t => globalExcess (d t) pi D
  (∀ t ∈ Ioc 0 b, 0 ≤ e t) ∧
  (∀ t ∈ Ioc 0 b, ∀ x x', (d t).dist x x' ≤ D.dist (pi x) (pi x') + e t) ∧
  Tendsto e (𝓝[Ioc 0 b] 0) (𝓝 0) ∧
  (∀ t ∈ Ioc 0 b, ∀ x x', pi x = pi x' → (d t).dist x x' ≤ e t) ∧
  (∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ t in 𝓝[Ioc 0 b] 0,
    ∀ x x', pi x = pi x' → (d t).dist x x' < epsilon) ∧
  (∀ a : ℕ → ℝ, (∀ j, a j ∈ Ioc 0 b) → Tendsto a atTop (𝓝 0) →
    ∃ (n : ℕ → ℕ) (rho : MetricSpace Y),
      StrictMono n ∧ Metric.OutgoingMarkedLimit.Compatible tauY rho ∧
      (∀ y y', dAmbient.dist y y' ≤ C * rho.dist y y') ∧
      (∀ y y', rho.dist y y' ≤ D.dist y y') ∧
      Metric.OutgoingMarkedLimit.MarkedConverges atTop (fun j => d (a (n j))) pi rho ∧
      Metric.OutgoingMarkedLimit.Candidate tauY b d pi D rho)
 := by
  classical
  intro tauX tauY hcompactX hcompactY hnonempty b C hb hC d dAmbient D pi hpi hd
    hAmbient hD hlower hcore
  let : Nonempty Y := hnonempty
  let : Nonempty X := hpi.nonempty
  let e : ℝ → ℝ := fun t => globalExcess (d t) pi D
  have hbounded (t : ℝ) (ht : t ∈ Ioc 0 b) :=
    excess_range_bddAbove tauX tauY hcompactX (d t) D pi (hd t ht) hD
  have hnonneg (t : ℝ) (ht : t ∈ Ioc 0 b) : 0 ≤ e t := by
    let x : X := Classical.arbitrary X
    exact (le_max_right _ _).trans (le_csSup (hbounded t ht) (mem_range_self (x, x)))
  have hupper (t : ℝ) (ht : t ∈ Ioc 0 b) (x x' : X) :
      (d t).dist x x' ≤ D.dist (pi x) (pi x') + e t := by
    have h := (le_max_left ((d t).dist x x' - D.dist (pi x) (pi x')) 0).trans
      (le_csSup (hbounded t ht) (mem_range_self (x, x')))
    change (d t).dist x x' - D.dist (pi x) (pi x') ≤ e t at h
    linarith
  have he : Tendsto e (𝓝[Ioc 0 b] 0) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro epsilon hepsilon
    obtain ⟨delta, hdelta, hmod⟩ := compatible_modulus tauY hcompactY dAmbient D
      hAmbient hD (epsilon / 8) (by positivity)
    let r : ℝ := min (epsilon / 8) (delta / (2 * C))
    have hr : 0 < r := lt_min (by positivity) (by positivity)
    obtain ⟨K, _hK, hdense, hcomp⟩ := hcore r hr
    have ht : ∀ᶠ t in 𝓝[Ioc 0 b] 0, t ∈ Ioc 0 b := self_mem_nhdsWithin
    filter_upwards [ht, hdense, hcomp (epsilon / 8) (by positivity)] with t ht hnear hcomp
    have hpoint (x x' : X) :
        (d t).dist x x' - D.dist (pi x) (pi x') ≤ 3 * epsilon / 4 := by
      obtain ⟨k, hk, hxk⟩ := hnear x
      obtain ⟨l, hl, hxl⟩ := hnear x'
      have hr1 : r ≤ epsilon / 8 := min_le_left _ _
      have hr2 : C * r ≤ delta / 2 := by
        have hh := mul_le_mul_of_nonneg_left (min_le_right (epsilon / 8) (delta / (2 * C))) hC.le
        dsimp [r]
        convert hh using 1
        field_simp
      have hxkD := hmod (pi x) (pi k)
        ((hlower t ht x k).trans_lt ((mul_lt_mul_of_pos_left hxk hC).trans_le hr2) |>.trans
          (by linarith : delta / 2 < delta))
      have hxlD := hmod (pi x') (pi l)
        ((hlower t ht x' l).trans_lt ((mul_lt_mul_of_pos_left hxl hC).trans_le hr2) |>.trans
          (by linarith : delta / 2 < delta))
      have htri := (d t).dist_triangle x k x'
      have htri' := (d t).dist_triangle k l x'
      have hDtri := D.dist_triangle (pi k) (pi x) (pi l)
      have hDtri' := D.dist_triangle (pi x) (pi x') (pi l)
      rw [(d t).dist_comm l x'] at htri'
      rw [D.dist_comm (pi k) (pi x)] at hDtri
      have hkl := hcomp k hk l hl
      linarith
    have hsup : e t ≤ 3 * epsilon / 4 := by
      apply csSup_le (range_nonempty _)
      rintro z ⟨⟨x, x'⟩, rfl⟩
      exact max_le (hpoint x x') (by positivity)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnonneg t ht)]
    linarith
  have hfibre (t : ℝ) (ht : t ∈ Ioc 0 b) (x x' : X) (hxx' : pi x = pi x') :
      (d t).dist x x' ≤ e t := by
    have h := hupper t ht x x'
    simpa only [hxx', D.dist_self, zero_add] using h
  refine ⟨hnonneg, hupper, he, hfibre, ?_, ?_⟩
  · intro epsilon hepsilon
    filter_upwards [self_mem_nhdsWithin, he.eventually (gt_mem_nhds hepsilon)] with t ht hlt
    exact fun x x' hxx' => (hfibre t ht x x' hxx').trans_lt hlt
  · exact MarkedSubsequence.exists_marked_subsequence tauX tauY hcompactX hcompactY hnonempty
      b C hb hC d dAmbient D pi hpi hd hAmbient hD e hnonneg he hlower hupper

end Metric.MarkedExcess
