/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AllCenterLimitParabolicMass
import RicciFlow.Bamler.MetricFlow.PointConvergenceTail
import RicciFlow.Bamler.MetricFlow.OriginalSourceReindex
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealization
import RicciFlow.Bamler.Entropy.NashLowerTransport
import RicciFlow.Bamler.Entropy.NashDoubling
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution

/-! # Finite-tail source inputs for original parabolic mass bounds

One finite shift converts eventual admission and entropy data on an already
selected original sequence into the all-index source inputs used by the
existing all-center mass theorem.  The shift is fixed before centers, radii,
approximating families, and measured times.  The entropy loss is the exact
two-scale loss when the requested reference time is earlier than the original
anchor, and is zero when it is later.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.MetricFlow Bamler.SmoothFlow Bamler.MetricFlow.Correspondence
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal NNReal

universe u

private local instance {n : ℕ} [NeZero n] :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩

namespace RicciFlow.Bamler.Structure

/-- A single finite tail supplies the admitted original source slab, the exact
entropy budget at the reference time and throughout the measured band, and
finite-shift transport for predicates on the already selected sequence.

The deeper lower endpoint `min a (T - τ₀)` is source-only: the scalar floor in
the two-scale branch is still measured from `a`.  The frequent-predicate
clauses compare only `ρ (k + N)` with `ρ k`; they make no assertion about
arbitrary frequent predicates before the selection `ρ`. -/
theorem exists_tail_allCenter_source_inputs_of_eventual_anchor
    {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval}
    (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (hregular : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hf : ∀ k,
      RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf)
    {T τ₀ Y a u₀ v δ m : ℝ} (hτ₀ : 0 < τ₀)
    (hanchor : ∀ᶠ k in atTop, T - τ₀ ∈ (D k).carrier)
    (hincl : ∀ c d, Icc c d ⊆ Pinf.times →
      ∀ᶠ k in atTop, Icc c d ⊆ (D k).carrier)
    (p : ∀ k, M k)
    (hN : ∀ᶠ k in atTop,
      -Y ≤ pointedNashEntropy (S k).base.metric (K k) (T - τ₀) T (p k))
    (ρ : ℕ → ℕ) (hρ : StrictMono ρ)
    (hslabInf : Icc a T ⊆ Pinf.times)
    (huv : u₀ ≤ v) (hδ : 0 < δ) (hbuffer : δ ≤ u₀ - a)
    (hm : 0 < m) (hgap : m ≤ T - v) :
    let aSrc : ℝ := min a (T - τ₀)
    let Yu : ℝ := if u₀ < T - τ₀ then
      Y + (n : ℝ) / 2 *
        Real.log (((T - u₀) / τ₀) *
          (1 + (T - u₀ - τ₀) / (u₀ - a)))
      else Y
    ∃ N : ℕ,
      let κ : ℕ → ℕ := fun k ↦ ρ (k + N)
      StrictMono κ ∧
      (∀ k, Icc aSrc T ⊆ (D (κ k)).carrier) ∧
      (∀ k, -Yu ≤
        pointedNashEntropy (S (κ k)).base.metric (K (κ k)) u₀ T (p (κ k))) ∧
      (∀ k t, t ∈ Icc u₀ (v + m / 2) →
        -Yu ≤ pointedNashEntropy
          (S (κ k)).base.metric (K (κ k)) t T (p (κ k))) ∧
      0 < m / 2 ∧ a < u₀ ∧ v + m / 2 < T ∧
      (∀ t, t ∈ Icc u₀ (v + m / 2) →
        δ ≤ t - a ∧ m / 2 ≤ T - t) ∧
      (∀ Q : ℕ → Prop, (∀ i, Q i) → ∀ k, Q (κ k)) ∧
      (∀ Q : ℕ → Prop,
        (∀ᶠ k in atTop, Q (κ k)) ↔ ∀ᶠ k in atTop, Q (ρ k)) ∧
      (∀ Q : ℕ → Prop,
        (∃ᶠ k in atTop, Q (κ k)) ↔ ∃ᶠ k in atTop, Q (ρ k)) := by
  dsimp only
  have hau : a < u₀ := by linarith only [hδ, hbuffer]
  have hvT : v < T := by linarith only [hm, hgap]
  have huT : u₀ < T := huv.trans_lt hvT
  have haT : a < T := hau.trans huT
  have haSrcT : min a (T - τ₀) < T :=
    (min_le_left a (T - τ₀)).trans_lt haT
  have haSrcu : min a (T - τ₀) ≤ u₀ :=
    (min_le_left a (T - τ₀)).trans hau.le
  have hn : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    exact NeZero.pos n
  have hev := hρ.tendsto_atTop.eventually
    ((hincl a T hslabInf).and (hanchor.and hN))
  obtain ⟨N, htail⟩ := eventually_atTop.mp hev
  let κ : ℕ → ℕ := fun k ↦ ρ (k + N)
  have hκ : StrictMono κ := by
    intro i j hij
    exact hρ (Nat.add_lt_add_right hij N)
  have hdata (k : ℕ) :
      Icc a T ⊆ (D (κ k)).carrier ∧
      T - τ₀ ∈ (D (κ k)).carrier ∧
      -Y ≤ pointedNashEntropy
        (S (κ k)).base.metric (K (κ k)) (T - τ₀) T (p (κ k)) := by
    exact htail (k + N) (Nat.le_add_left N k)
  have hsource (k : ℕ) : Icc (min a (T - τ₀)) T ⊆ (D (κ k)).carrier := by
    have ha : a ∈ (D (κ k)).carrier := (hdata k).1 ⟨le_rfl, haT.le⟩
    have hT : T ∈ (D (κ k)).carrier := (hdata k).1 ⟨haT.le, le_rfl⟩
    have hmin : min a (T - τ₀) ∈ (D (κ k)).carrier := by
      by_cases h : a ≤ T - τ₀
      · simpa only [min_eq_left h] using ha
      · simpa only [min_eq_right (le_of_not_ge h)] using (hdata k).2.1
    exact (hi (κ k)).out hmin hT
  have hsolution (k : ℕ) : IsSolutionOn (S (κ k)) :=
    (hf (κ k)).isSolutionOn_of_ordConnected (hi (κ k)) haSrcT (hsource k)
  have hkernel (k : ℕ) : IsEvolvingHeatKernel
      (S (κ k)).base.metric (min a (T - τ₀)) T (K (κ k)) :=
    hK (κ k) (min a (T - τ₀)) T haSrcT (hsource k)
  have hsmooth (k : ℕ) : MetricFamilyLocallySmoothOn
      (S (κ k)).base.metric (min a (T - τ₀)) T :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn
      (hf (κ k)).metric_local_extension (hsource k)
  have hreg (k : ℕ) : Ioo (min a (T - τ₀)) T ⊆ (D (κ k)).regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr
      (Ioo_subset_Icc_self.trans (hsource k))).trans (hregular (κ k))
  have hNu (k : ℕ) :
      -(if u₀ < T - τ₀ then
          Y + (n : ℝ) / 2 *
            Real.log (((T - u₀) / τ₀) *
              (1 + (T - u₀ - τ₀) / (u₀ - a)))
        else Y) ≤
        pointedNashEntropy (S (κ k)).base.metric (K (κ k)) u₀ T (p (κ k)) := by
    by_cases hearly : u₀ < T - τ₀
    · have hτ₀₂ : τ₀ ≤ T - u₀ := by linarith only [hearly]
      have hτ₂ : T - u₀ ≤ T - min a (T - τ₀) := by
        linarith only [haSrcu]
      have hscalar (y : M (κ k)) :
          -(n : ℝ) / (2 * (u₀ - a)) ≤ (S (κ k)).scalar u₀ y := by
        have hb := scalar_lower_bound_from_earlier_slice
          (S (κ k)) (hsolution k) hau
          (fun t ht => (hdata k).1 ⟨ht.1, ht.2.trans huT.le⟩)
          (fun t ht => hreg k
            ⟨(min_le_left a (T - τ₀)).trans_lt ht.1, ht.2.trans huT⟩) y
        rw [finrank_euclideanSpace_fin] at hb
        exact hb.le
      have htwo := pointedNashEntropy_two_scale
        (S (κ k)) (hsolution k) (hkernel k) (hsmooth k) le_rfl
        (hreg k) (hsource k) hn hτ₀ hτ₀₂ hτ₂ (p (κ k))
          (fun y => by simpa only [sub_sub_cancel] using hscalar y)
      have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
      have hua : u₀ - a ≠ 0 := sub_ne_zero.mpr hau.ne'
      have hratio :
          (T - u₀) / τ₀ *
              (1 - (2 * (-(n : ℝ) / (2 * (u₀ - a))) / (n : ℝ)) *
                ((T - u₀) - τ₀)) =
            (T - u₀) / τ₀ *
              (1 + (T - u₀ - τ₀) / (u₀ - a)) := by
        field_simp [hnreal, hua, hτ₀.ne']
        ring
      have hbound := htwo.2.1
      rw [finrank_euclideanSpace_fin, hratio, sub_sub_cancel] at hbound
      simp only [SolutionOn.family_metric] at hbound
      simp only [ite_eq_left hearly]
      linarith only [hbound, (hdata k).2.2]
    · have hlater : T - τ₀ ≤ u₀ := le_of_not_gt hearly
      have hbound := pointedNashEntropy_ge_of_reference_le
        (S (κ k)) (hsolution k) (hkernel k) (hsmooth k) le_rfl
        (hreg k) (hsource k) hn
        (show min a (T - τ₀) ≤ T - τ₀ from min_le_right _ _)
        hlater huT (p (κ k)) (hdata k).2.2
      simpa only [ite_eq_right hearly] using hbound
  have hNband (k : ℕ) (t : ℝ) (ht : t ∈ Icc u₀ (v + m / 2)) :
      -(if u₀ < T - τ₀ then
          Y + (n : ℝ) / 2 *
            Real.log (((T - u₀) / τ₀) *
              (1 + (T - u₀ - τ₀) / (u₀ - a)))
        else Y) ≤
        pointedNashEntropy (S (κ k)).base.metric (K (κ k)) t T (p (κ k)) := by
    have htT : t < T := by linarith only [ht.2, hm, hgap]
    exact pointedNashEntropy_ge_of_reference_le
      (S (κ k)) (hsolution k) (hkernel k) (hsmooth k) le_rfl
      (hreg k) (hsource k) hn haSrcu ht.1 htT (p (κ k)) (hNu k)
  refine ⟨N, hκ, hsource, hNu, hNband, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hm]
  · exact hau
  · linarith only [hm, hgap]
  · intro t ht
    constructor <;> linarith only [hbuffer, ht.1, ht.2, hgap]
  · intro Q hQ k
    exact hQ (κ k)
  · intro Q
    change (∀ᶠ k in atTop, (Q ∘ ρ) (k + N)) ↔ ∀ᶠ k in atTop, (Q ∘ ρ) k
    rw [← Filter.eventually_map, Filter.map_add_atTop_eq_nat]
  · intro Q
    change (∃ᶠ k in atTop, (Q ∘ ρ) (k + N)) ↔ ∃ᶠ k in atTop, (Q ∘ ρ) k
    rw [← Filter.frequently_map, Filter.map_add_atTop_eq_nat]

end RicciFlow.Bamler.Structure
