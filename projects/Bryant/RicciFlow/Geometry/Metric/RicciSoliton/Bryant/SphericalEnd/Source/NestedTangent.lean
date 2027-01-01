/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NestedTimeDomains
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationaryConcentration

/-! # A single pointed sequence for a tangent at a different pole

We apply Bamler II, preprint Theorem 6.58 (journal Theorem 6.24), as in
Bamler–Chow–Deng–Ma–Zhang, Proposition 3.1. The first base time is eventually
an actual time in each rescaled source. The resulting compact-window limit
is the prescribed tangent with its original distinguished measure.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Function TopologicalSpace
open scoped Topology NNReal ENNReal
universe u

namespace Bamler.MetricFlow

/-- Restriction to the intrinsic support preserves the variance bound. -/
theorem IsHConcentrated.supportFlow {I : Set ℝ} {F : MetricFlow.{u} I} {H : NNReal}
    (h : F.IsHConcentrated H) : F.supportFlow.IsHConcentrated H := by
  intro s t hst x y
  have hh := h s t hst x.val y.val
  rw [← F.supportFlow_map_kernel s t hst x, ← F.supportFlow_map_kernel s t hst y] at hh
  exact (metricVariance_map_isometry (F.supportFlow.kernel s t hst x)
    (F.supportFlow.kernel s t hst y) (F.supportFlow_isometry s)).ge.trans hh

/-- Every rescaled pointed past inherits the concentration constant of its
parent flow, with its own restricted time domain and kernel measures. -/
theorem IsHConcentrated.rescaledPointedPair {I : Set ℝ} {F : MetricFlow.{u} I} {H : NNReal}
    (h : F.IsHConcentrated H) (t : I) (x : F.Slice t) (c : ℝ≥0) [NeZero c] :
    (F.rescaledPointedPair t x c).flow.IsHConcentrated H :=
  ((F.pointedPastPair t x).flow.isHConcentrated_parabolicRescale_iff c _ H).mpr
    (h.supportFlow.restrict _ inter_subset_left)

end Bamler.MetricFlow

namespace BryantBlueprint
open MetricFlow MetricFlowPair

/-- Actual single-sequence realization at the same measured tangent, after
discarding an initial segment of the first sequence. All scales and the
physical time of each pole are retained. -/
theorem exists_nested_pointed_tangent
    {T : ℝ} {F : MetricFlow.{u} (Ico 0 T)} (t : ℕ → Ico 0 T)
    (p : ∀ n, F.Slice (t n)) (l : ℕ → ℝ≥0) [∀ n, NeZero (l n)]
    {P : MetricFlowPair.{u} (Iio (0 : ℝ))}
    (hc : FConvergesOnCompactIntervals (fun n => F.rescaledPointedPair (t n) (p n) (l n)) P)
    {H : NNReal} (hF : F.IsHConcentrated H) (hP : P.flow.IsHConcentrated H)
    (s : P.times) (q : P.flow.Slice s) {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (htan : P.IsTangentFlowAtInfinity s q Q) :
    let R := fun n => F.rescaledPointedPair (t n) (p n) (l n)
    ∃ (N : ℕ) (ht : ∀ n, (s : ℝ) ∈ (R (n + N)).times)
      (xs : ∀ n, (R (n + N)).flow.Slice ⟨s, ht n⟩)
      (d : ℕ → ℝ≥0) (_hd : ∀ n, NeZero (d n)),
      Tendsto (fun n => (d n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n => (d n : ℝ) * (l (n + N) : ℝ)) atTop atTop ∧
      (∀ K : ℝ, ∀ᶠ n in atTop, ∀ r ∈ Icc (-K) 0,
        (t (n + N) : ℝ) + (s : ℝ) / (l (n + N) : ℝ) ^ 2 +
          r / ((d n : ℝ) * (l (n + N) : ℝ)) ^ 2 ∈ Ioo 0 T) ∧
      ∃ D : Correspondence.{u, u} (fun o => (rescaledPairFamily
          (fun n => (R (n + N)).pointedPast ⟨s, ht n⟩ (xs n)) s Q d o).flow) (Iic 0),
        (∀ v, CompleteSpace (D.Space v)) ∧ (∀ v, SeparableSpace (D.Space v)) ∧
        D.times none = Q.times ∧ ConvergesWithinOnCompacts (rescaledPairFamily
          (fun n => (R (n + N)).pointedPast ⟨s, ht n⟩ (xs n)) s Q d) D ∅ := by
  dsimp only
  let R := fun n => F.rescaledPointedPair (t n) (p n) (l n)
  have hs := P.subset s.2
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_mem_rescaledPointedPair_times hc ⟨s, hs⟩)
  let k : ℕ → ℕ := fun n => n + N
  have hk : StrictMono k := fun _ _ h => Nat.add_lt_add_right h N
  obtain ⟨A, C, hconv⟩ := hc
  let B := fun (o : Option ℕ) => limitFamily R P (o.map k)
  have hsB (o : Option ℕ) : (s : ℝ) ∈ (B o).times := by
    cases o with
    | none => exact s.2
    | some n => exact hN (k n) (Nat.le_add_left N n)
  have hHB (o : Option ℕ) : (B o).flow.IsHConcentrated H := by
    cases o with
    | none => exact hP
    | some n => exact hF.rescaledPointedPair _ _ _
  obtain ⟨δ, hnz, hδ, hQ⟩ := htan
  obtain ⟨ys, _, _, κ, _, hκδ, D, hDc, hDs, hDt, hD⟩ :=
    MetricFlowPair.ConvergesWithinOnCompacts.exists_convergesWithinOnCompacts_tangentFlowAtInfinity
      (P := B) (C := C.reindex (Option.map k)) (hconv.comp_strictMono hk)
      ordConnected_Iio hHB hsB hQ hδ
  let d := fun n => δ (κ n)
  have hx (K : ℝ) (hK : 0 < K) :
      ∀ᶠ n in atTop, -K ∈ nestedTimeDomain T (t (k n)) s (l (k n)) (d n) := by
    have hwin : Icc (-K) (-K) ⊆ Iic (0 : ℝ) := fun _ hu => hu.2.trans (neg_nonpos.mpr hK.le)
    filter_upwards [(hD (-K) (-K) hwin).2.1] with n h
    exact h.1 (left_mem_Icc.mpr le_rfl)
  obtain ⟨hdil, hreg⟩ := regular_windows_of_nested_time_domains (le_of_lt hs)
    (fun n => t (k n)) (fun n => l (k n)) d hx
  exact ⟨N, fun n => hsB (some n), fun n => ys (some n), d, fun n => hnz (κ n),
    hκδ, hdil, hreg, D, hDc, hDs, hDt, hD⟩

end BryantBlueprint
