/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentSourceRowSelection
import RicciFlow.Bamler.MetricFlow.PairVaryingSubsequence

/-! # Selecting an actual limit of uniformly presented tangent source pairs

Apply native closed Ricci-flow compactness to genuine presenting rows,
then transfer convergence back to the original source pairs. The target
and original entropy floor are shared by the two constructions.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

/-- Compactness output for the original sequence of presented pairs.
This object does not assert a tangent property for an arbitrary sequence. -/
structure ClosedTangentSourceLimit (F : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ))) (L : ℝ) where
  seq : ℕ → ℕ
  strict : StrictMono seq
  limit : MetricFlowPair.{u} (Iic (0 : ℝ))
  all_times : limit.times = Iic 0
  future_continuous : limit.flow.IsFutureContinuous
  bounds : ∀ J ⊆ Iic (0 : ℝ),
    limit.CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 (fun _ => 1) 1
  pole : limit.HasSingletonSlice 0
  presentation : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L limit
  comparison : Correspondence.{u, u}
    (fun o => (varyingFamily (fun n => F (seq n)) limit o).flow) (Iic 0)
  complete : ∀ t, CompleteSpace (comparison.Space t)
  separable : ∀ t, SeparableSpace (comparison.Space t)
  converges : ConvergesWithinOnCompacts
    (varyingFamily (fun n => F (seq n)) limit) comparison ∅

/-- Uniform closed presentations select one actual future-continuous
ancient limit, on a strict original subsequence, with the same entropy
floor. No outer target, smooth comparison or measure comparison is assumed. -/
theorem exists_closedTangentSourceLimit {L : ℝ}
    (F : ℕ → MetricFlowPair.{u} (Iic (0 : ℝ)))
    (P : ∀ n, ClosedNoncollapsedLimitPresentation (E := E) (N := N)
      (le_refl 0) L (F n)) : Nonempty (ClosedTangentSourceLimit (E := E) (N := N) F L) := by
  classical
  obtain ⟨D⟩ := exists_closedTangentSourceRows F P
  let d := fun k => (P k).depth (D.inner k)
  let g := fun k => (P k).metric (D.inner k)
  let hg := fun k => (P k).ricciFlow (D.inner k)
  let p := fun k => (P k).pole (D.inner k)
  let I := fun k => (closedPoleSlab (d k) 0 (le_refl 0)).carrier
  let A := fun k => closedPoleHeatPair (le_refl 0) (d k) (g k) (hg k) (p k)
  have hmem (t : ℝ) : t ∈ Iic (0 : ℝ) ↔ ∀ᶠ k in atTop, t ∈ I k := by
    constructor
    · intro ht
      obtain ⟨K, hK⟩ := exists_nat_ge (-t)
      filter_upwards [D.depth_tendsto.eventually (eventually_ge_atTop K)] with k hk
      exact ⟨by linarith [show (K : ℝ) ≤ d k by exact_mod_cast hk], ht⟩
    · intro ht
      obtain ⟨k, hk⟩ := ht.exists
      exact hk.2
  have hbound (k : ℕ) : (A k).CompactnessBounds {0}
      (bamlerHn (Module.finrank ℝ E)) 0 (fun _ => 1) 1 := by
    have htop : IsGreatest (I k) 0 :=
      isGreatest_Icc (by have := Nat.cast_nonneg (α := ℝ) (d k); linarith)
    exact (superRicciFlowHeatKernelPair_compactnessBounds_of_locallySmooth
      ordConnected_Icc (hg k).locallySmooth ((hg k).isSuperRicciFlowOn.mono interior_subset)
      htop (p k) (singleton_subset_iff.mpr htop.1) zero_le_one (fun _ _ => le_rfl)).1
  obtain ⟨κ, hκ, _, _, _, R, hR, hfuture, hRb, _, _, C, _, _, _, hconv, _, _, _, _⟩ :=
    exists_futureContinuous_limit_of_varying_intervals (I := I) (Iinf := Iic (0 : ℝ))
      (fun _ => ordConnected_Icc) ordConnected_Iic bddAbove_Iic
      (fun _ => by rw [csSup_Iic]; exact fun _ ht => ht.2) hmem zero_lt_one
      (fun _ _ => zero_lt_one) A (fun _ => Subset.rfl)
      (fun k => by
        have hret : Iic (0 : ℝ) ∩ {0} = ({0} : Set ℝ) := by simp
        simpa only [csSup_Iic, hret] using hbound k)
  have hpole : R.HasSingletonSlice 0 := by
    simpa only [csSup_Iic] using hasSingletonSlice_of_terminal_zero_variance R
      (show sSup (Iic (0 : ℝ)) ∈ Iic (0 : ℝ) by simp only [csSup_Iic, mem_Iic, le_refl])
      (hRb _ Subset.rfl)
  let S : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L R := {
    depth := d ∘ κ
    depth_tendsto := D.depth_tendsto.comp hκ.tendsto_atTop
    metric := g ∘ κ
    ricciFlow := fun n => hg (κ n)
    pole := p ∘ κ
    comparison := C
    converges := hconv
    entropy := Eventually.of_forall (fun n => D.entropy (κ n)) }
  have hlocal : ∀ a b : ℝ, ∀ hab : Icc a b ⊆ Iic (0 : ℝ), ∀ ε : ℝ≥0∞, 0 < ε →
      ∀ᶠ n in atTop, ∃ h : Icc a b ⊆ Iic (0 : ℝ),
        fDistance ((F (κ n)).restrict h) (R.restrict hab) (∅ ∩ Icc a b) < ε := by
    intro a b hab ε hε
    obtain ⟨r, _, hr, hre⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    have hr0 : 0 < r := ENNReal.ofReal_pos.mp hr
    let δ : ℝ≥0∞ := ENNReal.ofReal (r / 2)
    have hδ : 0 < δ := ENNReal.ofReal_pos.mpr (half_pos hr0)
    have hsum : δ + δ < ε := calc
      δ + δ = ENNReal.ofReal r := by
        dsimp [δ]
        rw [← ENNReal.ofReal_add (half_pos hr0).le (half_pos hr0).le, add_halves]
      _ < ε := hre
    have H := hconv a b hab
    filter_upwards [hκ.tendsto_atTop.eventually (D.local_distance a b hab δ hδ),
      H.2.1, H.2.2.eventually_lt_const hδ] with n hn hdom hsmall
    obtain ⟨hrow, hnear⟩ := hn
    have hd := fDistance_restrict_le_fDistanceWithin (J := ∅)
      (varyingFamily (fun n => A (κ n)) R) C n hdom.1 hab H.1
    simp only [empty_inter] at hd hsmall ⊢
    have hnear' : fDistance ((F (κ n)).restrict hab) ((A (κ n)).restrict hrow) ∅ < δ := by
      rw [fDistance_comm]
      exact hnear
    exact ⟨hab, (fDistance_triangle _ ((A (κ n)).restrict hrow) _ ∅).trans_lt
      ((ENNReal.add_lt_add hnear' (hd.trans_lt hsmall)).trans hsum)⟩
  obtain ⟨B, hBc, hBs, _, hB⟩ := exists_convergesWithinOnCompacts
    (varyingFamily (fun n => F (κ n)) R) ordConnected_Iic ∅ hlocal
  exact ⟨{
    seq := κ
    strict := hκ
    limit := R
    all_times := hR
    future_continuous := hfuture
    bounds := hRb
    pole := hpole
    presentation := S
    comparison := B
    complete := hBc
    separable := hBs
    converges := hB }⟩

end RicciFlow.VolumeDichotomy
