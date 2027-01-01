/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscBarrierContinuity
import OriginalDiscPoleIntervalSources

/-! # Proper-window estimates from the original affine data -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Choose finitely many ambient charts before introducing
the original scalar path. Recover both bounds at every good
projection point, with no projected data in the inputs. -/
def nativeDiscProperEstimateContract : Prop :=
  ∀ {X E : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E]
    (O : TopologicalSpace.Opens X) (q : X → ℝ) (y : X → E)
    (T : X → OpenPartialHomeomorph X E) (U : X → Set E)
    (w : X → E → ℝ) (s : X → E → ℂ) (B : X → E → E),
    (∀ p, p ∈ O ↔ 0 < q p) → (∀ p, q p ≤ 1) → nativeDiscAmbientData q y T U w s B →
    let Y := fun x : O => y x
    ∃ j : O → X, (range j).Finite ∧
      let S := fun x : O => (T (j x)).subtypeRestr (s := O) ⟨x⟩
      let V₀ := fun x => U (j x) ∩ (S x).target
      (∀ x, x ∈ (S x).source ∧ S x x ∈ V₀ x) ∧
      ∀ {ι : Type*} [Fintype ι] (I : Set ℝ) (φ v : ℝ → O → ℝ)
        (P A R : O → E → ℝ) (Z : O → ℝ)
        (e : O → Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
        (G : O → ℝ → E → E →L[ℝ] E →L[ℝ] ℝ) (C K b : ℝ)
        (l W : O → ℝ) (r : O → ι → ℝ) (a : ι → ℝ)
        (h : O → E →L[ℝ] E →L[ℝ] ℝ) (c m M D J V t₀ B₀ P₀ δ : ℝ),
        0 ≤ b → 0 < c → 0 < m → 0 ≤ D → 0 ≤ M → 0 ≤ C → 0 ≤ V → 0 ≤ J →
        0 < t₀ → 0 ≤ B₀ → 0 < P₀ → δ ∈ Ioc (0 : ℝ) 1 →
        nativeDiscGaugeData S V₀ I φ v P A R Z e G C K b →
        nativeDiscPoleData S P A R Z e b l (fun x : O => q x) W r a h c m M D J →
        (∀ t ∈ Ioc 0 b, ∀ x, |v t x| ≤ V) →
        ∃ C' D' k d : ℝ, 0 < C' ∧ 0 ≤ D' ∧ 0 < k ∧ 0 ≤ d ∧
        ∀ t ∈ Icc t₀ b, ∀ x : O,
          let L := 1 - Real.log (∏ i, r x i)
          δ * (∏ i, r x i) ≤ q x → -B₀ * L ≤ l x →
          (∀ w, ‖fderiv ℂ (Y ∘ (S x).symm) (S x x) w‖ ^ 2 ≤ P₀ * h x w w) →
          ∀ w, k * Real.exp (-d * L) * h x w w ≤ G x t (S x x) w w ∧
            G x t (S x x) w w ≤ C' * Real.exp (D' * L) * h x w w

/-- Choose the charts independently of the flow. Use one
barrier on the positive sheet. Only the final comparison
at the requested point uses the good projection bounds. -/
theorem native_disc_proper_estimate : nativeDiscProperEstimateContract := by
  intro X E _ _ _ _ _ _ _ O q y T U w s B ho hq ha Y
  obtain ⟨j, hj, hjx, hs⟩ := native_disc_original_bounds O q y T U w s B ho hq ha
  refine ⟨j, hj, hjx, ?_⟩
  intro ι _ I φ v P A R Z e G C K b l W r a h c m M D J V t₀ B₀ P₀ δ
    hb hc hm hD hM hC hV hJ ht₀ hB hP hδ hg hp hv
  let S := fun x : O => (T (j x)).subtypeRestr (s := O) ⟨x⟩
  let V₀ := fun x => U (j x) ∩ (S x).target
  let Q := fun x : O => q x
  let f := fun x => nativeDiscGauge (fun t => φ t ∘ (S x).symm) (P x) (A x)
  obtain ⟨κ, hk, hat, hdet⟩ := native_disc_adapted_atlas S V₀ I φ v P A R Z e G C K b
    l Q W r a h c m M D J V hb hc hm hD hg hp hv
  let V' := V + (Module.finrank ℝ E : ℝ)
  let u := nativeDiscBarrier φ l Q C V' κ
  have hV' : 0 ≤ V' := add_nonneg hV (Nat.cast_nonneg _)
  obtain ⟨H, hH, hh⟩ := native_disc_good_height C V' b B₀ κ δ hC hV' hb hB hk hδ
  have hlev := (native_disc_gauge_overlap S V₀ I φ v P A R Z e G C K b hb hg).2
  obtain ⟨_, hi, hK, hφ, _, _, hcφ, hchart, _⟩ := hg
  have hu : ContinuousOn (Function.uncurry u) (Ioc 0 b ×ˢ univ) := by
    apply native_disc_barrier_continuity S I φ l Q b C V' κ hi hφ
    intro x
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hl, hlog, _⟩ := hp.2 x
    exact ⟨(hjx x).1, hl.continuousAt, hlog.continuousAt⟩
  have hr (x : O) : (∏ i, r x i) ∈ Ioc (0 : ℝ) 1 := by
    have hr' := (hp.2 x).2.2.2.1
    exact ⟨Finset.prod_pos (fun i _ => (hr' i).1),
      Finset.prod_le_one₀ (fun i _ => (hr' i).1.le) (fun i _ => (hr' i).2)⟩
  have height (t : ℝ) (ht : t ∈ Icc 0 b) (x : O) :=
    hh (φ t x) (l x) (Q x) (∏ i, r x i) t (hcφ t ht x) (hp.2 x).1
      (hp.2 x).2.1 (hr x) ht
  obtain ⟨C', D', k, d, h₁, h₂, h₃, h₄, htest⟩ :=
    hs u f t₀ b (C + (K + b * K)) (c / 2) M (Real.exp (V + 2 * J)) (2 * J / κ)
      κ H P₀ (Real.exp (-V)) (2 * J) ht₀ (by positivity) (by positivity) hM
      (Real.exp_pos _).le hk hH hP (Real.exp_pos _) (by positivity) hu
      (fun t ht x => (height t (Ioc_subset_Icc_self ht) x).1) hat
  refine ⟨C', D', k, d, h₁, h₂, h₃, h₄, ?_⟩
  intro t ht x L hgood hl hproj
  have ht' : t ∈ Ioc 0 b := ⟨ht₀.trans_le ht.1, ht.2⟩
  have ht'' := Ioc_subset_Icc_self ht'
  obtain ⟨_, hx, _, _, _, hdata⟩ := hchart x
  obtain ⟨_, _, _, _, _, _, hgs, hgp, _⟩ := (hdata t ht'').2 _ hx
  obtain ⟨_, _, _, _, _, _, _, hhs, hhp, _⟩ := hp.2 x
  exact htest t ht x L ((height t ht'' x).2 hgood hl) (e x) (G x t (S x x)) (h x)
    hgs hgp hhs hhp ((hlev t ht'' x).2 _ hx) hproj (hdet t ht' x)

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_proper_estimate))

end DifferentialGeometry.PDE.RicciFlow
end
