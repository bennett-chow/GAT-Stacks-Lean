/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalAncientSliceTransitions

/-! # The limiting map of a physical overlap

The common spacetime point determines a unique target chart point. The
actual closed transition maps converge on the fixed source domain against
every continuous observation defined just on the chosen target domain.
-/
noncomputable section

open Set Filter Function TopologicalSpace DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation

universe u v

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- On a fixed slice the target coordinates of an overlapping point are unique and continuous. -/
theorem original_strict_past_unique_overlap_map (σ : ℕ → ℕ)
    (A B : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : ℝ) (ha : t ∈ A.lim.times) (hb : t ∈ B.lim.times)
    (V : Opens B.lim.Carrier) (S : Set A.lim.Carrier)
    (overlap : ∀ p ∈ S, ∃ q ∈ V, A.lim.toSpaceTime (p, ⟨t, ha⟩) =
      B.lim.toSpaceTime (q, ⟨t, hb⟩)) :
    ∃ η : S → V, Continuous η ∧
      ∀ p : S, ∀ q : V, A.lim.toSpaceTime (p.val, ⟨t, ha⟩) =
        B.lim.toSpaceTime (q.val, ⟨t, hb⟩) ↔ q = η p := by
  classical
  choose point mem equal using fun p : S => overlap p.val p.property
  let η (p : S) : V := ⟨point p, mem p⟩
  have fixed (p : S) (q : V) : A.lim.toSpaceTime (p.val, ⟨t, ha⟩) =
      B.lim.toSpaceTime (q.val, ⟨t, hb⟩) ↔ q = η p := by
    constructor
    · intro eq
      exact Subtype.ext (congrArg Prod.fst
        (B.lim.isOpenEmbedding_toSpaceTime.injective (eq.symm.trans (equal p))))
    · rintro rfl
      exact equal p
  have chart : Continuous (fun p : S => ((η p).val, (⟨t, hb⟩ : B.lim.times))) := by
    apply B.lim.isOpenEmbedding_toSpaceTime.isEmbedding.isInducing.continuous_iff.mpr
    exact (A.lim.isOpenEmbedding_toSpaceTime.continuous.comp
      (continuous_subtype_val.prodMk continuous_const)).congr equal
  have cont : Continuous η := (continuous_fst.comp chart).subtype_mk _
  exact ⟨η, cont, fixed⟩

/-- The limit change of coordinates is determined pointwise on the compact
overlap, before choosing the physical tail or any coordinate function. -/
theorem original_strict_past_transition_converges_to_overlap_map (σ : ℕ → ℕ)
    (A B : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (t : ℝ) (ha : t ∈ A.lim.times) (hb : t ∈ B.lim.times)
    (U : Opens A.lim.Carrier) (V : Opens B.lim.Carrier) [Nonempty U] [Nonempty V]
    (S : Set A.lim.Carrier) (hS : IsCompact S) (hU : (U : Set A.lim.Carrier) ⊆ S)
    (overlap : ∀ p ∈ S, ∃ q ∈ V, A.lim.toSpaceTime (p, ⟨t, ha⟩) =
      B.lim.toSpaceTime (q, ⟨t, hb⟩)) :
    ∃ η : S → V, Continuous η ∧
      (∀ p : S, ∀ q : V, A.lim.toSpaceTime (p.val, ⟨t, ha⟩) =
        B.lim.toSpaceTime (q.val, ⟨t, hb⟩) ↔ q = η p) ∧
      ∃ o : ℕ, ∃ (htA : ∀ i, t ∈ (A.chart (i + o)).times)
        (htB : ∀ i, t ∈ (B.chart (i + o)).times) (φ : ℕ → U → V),
        (∀ i, IsLocalDiffeomorph (𝓡 A.lim.dim) (𝓡 B.lim.dim) ∞ (φ i)) ∧
        (∀ i (z : U), ((A.chart (i + o)).slice ⟨t, htA i⟩ (A.toCarrier (i + o) z.val)).val =
          ((B.chart (i + o)).slice ⟨t, htB i⟩ (B.toCarrier (i + o) (φ i z).val)).val) ∧
        ∀ {Z : Type v} [PseudoMetricSpace Z] (obs : V → Z), Continuous obs →
          TendstoUniformly (fun i z => obs (φ i z)) (fun z : U => obs (η ⟨z.val, hU z.property⟩))
            atTop := by
  classical
  obtain ⟨η, cont, fixed⟩ := P.original_strict_past_unique_overlap_map
    σ A B t ha hb V S overlap
  obtain ⟨o, htA, htB, φ, row, test⟩ :=
    P.original_strict_past_transitions_on_precompact_overlap σ A B t ha hb U V S hS hU overlap
  refine ⟨η, cont, fixed, o, htA, htB, φ, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨_, _, dφ, _⟩ := row i
    exact dφ
  · intro i z
    obtain ⟨_, _, _, eq, _⟩ := row i
    exact (congrFun eq z).symm
  · intro Z _ obs hc
    let fallback := obs (Classical.choice (inferInstance : Nonempty V))
    let f (x : A.lim.Carrier) := if hx : x ∈ S then obs (η ⟨x, hx⟩) else fallback
    let g (y : B.lim.Carrier) := if hy : y ∈ V then obs ⟨y, hy⟩ else fallback
    have hf : ContinuousOn f S := continuousOn_iff_continuous_domRestrict.mpr (by
      apply (hc.comp cont).congr
      intro x
      change obs (η x) = f x.val
      simp only [f, dite_eq_left x.property])
    have hg : ContinuousOn g V := continuousOn_iff_continuous_domRestrict.mpr (by
      apply hc.congr
      intro y
      change obs y = g y.val
      simp only [g, dite_eq_left y.property])
    have conv := test f g hf hg (fun x hx y hy hxy => by
      have link := (fixed ⟨x, hx⟩ ⟨y, hy⟩).mp hxy
      simp only [f, g, dite_eq_left hx, dite_eq_left hy, link])
    simpa only [f, g, dite_eq_left (Subtype.prop _), dite_eq_left (hU (Subtype.prop _))] using conv

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
