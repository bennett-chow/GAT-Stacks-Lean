/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ClassicalModel
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.CurvatureContinuity
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! # The first time jet on a closed ancient slab

The Ricci-flow equation in the pinned library is initially imposed only on the
regular (open) time interval. Here continuity of the metric and Ricci tensor
extends that equation to the terminal slice, as a LEFT derivative. No positive
source-time window is required. The comparison theorem transfers uniform Ricci
evaluation convergence to uniform first-time-jet convergence in a common,
time-independent spatial gauge.

The sign and factor follow the Ricci-flow convention in the local reference
MSM293, `tex/Chapter-01.tex`, equation `eq:rf`.

This is a reduction, not the missing equivalence between the candidate classical
model and smooth spacetime convergence: deriving Ricci convergence from the fixed
reference spatial C² bounds, and handling all mixed jets, remain separate tasks.
-/

noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- The actual PDE extends to the terminal time from the left. An ordinary
(two-sided) derivative at that time is deliberately not asserted. -/
theorem metric_hasDerivWithinAt_terminal
    {a b : ℝ} (hab : a < b)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b hab.le))
    (hS : IsSolutionOn S) (x : M) (v w : TangentSpace I x) :
    HasDerivWithinAt (fun t => (S.family.metric t).inner x v w)
      (-2 * S.ricciAt b x (vec2 v w)) (Iic b) b := by
  have hd (t : ℝ) (ht : t ∈ Ioo a b) :=
    metricDerivAt S hS (⟨t, ht⟩ : RealTimeInterval.RegularTime _) x v w
  have hc : ContinuousWithinAt (fun t => (S.family.metric t).inner x v w)
      (Ioo a b) b :=
    (hS.smoothMetric.coeff_cont x v w b ⟨hab.le, le_rfl⟩).mono Ioo_subset_Icc_self
  have hr : Tendsto (fun t => -2 * S.ricciAt t x (vec2 v w))
      (𝓝[<] b) (𝓝 (-2 * S.ricciAt b x (vec2 v w))) :=
    ((hS.continuousOn_ricciAt x v w b ⟨hab.le, le_rfl⟩).const_mul (-2)).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioo_mem_nhdsLT hab) Ioo_subset_Icc_self)
  apply hasDerivWithinAt_Iic_of_tendsto_deriv
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt) hc
    (Ioo_mem_nhdsLT hab)
  apply hr.congr'
  filter_upwards [Ioo_mem_nhdsLT hab] with t ht
  exact (hd t ht).deriv.symm

/-- The terminal first time jet is measured using the one-sided interval. -/
theorem metric_derivWithin_terminal
    {a b : ℝ} (hab : a < b)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b hab.le))
    (hS : IsSolutionOn S) (x : M) (v w : TangentSpace I x) :
    derivWithin (fun t => (S.family.metric t).inner x v w) (Iic b) b =
      -2 * S.ricciAt b x (vec2 v w) :=
  (metric_hasDerivWithinAt_terminal hab S hS x v w).derivWithin
    (uniqueDiffWithinAt_Iic b)

/-- At all times after the lower boundary the same past-time derivative gives
both the interior PDE and its one-sided terminal extension. Using a larger slab
lets a consumer include the lower boundary of any smaller compact window. -/
theorem metric_derivWithin_past
    {a b : ℝ} (hab : a < b)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b hab.le))
    (hS : IsSolutionOn S) {t : ℝ} (ht : t ∈ Ioc a b)
    (x : M) (v w : TangentSpace I x) :
    derivWithin (fun s => (S.family.metric s).inner x v w) (Iic b) t =
      -2 * S.ricciAt t x (vec2 v w) := by
  rcases ht.2.eq_or_lt with h | h
  · subst t
    exact metric_derivWithin_terminal hab S hS x v w
  · have hreg : t ∈ (RealTimeInterval.closed a b hab.le).regular := ⟨ht.1, h⟩
    exact (metricDerivAt S hS ⟨t, hreg⟩ x v w).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Iic b t ht.2)

/-- Exact first-time-jet error comparison, including the terminal slice.
All vectors lie in the same tangent space and are independent of time. -/
theorem terminal_timeJet_error
    {a b : ℝ} (hab : a < b)
    (S L : SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b hab.le))
    (hS : IsSolutionOn S) (hL : IsSolutionOn L)
    (x : M) (v w : TangentSpace I x) :
    ‖derivWithin (fun t => (S.family.metric t).inner x v w) (Iic b) b -
      derivWithin (fun t => (L.family.metric t).inner x v w) (Iic b) b‖ =
      2 * ‖S.ricciAt b x (vec2 v w) - L.ricciAt b x (vec2 v w)‖ := by
  rw [metric_derivWithin_terminal hab S hS, metric_derivWithin_terminal hab L hL,
    ← mul_sub, norm_mul]
  norm_num

/-- Uniform Ricci evaluation convergence implies uniform convergence of terminal
first time jets. This applies on any common spatial set after pulling the flows
back by time-independent charts; no compactness of the whole manifold is used. -/
theorem terminal_timeJet_uniform_convergence
    {a b : ℝ} (hab : a < b)
    (S : ℕ → SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b hab.le))
    (L : SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b hab.le))
    (hS : ∀ k, IsSolutionOn (S k)) (hL : IsSolutionOn L)
    (K : Set M) (v w : (x : M) → TangentSpace I x)
    (hRic : ∀ ε > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ x ∈ K,
      ‖(S k).ricciAt b x (vec2 (v x) (w x)) - L.ricciAt b x (vec2 (v x) (w x))‖ < ε) :
    ∀ ε > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ x ∈ K,
      ‖derivWithin (fun t => ((S k).family.metric t).inner x (v x) (w x)) (Iic b) b -
        derivWithin (fun t => (L.family.metric t).inner x (v x) (w x)) (Iic b) b‖ < ε := by
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := hRic (ε / 2) (by positivity)
  refine ⟨k₀, fun k hk x hx => ?_⟩
  rw [terminal_timeJet_error hab (S k) L (hS k) hL]
  have := hk₀ k hk x hx
  linarith

/-- The same PDE reduction is uniform in space AND time through the terminal
slice. The Ricci errors and metric time jets use exactly the same spatial gauge. -/
theorem past_timeJet_uniform_convergence
    {a b : ℝ} (hab : a < b)
    (S : ℕ → SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b hab.le))
    (L : SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b hab.le))
    (hS : ∀ k, IsSolutionOn (S k)) (hL : IsSolutionOn L)
    (K : Set M) (J : Set ℝ) (hJ : J ⊆ Ioc a b)
    (v w : (x : M) → TangentSpace I x)
    (hRic : ∀ ε > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ x ∈ K, ∀ t ∈ J,
      ‖(S k).ricciAt t x (vec2 (v x) (w x)) - L.ricciAt t x (vec2 (v x) (w x))‖ < ε) :
    ∀ ε > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ x ∈ K, ∀ t ∈ J,
      ‖derivWithin (fun s => ((S k).family.metric s).inner x (v x) (w x)) (Iic b) t -
        derivWithin (fun s => (L.family.metric s).inner x (v x) (w x)) (Iic b) t‖ < ε := by
  intro ε hε
  obtain ⟨k₀, hk₀⟩ := hRic (ε / 2) (by positivity)
  refine ⟨k₀, fun k hk x hx t ht => ?_⟩
  rw [metric_derivWithin_past hab (S k) (hS k) (hJ ht),
    metric_derivWithin_past hab L hL (hJ ht), ← mul_sub, norm_mul]
  have hn : ‖(-2 : ℝ)‖ = 2 := by norm_num
  rw [hn]
  have := hk₀ k hk x hx t ht
  linarith

end RicciFlow.VolumeDichotomy
