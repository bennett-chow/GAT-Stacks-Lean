/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLogGrowth
import OriginalDiscFiniteCoverSources

/-! # Exceptional logarithm on the original moving metrics -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Actual quadratic comparisons and pointwise growth on the
same open manifold. Integrated action is separate. -/
def nativeDiscExceptionalGrowthContract : Prop :=
  ∀ {X E ι α : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E] [FiniteDimensional ℂ E]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [Fintype ι]
    (Ω : TopologicalSpace.Opens X) (r : X → ι → ℝ) (a : ι → ℝ)
    (φ v : ℝ → Ω → ℝ) (l W : Ω → ℝ) (I : Set ℝ) (t₀ b : ℝ)
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) X)
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Ω) (d : α → X → ℝ),
    0 < t₀ → 0 ≤ b → (∀ x : Ω, ∀ i, r x i ∈ Ioc (0 : ℝ) 1) →
    (∀ p, p ∈ Ω ↔ 0 < ∏ i, r p i) →
    (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x => r x i)) →
    (∀ i, Continuous (d i)) → (∀ x, ∃ i, 0 < d i x) →
    let H := h.restrictOpen Ω
    (∀ i, nativeDiscProjectionData (E := E) Ω (fun x => TangentSpace 𝓘(ℝ, E) x)
      r a φ v l W I t₀ b (fun x u => H.inner x u u)
        (fun t x u => (g t).inner x u u) (d i)) →
    let L := fun x : Ω => 1 - Real.log (∏ i, r x i)
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ L ∧ (∀ x, 1 ≤ L x) ∧
    (∀ z : ℝ, IsCompact {x | L x ≤ z}) ∧
    (∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ Icc t₀ b, ∀ x,
      normGradSqFun (g t) L x ≤ C * Real.exp (C * L x)) ∧
    ∃ N : ℕ, 0 < N ∧ ∀ t ∈ Icc t₀ b, ∀ x : Ω, ∀ u,
      Real.exp (-(N : ℝ) * L x) * H.inner x u u ≤ (g t).inner x u u ∧
      (g t).inner x u u ≤ Real.exp ((N : ℝ) * L x) * H.inner x u u

/-- Use the product itself in the ambient metric and the
lower comparison on its positive set. The proper-window
time interval and the moving metric agree in both steps. -/
theorem native_disc_exceptional_growth : nativeDiscExceptionalGrowthContract := by
  intro X E ι α _ _ _ _ _ _ _ _ _ _ Ω r a φ v l W I t₀ b h g d
    ht₀ hb hr ho hs hd hi H hdata L
  let R := fun x => ∏ i, r x i
  have hR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ R :=
    ContMDiff.prod (f := fun i x => r x i) (fun i _ => hs i)
  have hr' (x : Ω) : R x ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => (hr x i).1.le) (fun i _ => (hr x i).2)
  obtain ⟨N, hN, hmetric⟩ := native_disc_polynomial_metric (E := E) Ω
    (fun x => TangentSpace 𝓘(ℝ, E) x) r a φ v l W I t₀ b
    (fun x u => H.inner x u u) (fun t x u => (g t).inner x u u) d ht₀ hb hr
    (fun x u => metric_inner_self_nonneg H x u) hd hi hdata
  obtain ⟨hL, hl, hc, hg⟩ :=
    native_disc_log_growth Ω R (Icc t₀ b) h g N ho hr' hR
      (fun t ht x u => (hmetric t ht x u).1)
  exact ⟨hL, hl, hc, hg, N, hN, hmetric⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_exceptional_growth))

end DifferentialGeometry.PDE.RicciFlow
end
