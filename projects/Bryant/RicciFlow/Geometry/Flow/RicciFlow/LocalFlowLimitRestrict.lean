/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitParabolicPullback

/-!
# Restricting a `LocalFlowLimit` to a subsequence

R-L2 advisory A3 (review of IC-45): a local flow limit `L : LocalFlowLimit g y hst r R` and a
strictly increasing `φ : ℕ → ℕ` give the local flow limit `L.restrict φ hφ` along the
subsequence `L.sub ∘ φ`, with charts `L.chart ∘ φ` and pulled-back families `L.pullback ∘ φ`; the
limit manifold, domain, centre and limit flow are unchanged. This lets later lanes (L5, L6) take
several subsequential limits (conjugate heat kernels, heat flows, countably many base points) on
one common subsequence: apply a headline to `L`, restrict along its `φ`, and apply the next
headline to the restriction.

## Main results

- `LocalFlowLimit.restrict`: the restricted local flow limit.
- `restrict_sub`, `restrict_chart`, `restrict_pullback`, `restrict_limit`, `restrict_domain`,
  `restrict_center`, `restrict_metric`, `pullbackFun_restrict`: its data.
-/

open Set Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Geometry.LocalFlowLimitAdapter

universe u

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)]
  [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t : ℝ}
  {hst : s < t} {r R : ℝ}

namespace LocalFlowLimit

/-- **The restriction of a local flow limit to a subsequence** (R-L2 A3). For a strictly
increasing `φ`, the local flow limit along `L.sub ∘ φ`, with charts `L.chart ∘ φ` and pulled-back
families `L.pullback ∘ φ`; the limit manifold, metric, domain, centre and limit flow are those of
`L`. The convergence is inherited because `φ k ≥ k`. -/
def restrict (L : LocalFlowLimit g y hst r R) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    LocalFlowLimit g y hst r R where
  sub := L.sub ∘ φ
  strictMono_sub := L.strictMono_sub.comp hφ
  Q := L.Q
  metric := L.metric
  domain := L.domain
  center := L.center
  chart k := L.chart (φ k)
  isCompact_closure_domain := L.isCompact_closure_domain
  center_mem := L.center_mem
  closure_subset_source k := L.closure_subset_source (φ k)
  chart_center k := L.chart_center (φ k)
  closedBall_subset k := L.closedBall_subset (φ k)
  image_subset k := L.image_subset (φ k)
  pullback k := L.pullback (φ k)
  pullback_inner k := L.pullback_inner (φ k)
  limit := L.limit
  limit_terminal := L.limit_terminal
  isSolutionOn_limit := L.isSolutionOn_limit
  tendsto K hK m ε hε := by
    obtain ⟨N, hN⟩ := L.tendsto K hK m ε hε
    exact ⟨N, fun k hk v hv => hN (φ k) (hk.trans (hφ.id_le k)) v hv⟩

variable (L : LocalFlowLimit g y hst r R) {φ : ℕ → ℕ} (hφ : StrictMono φ)

/-- The subsequence of the restriction. -/
@[simp] theorem restrict_sub (k : ℕ) : (L.restrict φ hφ).sub k = L.sub (φ k) :=
  rfl

/-- The charts of the restriction. -/
@[simp] theorem restrict_chart (k : ℕ) : (L.restrict φ hφ).chart k = L.chart (φ k) :=
  rfl

/-- The pulled-back families of the restriction. -/
@[simp] theorem restrict_pullback (k : ℕ) : (L.restrict φ hφ).pullback k = L.pullback (φ k) :=
  rfl

/-- The limit flow of the restriction. -/
@[simp] theorem restrict_limit : (L.restrict φ hφ).limit = L.limit :=
  rfl

/-- The domain of the restriction. -/
@[simp] theorem restrict_domain : (L.restrict φ hφ).domain = L.domain :=
  rfl

/-- The centre of the restriction. -/
@[simp] theorem restrict_center : (L.restrict φ hφ).center = L.center :=
  rfl

/-- The terminal limit metric of the restriction. -/
@[simp] theorem restrict_metric : (L.restrict φ hφ).metric = L.metric :=
  rfl

/-- The pulled-back functions of the restriction are those of `L` along `φ`. -/
@[simp] theorem pullbackFun_restrict (u : ∀ i, ℝ → M i → ℝ) (k : ℕ) :
    (L.restrict φ hφ).pullbackFun u k = L.pullbackFun u (φ k) :=
  rfl

end LocalFlowLimit

end RicciFlow.Geometry.LocalFlowLimitAdapter

end
