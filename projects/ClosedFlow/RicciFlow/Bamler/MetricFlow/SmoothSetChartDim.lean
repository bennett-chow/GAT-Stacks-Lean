/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartExport

/-! # Points of smooth convergence lie on charts of the row dimension

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Lemma 9.23 and
Theorem 9.21 (atlas form). In the setting of Section 9.4, suppose every regular chart with a
point of every row flow `X^k` has dimension `m`. Then every point `x_∞ ∈ R*` below a time of
`I^∞` lies on a regular chart of `X^∞` of dimension `m`.

## Proof

Lemma 9.23 (`lemma923_chart`) gives an atlas member `K` along a subsequence whose limit chart
`K.lim` contains `x_∞`. For large `k`, `K.toCarrier k` is a local diffeomorphism from
`K.lim.Carrier` (nonempty, it contains a preimage of `x_∞`) into the stage chart `K.chart k`,
whose times contain those of `K.lim`. Its
differential at a point is a linear isomorphism `ℝ^{dim K.lim} ≃ ℝ^{dim (K.chart k)}`, so the two
dimensions agree (`finrank`), and the stage chart, a chart of a row flow with a point, has dimension
`m`.

## Main results

* `IsLocalDiffeomorph.dim_eq_of_euclidean`: a local diffeomorphism between manifolds modelled on
  `ℝ^a` and `ℝ^b`, from a nonempty manifold, forces `a = b`.
* `SmoothConvergence.exists_regularChart_dim_eq_of_mem_smoothSet`: the statement above.
-/

open Set Filter Topology
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v

/-- **Dimension equality across a local diffeomorphism**: if `f : M → N` is a `C^∞` local
diffeomorphism between manifolds modelled on `ℝ^a` and `ℝ^b` and `M` is nonempty, then `a = b`.
The differential at a point is a continuous linear equivalence `ℝ^a ≃ ℝ^b`. -/
theorem IsLocalDiffeomorph.dim_eq_of_euclidean {a b : ℕ} {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin a)) M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin b)) N] {f : M → N}
    (hf : IsLocalDiffeomorph (𝓡 a) (𝓡 b) ∞ f) (x : M) : a = b := by
  let e := hf.mfderivToContinuousLinearEquiv (by simp) x
  have h := e.toLinearEquiv.finrank_eq
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin a)) =
    Module.finrank ℝ (EuclideanSpace ℝ (Fin b)) at h
  simpa using h

namespace Bamler.MetricFlow.SmoothConvergence

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **A point of `R*` below a later time lies on a regular chart of the row dimension.** In the
setting of Section 9.4, if every regular chart with a point of every row flow has dimension `m`,
then
every `x_∞ ∈ R*` with a later time of `I^∞` lies on a regular chart of `X^∞` of dimension `m`
(Lemma 9.23 and the injective local diffeomorphisms of the atlas form of Theorem 9.21). -/
theorem exists_regularChart_dim_eq_of_mem_smoothSet {H : ℝ≥0} (hS : Setting P C J H)
    (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
    (hcompat : RegularPartsCompatible P) {m : ℕ}
    (hrow : ∀ (k : ℕ) (c : (P (some k)).flow.RegularChart), c.Carrier × c.times → c.dim = m)
    (xInf : (P none).flow.SpaceTime) (hx : xInf ∈ smoothSet C J hI hIn hcompat)
    (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) :
    ∃ (ψ : (P none).flow.RegularChart) (b : ψ.Carrier) (ht : (xInf.time : ℝ) ∈ ψ.times),
      ψ.toSpaceTime (b, ⟨_, ht⟩) = xInf ∧ ψ.dim = m := by
  obtain ⟨ns, -, K, ⟨⟨b, t⟩, rfl⟩, -⟩ := lemma923_chart hS hI hIn hcompat xInf hx hlt
  obtain ⟨k, hsub, -, hdiff⟩ := K.eventually_embedding.exists
  exact ⟨K.lim, b, t.2, rfl, (hdiff.dim_eq_of_euclidean b).trans
    (hrow (ns k) (K.chart k) (K.toCarrier k b, ⟨t, hsub t.2⟩))⟩

end Bamler.MetricFlow.SmoothConvergence

end
