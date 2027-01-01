/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeLocalChartsProof

/-! # The radial cone charts of Prop 16.1 over one age and age propagation

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`
(lines 5742–5776, `eq_qi_def`) applied in the proof of `Prop_eps_reg_codim_2` with
`k = n - 1`, `Δ = 1` (lines 5915–5935).

The frozen child `CodimTwoConeRadialChartsStatementGen E n` of
`CodimTwoConeLocalChartsProof.lean` asks for **one** further subsequence and **one** link
serving **every** age `a ∈ (1, 2)`. The existing slice API
(`CodimTwoAlmostConeSliceStatement`, `CodimTwoRadialSliceLimitStatement`,
`CodimTwoRegularSliceAtAgeStatement`, `StrongSplittingSliceCompactnessStatement`) works at
one age, with a further subsequence chosen per age; no abstract argument turns per-age
subsequences for uncountably many ages into one subsequence. We therefore isolate the
quantifier swap. The child is closed here (`codimTwoConeRadialChartsGen_of_children`) over:

* `CodimTwoConeRadialChartsAtAgeStatementGen E n` (`Thm_limit_from_almost_cone` at one slice,
  lines 5742–5776): at one age `a₀`, along a further subsequence, cone charts of a finite
  nonempty link with the convergences of the frozen child at that age
  (`CodimTwoConeRadialAgeChartsGen`);
* `CodimTwoConeRadialAgePropagationStatementGen E n` (the limit is static, lines 5915–5935):
  cone charts at one age along a sequence give cone charts with the **same** link at every
  age in `(1, 2)` along the **same** sequence.

Proved here: the assembly, with the age `a₀ = 3/2` and a choice of charts for every age.

## Refutation notes on the frozen child

* Quantifiers: `subseq` and `Link` precede the age; `chart i a b` may depend on `a`. In the
  source the smooth convergence holds on the whole space-time regular part `ℛ` along one
  subsequence (Paper II, Theorems 9.31 and 9.58), the limit is static, and the link has
  `#N = 2 e^{W∞}` at every age, so this is the source's form.
* `radial_converges` uses `Wᵢ = 𝒩(1)` of the row itself; along any subsequence on which
  `Wᵢ → W'` the shrinker identity of the limit forces `W' = W∞`, so `qᵢ ∘ ψᵢ → s²` at every
  age (on a static Gaussian cone `f∞ = W∞ + (s² + |y|²)/(4a)`).
* `exhausts` fixes one compact `K` per age and `ρ`; it can be taken canonical,
  `K = {√ρ/2 ≤ s, s² + |y|² ≤ 8(ρ⁻¹ + Y) + 1}`, since `qᵢ ≥ ρ`, `fᵢ ≤ ρ⁻¹` and `Wᵢ ≥ -Y`.
* No hypothesis `ν^∞_{-a}(𝒮_{-a}) = 0` is present; the cone structure of `{q∞ > 0}` holds on
  every slice of the static limit, so none is needed.

We found no counterexample; the statement is believed true as frozen.

## The gap in the existing API

The existing open nodes are per-age and per-slice-convergence. They miss:
(1) one subsequence for all ages (here: `CodimTwoConeRadialAgePropagationStatementGen`);
(2) a rigidity theorem turning the identities `|∇q∞|² = 4q∞`, `∇²q∞ = 2g - 2Σ dy∞ ⊗ dy∞`,
`∇²y∞ = 0`, `⟨∇y∞_a, ∇y∞_b⟩ = δ_ab` on the *whole* regular slice `ℛ_{-a}` into an isometry
`Link × {s > 0} × ℝ^{n-1} ≅ {q∞ > 0}` with `q∞ = s²`, `y∞ = y`; a `SliceConvergence` target
need not be the whole regular slice, and the dimension-four engine (`SplitConeLimit`) is not
in this frame;
(3) pointwise capture of the controlled row points `coneGoodSet` by chart images of one
compact set (clause (C) of `LimitRowSmoothConvergenceAlongStatement` gives only scalar
curvature convergence, and `CodimTwoRegularSliceAtAgeStatement` only mass capture).
Items (2) and (3) are inside `CodimTwoConeRadialChartsAtAgeStatementGen`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Radial cone charts at one age `a` along `σ`, with link `Link`**: the fields of
`CodimTwoConeRadialChartsGen` at the single age `a`, along the given sequence `σ`. -/
structure CodimTwoConeRadialAgeChartsGen {n : ℕ} {Y : ℝ} (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (σ : ℕ → ℕ) (Link : Type)
    [Fintype Link] (a : ℝ) where
  /-- The maps `ψᵢ ∘ cone` at age `a`. -/
  chart : ∀ i, Link → ConeHalfModel (codimTwoSplitDim n) → (X (σ i)).M
  /-- Eventually smooth and jointly injective near every compact subset of `{s > 0}`. -/
  chart_local : ∀ K : Set (ConeHalfModel (codimTwoSplitDim n)),
    IsCompact K → K ⊆ {z | 0 < z.1} → ∀ᶠ i in atTop,
      ∃ U : Set (ConeHalfModel (codimTwoSplitDim n)), IsOpen U ∧ K ⊆ U ∧
        (∀ b : Link, ContMDiffOn 𝓘(ℝ, ConeHalfModel (codimTwoSplitDim n)) 𝓘(ℝ, E) ∞
          (chart i b) U) ∧
        InjOn (fun w : Link × ConeHalfModel (codimTwoSplitDim n) => chart i w.1 w.2)
          (univ ×ˢ U)
  coordinate_converges : ∀ (b : Link) (j : Fin (codimTwoSplitDim n)),
    MapCInfConvergenceOnCompacts {z | 0 < z.1}
      (fun i z => y (σ i) j ((X (σ i)).T - a) (chart i b z)) (fun z => z.2 j)
  /-- `qᵢ ∘ ψᵢ → s²`. -/
  radial_converges : ∀ b : Link,
    MapCInfConvergenceOnCompacts {z | 0 < z.1}
      (fun i z => (X (σ i)).radial (y (σ i)) ((X (σ i)).T - a) (chart i b z))
      (fun z => z.1 ^ 2)
  metric_converges : ∀ b : Link,
    ∀ K : Set (ConeHalfModel (codimTwoSplitDim n)), IsCompact K → K ⊆ {z | 0 < z.1} →
    ∀ p : ℕ, MapCPConvergenceOn
      (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)) p
      (fun i => coneChartMetricCoord ((X (σ i)).S.base.metric ((X (σ i)).T - a)) (chart i b))
      (coneEuclideanMetricCoord (codimTwoSplitDim n))
  exhausts : ∀ ρ : ℝ, 0 < ρ →
    ∃ K : Set (ConeHalfModel (codimTwoSplitDim n)),
      IsCompact K ∧ K ⊆ {z | 0 < z.1} ∧ ∀ᶠ i in atTop,
        (X (σ i)).coneGoodSet (y (σ i)) ((X (σ i)).T - a) ρ ⊆ ⋃ b, chart i b '' K

/-! ## The children -/

variable (E) in
/-- **Child (radial cone charts at one age; `Thm_limit_from_almost_cone`, lines 5742–5776,
`k = n - 1`, `Δ = 1`, used at lines 5915–5935).** Under the hypotheses of
`CodimTwoConeRadialChartsStatementGen`, along any subsequence `s` and at any age
`a ∈ (1, 2)`, after a further subsequence `ψ` there are radial cone charts at age `a` of a
finite nonempty link.

Why true: at the slice `-a` the source's first assertion gives, after a subsequence, smooth
convergence `fᵢ → f∞`, `yⁱ → y∞`, `Wᵢ → W∞`, `qᵢ → q∞` on the regular slice `ℛ_{-a}` through
the slice `-a` of the maps `ψᵢ` of Paper II, Theorems 9.31 and 9.58, with the identities
`eq_q_infty_idenitities` (`CodimTwoAlmostConeSliceStatement` on that slice convergence) and
`eq_y_infty_identities`. By the cone theorem of line 5776 (`Δ = 1`) `{q∞ > 0} ⊂ ℛ_{-a}` is
isometric to `N × ℝ₊ × ℝ^{n-1}` with `ds² + |dy|²`, `s = √q∞`, `y = y∞`, for a finite link with
`#N = 2 e^{W∞} > 0` (`eq_vol_link`). The charts are `ψᵢ` composed with this isometry; on a
compact `K ⊂ {s > 0}` the image is a compact subset of `ℛ_{-a}`, eventually inside the domain
of `ψᵢ`, where it is a smooth embedding. Controlled row points (`r_Rm ≥ ρ`, `fᵢ ≤ ρ⁻¹`,
`qᵢ ≥ ρ`) subconverge to points of `ℛ_{-a}` with `q∞ ≥ ρ` and `f∞ ≤ ρ⁻¹`, a compact subset of
the cone part, which gives the exhaustion by contradiction. -/
def CodimTwoConeRadialChartsAtAgeStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∀ s : ℕ → ℕ, StrictMono s → ∀ a ∈ Ioo (1 : ℝ) 2,
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (Link : Type) (_ : Fintype Link), Nonempty Link ∧
          Nonempty (CodimTwoConeRadialAgeChartsGen X y (fun i => φ (s (ψ i))) Link a)

variable (E) in
/-- **Child (propagation in age; the limit is static, lines 5915–5935).** Under the
hypotheses of `CodimTwoConeRadialChartsStatementGen`, radial cone charts at one age
`a₀ ∈ (1, 2)` with link `Link` along `φ ∘ s` give radial cone charts with the same link at
every age `a ∈ (1, 2)` along the same sequence `φ ∘ s` (no further subsequence).

Why true: along `φ` the rows converge smoothly on the space-time regular part `ℛ` through
time-preserving maps with `ψᵢ^* ∂_t → ∂_t` (Paper II, Theorems 9.31 and 9.58), and by almost
staticity the limit is static and Ricci flat on `ℛ`, which is invariant under the flow of
`∂_t`. On the chart image of a compact `K ⊂ {s > 0}`, the row region over the time interval
between `Tᵢ - a₀` and `Tᵢ - a` lies eventually in the image of a compact subset of `ℛ`, where
`Ricᵢ`, `Δyⁱ` and `∂_t qᵢ` tend to zero in `C^∞`; hence the same spatial charts satisfy the
coordinate, radial and metric convergences at age `a` (`q∞` and the static potential
`f∞ = W∞ + (s² + |y|²)/(4a)` are compatible with `Wᵢ` at every age). Controlled row points at
time `Tᵢ - a` subconverge to cone points of `ℛ_{-a}`, whose `∂_t`-translates to time `-a₀` are
controlled with a smaller `ρ'` depending on `ρ` and `Y`; so they lie in the chart images of
the compact set given by the exhaustion at `a₀` for `ρ'`, and this holds eventually along the
whole sequence by the usual contradiction argument. The link is the same since the slices of
a static limit are isometric. -/
def CodimTwoConeRadialAgePropagationStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C →
      ∀ s : ℕ → ℕ, StrictMono s → ∀ (Link : Type) [Fintype Link], ∀ a₀ ∈ Ioo (1 : ℝ) 2,
        CodimTwoConeRadialAgeChartsGen X y (fun i => φ (s i)) Link a₀ →
        ∀ a ∈ Ioo (1 : ℝ) 2,
          Nonempty (CodimTwoConeRadialAgeChartsGen X y (fun i => φ (s i)) Link a)

/-! ## The glue -/

/-- **The radial cone charts over one age and age propagation.** -/
theorem codimTwoConeRadialChartsGen_of_children {n : ℕ}
    (hAge : CodimTwoConeRadialChartsAtAgeStatementGen.{u} E n)
    (hProp : CodimTwoConeRadialAgePropagationStatementGen.{u} E n) :
    CodimTwoConeRadialChartsStatementGen.{u} E n := by
  classical
  intro _ hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs
  have ha₀ : (3 / 2 : ℝ) ∈ Ioo (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  obtain ⟨ψ, hψ, Link, hfin, hne, ⟨G₀⟩⟩ :=
    hAge hE Y X y δ htol hδ hsplit hst hss φ R C hRC s hs (3 / 2) ha₀
  have hG : ∀ a ∈ Ioo (1 : ℝ) 2,
      Nonempty (CodimTwoConeRadialAgeChartsGen X y (fun i => φ (s (ψ i))) Link a) :=
    hProp hE Y X y δ htol hδ hsplit hst hss φ R C hRC (s ∘ ψ) (hs.comp hψ) Link (3 / 2) ha₀
      G₀
  let F : ∀ i, ℝ → Link → ConeHalfModel (codimTwoSplitDim n) → (X (φ (s (ψ i)))).M :=
    fun i a b => if h : a ∈ Ioo (1 : ℝ) 2 then (hG a h).some.chart i b
      else fun _ => (X (φ (s (ψ i)))).p
  have hF : ∀ a (h : a ∈ Ioo (1 : ℝ) 2), (fun i b => F i a b) = (hG a h).some.chart := by
    intro a h
    funext i b
    simp only [F, h, ↓reduceDIte]
  refine ⟨{
    subseq := ψ
    strictMono := hψ
    Link := Link
    fintype := hfin
    link_nonempty := hne
    chart := F
    chart_local := fun a ha => ?_
    coordinate_converges := fun a ha => ?_
    radial_converges := fun a ha => ?_
    metric_converges := fun a ha => ?_
    exhausts := fun a ha => ?_ }⟩
  · have h := (hG a ha).some.chart_local
    rw [← hF a ha] at h
    exact h
  · have h := (hG a ha).some.coordinate_converges
    rw [← hF a ha] at h
    exact h
  · have h := (hG a ha).some.radial_converges
    rw [← hF a ha] at h
    exact h
  · have h := (hG a ha).some.metric_converges
    rw [← hF a ha] at h
    exact h
  · have h := (hG a ha).some.exhausts
    rw [← hF a ha] at h
    exact h

end RicciFlow.Bamler.Structure
