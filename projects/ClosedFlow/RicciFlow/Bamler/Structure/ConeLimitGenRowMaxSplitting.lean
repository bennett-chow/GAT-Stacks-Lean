/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenRowMaxSlice
import RicciFlow.Bamler.Structure.ConeLimitRowSliceSplitting

/-! # The splitting child of the dimension-`n` row-maximal slice, over three children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`
(line 5742), first paragraph. The dimension-`n` port of `ConeLimitRowSliceSplitting`
(`rowSliceSplitting_of_children`): `RowSliceSplittingStatementGen'` closed over

1. `RowSliceCoordinateBoundsStatementGen'` (interior estimates for the pulled back
   splitting coordinates);
2. `RowSliceCoordinateLimitIdentitiesStatementGen'` (limit identities: vanishing Hessian,
   orthonormal gradients);
3. `ParallelCoordinatesLocalSplitStatementGen'` (local de Rham splitting of an
   `n`-manifold off `ℝ^k`; setting-free).

Each is the four-dimensional statement with `𝓡 4`, `Fin 4`, `Fin (4 - k)` replaced by
`𝓡 n`, `Fin n`, `Fin (n - k)` and `Module.finrank ℝ E = 4` by `= n`. Draft, Lane C.

Reused by term: `exists_common_smooth_limits_of_bounds_dep` (Arzelà–Ascoli, dimension
free) and `SplitStaticRows.slice_mem_splittingBand`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus.Compactness
open scoped Manifold ContDiff Topology ENNReal BigOperators NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Reindexing a presentation -/

namespace RowSlicePresentationGen
variable {n : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E} {t : ℕ → ℝ}

/-- A presentation restricted along a strictly monotone reindexing `φ`: every field
survives, with subsequence `P.subsequence ∘ φ`, chart domains and charts `· (φ i)`. -/
def reindex (P : RowSlicePresentationGen n X t) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    RowSlicePresentationGen n X t where
  subsequence := P.subsequence ∘ φ
  strictMono := P.strictMono.comp hφ
  entropy := P.entropy
  entropy_converges := P.entropy_converges.comp hφ.tendsto_atTop
  age := P.age
  age_pos := P.age_pos
  age_converges := P.age_converges.comp hφ.tendsto_atTop
  Limit := P.Limit
  metric := P.metric
  potential := P.potential
  potential_smooth := P.potential_smooth
  domain i := P.domain (φ i)
  domain_open i := P.domain_open (φ i)
  exhausts K hK := hφ.tendsto_atTop.eventually (P.exhausts K hK)
  chart i := P.chart (φ i)
  chart_smooth i := P.chart_smooth (φ i)
  chart_embedding i := P.chart_embedding (φ i)
  metric_converges c hc K hKc hK := by
    obtain ⟨η, hη, h⟩ := P.metric_converges c hc K hKc hK
    exact ⟨η, hη, fun p => (h p).comp_subseq hφ⟩
  potential_converges c hc := (P.potential_converges c hc).comp_subseq hφ
  tests h h0 h1 := (P.tests h h0 h1).comp hφ.tendsto_atTop
  covers ρ hρ G := by
    obtain ⟨K, hK, hev⟩ := P.covers ρ hρ G
    exact ⟨K, hK, hφ.tendsto_atTop.eventually hev⟩

end RowSlicePresentationGen

/-! ## The three children -/

/-- The pulled back row splitting coordinate `y_i(t_i)` read in a chart `c` of a
presentation: `z ↦ y_i(t_i, φ_i(c⁻¹ z))`. -/
def rowSliceCoordinateSeqGen {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E} {t : ℕ → ℝ}
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (P : RowSlicePresentationGen n X t)
    (c : OpenPartialHomeomorph P.Limit (EuclideanSpace ℝ (Fin n))) (a : Fin k) (i : ℕ)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  y (P.subsequence i) a (t (P.subsequence i)) (P.chart i (c.symm z))

/-- **Child 1 (coordinate estimates, Lane A core).** On every open set `U` with compact
closure in the target of a chart of a presentation, the pulled back splitting coordinates
at the slices have eventual uniform bounds for every derivative on every compact subset
(their eventual smoothness is `rowSliceCoordinateSeqGen_eventually_contDiffOn`). (The
slices lie in the splitting band, where each `y_a` solves the heat equation; the Gram
bound and the conjugate Poincaré inequality bound `∫∫ |∇y|² dν` and `∫∫ y² dν`;
the chart metrics converge, giving a curvature radius floor; the conjugate
densities have a positive limit at the slices, giving a local density floor on a short
backward window; interior parabolic estimates bound every derivative.) -/
def RowSliceCoordinateBoundsStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n → 0 < n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, (X i).time = 0) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (P : RowSlicePresentationGen n X t)
    (c : OpenPartialHomeomorph P.Limit (EuclideanSpace ℝ (Fin n))),
    c ∈ atlas (EuclideanSpace ℝ (Fin n)) P.Limit →
  ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U → IsCompact (closure U) →
    closure U ⊆ c.target →
  ∀ a : Fin k, ∀ Q, IsCompact Q → Q ⊆ U → ∀ m, ∃ C : ℝ, ∀ᶠ j in atTop,
    ∀ x ∈ Q, ‖iteratedFDeriv ℝ m (rowSliceCoordinateSeqGen y P c a j) x‖ ≤ C

/-- **Child 2 (limit identities).** Any smooth `C^∞` limit of the splitting coordinates
along a presentation of the slices has vanishing Hessian and orthonormal gradients. (The
integrated Gram defects of `IsStrongSplittingMap` tend to zero; by parabolic smooth
convergence on a time window and the positive limit density they vanish in the limit, so
`⟨∇yₐ, ∇y_b⟩ = δ_ab` on the window; the limit coordinates solve the heat equation of the
static Ricci flat limit, and Bochner's formula
`(∂_σ - Δ)|∇y|² = -2|∇²y|²` gives `∇²y = 0`.) -/
def RowSliceCoordinateLimitIdentitiesStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n → 0 < n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, (X i).time = 0) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (P : RowSlicePresentationGen n X t) (coordinate : Fin k → P.Limit → ℝ),
    (∀ a, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (coordinate a)) →
    (∀ a : Fin k, ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) P.Limit,
      MapCInfConvergenceOnCompacts c.target
        (fun i z => y (P.subsequence i) a (t (P.subsequence i)) (P.chart i (c.symm z)))
        (fun z => coordinate a (c.symm z))) →
    ∀ x : P.Limit, ∀ a b : Fin k,
      hessTensorAt P.metric (coordinate a) x = 0 ∧
      P.metric.inner x (gradientFun P.metric (coordinate a) x)
        (gradientFun P.metric (coordinate b) x) = if a = b then 1 else 0

/-- **Child 3 (local de Rham splitting, setting-free).** Smooth functions with vanishing
Hessian and orthonormal gradients on a Riemannian `n`-manifold split it locally and
isometrically off `ℝ^k` along them. (The gradients are parallel, hence commuting Killing
fields; near `x` the level set through `x` is a `(n - k)`-dimensional submanifold, and
`ψ(u, s) = Φ_{s - y(x)}(θ(u))`, with `θ` a chart of the level set and `Φ` the joint flow,
is the required product chart. For `k > n` the hypotheses fail at every point.) -/
def ParallelCoordinatesLocalSplitStatementGen' (n k : ℕ) : Prop :=
  ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric (𝓡 n) N) (coordinate : Fin k → N → ℝ),
    (∀ a, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (coordinate a)) →
    (∀ x : N, ∀ a b : Fin k, hessTensorAt g (coordinate a) x = 0 ∧
      g.inner x (gradientFun g (coordinate a) x) (gradientFun g (coordinate b) x) =
        if a = b then 1 else 0) →
  ∀ x : N, ∃ V : Set (EuclideanSpace ℝ (Fin (n - k)) ×
      EuclideanSpace ℝ (Fin k)), IsOpen V ∧
    ∃ ψ : EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k) → N,
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n) ∞
        ψ V ∧ InjOn ψ V ∧ IsOpen (ψ '' V) ∧ x ∈ ψ '' V ∧
      (∀ z ∈ V, Function.Injective (mfderiv
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n) ψ z)) ∧
      (∀ z ∈ V, ∀ a, coordinate a (ψ z) = z.2 a) ∧
      (∀ z ∈ V, ∀ v w : EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k),
        g.inner (ψ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z (0, v.2))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z (0, w.2)) = inner ℝ v.2 w.2 ∧
        g.inner (ψ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z (v.1, 0))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z (0, w.2)) = 0) ∧
      (∀ z ∈ V, ∀ z' ∈ V, z.1 = z'.1 →
        ∀ v w : EuclideanSpace ℝ (Fin (n - k)),
        g.inner (ψ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z (v, 0))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z (w, 0)) =
          g.inner (ψ z')
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z' (v, 0))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 n)
              ψ z' (w, 0)))

/-! ## Eventual smoothness of the pulled back coordinates -/

/-- On an open set with compact closure in a chart target, the pulled back splitting
coordinates at the slices are eventually smooth. -/
theorem rowSliceCoordinateSeqGen_eventually_contDiffOn {n k : ℕ} {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (hrows : SplitStaticRows k A X δ y)
    {t : ℕ → ℝ} (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2)
    (P : RowSlicePresentationGen n X t)
    {c : OpenPartialHomeomorph P.Limit (EuclideanSpace ℝ (Fin n))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin n)) P.Limit)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hUc : IsCompact (closure U))
    (hUt : closure U ⊆ c.target) (a : Fin k) :
    ∀ᶠ j in atTop, ContDiffOn ℝ ∞ (rowSliceCoordinateSeqGen y P c a j) U := by
  have hK : IsCompact (c.symm '' closure U) :=
    hUc.image_of_continuousOn (c.continuousOn_symm.mono hUt)
  filter_upwards [P.exhausts _ hK] with j hn
  have hy : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y (P.subsequence j) a (t (P.subsequence j))) :=
    splitting_component_contMDiff ((hrows.split _).smooth a)
      (hrows.slice_mem_splittingBand hage _)
  have hcs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hcomp : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (rowSliceCoordinateSeqGen y P c a j) U :=
    hy.comp_contMDiffOn ((P.chart_smooth j).comp (hcs.mono (subset_closure.trans hUt))
      (fun z hz => hn ⟨z, subset_closure hz, rfl⟩))
  exact hcomp.contDiffOn

/-! ## Convergent coordinates on a further subsequence -/

/-- **Extraction.** Given the coordinate estimates, some reindexing of a presentation
carries smooth limit coordinates of the splitting maps, converging in `C^∞` in every
chart of the atlas. -/
theorem exists_reindex_coordinate_limits_gen {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {t : ℕ → ℝ} (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (P : RowSlicePresentationGen n X t)
    (hbd : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) P.Limit,
      ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U → IsCompact (closure U) →
        closure U ⊆ c.target →
      ∀ a : Fin k, EventuallySmoothBoundedOn U (rowSliceCoordinateSeqGen y P c a)) :
    ∃ φ : ℕ → ℕ, ∃ hφ : StrictMono φ, ∃ coordinate : Fin k → P.Limit → ℝ,
      (∀ a, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (coordinate a)) ∧
      ∀ a : Fin k, ∀ c ∈ atlas (EuclideanSpace ℝ (Fin n)) (P.reindex φ hφ).Limit,
        MapCInfConvergenceOnCompacts c.target
          (fun i z => y ((P.reindex φ hφ).subsequence i) a
            (t ((P.reindex φ hφ).subsequence i)) ((P.reindex φ hφ).chart i (c.symm z)))
          (fun z => coordinate a (c.symm z)) := by
  classical
  let H := EuclideanSpace ℝ (Fin n)
  have : SecondCountableTopology P.Limit :=
    ChartedSpace.secondCountable_of_sigmaCompact H P.Limit
  let ch : P.Limit → OpenPartialHomeomorph P.Limit H := fun x => chartAt H x
  have hrad : ∀ x : P.Limit, ∃ r : ℝ, 0 < r ∧ closedBall (ch x x) r ⊆ (ch x).target := by
    intro x
    obtain ⟨ε, hε, hεt⟩ :=
      Metric.isOpen_iff.mp (ch x).open_target _ (mem_chart_target H x)
    exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hεt⟩
  choose r hr hrt using hrad
  let U : P.Limit → Set H := fun x => ball (ch x x) (r x)
  let O : P.Limit → Set P.Limit := fun x => (ch x).source ∩ ch x ⁻¹' U x
  have hO (x : P.Limit) : IsOpen (O x) :=
    (ch x).continuousOn.isOpen_inter_preimage (ch x).open_source isOpen_ball
  have hxO (x : P.Limit) : x ∈ O x := ⟨mem_chart_source H x, mem_ball_self (hr x)⟩
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable O hO
  have hcov (x : P.Limit) : ∃ j ∈ T, x ∈ O j := by
    have hx : x ∈ ⋃ i, O i := mem_iUnion.mpr ⟨x, hxO x⟩
    rw [← hTU] at hx
    simpa only [mem_iUnion, exists_prop] using hx
  have : Countable T := hTc.to_subtype
  have hUc (x : P.Limit) : closure (U x) = closedBall (ch x x) (r x) :=
    closure_ball _ (hr x).ne'
  let F : T × Fin k → ℕ → H → ℝ := fun p => rowSliceCoordinateSeqGen y P (ch p.1) p.2
  have hFb (p : T × Fin k) : EventuallySmoothBoundedOn (U p.1) (F p) :=
    hbd (ch p.1) (chart_mem_atlas H _) (U p.1) isOpen_ball
      (by rw [hUc]; exact isCompact_closedBall _ _) (by rw [hUc]; exact hrt _) p.2
  obtain ⟨φ, hφ, g, hg⟩ := exists_common_smooth_limits_of_bounds_dep
    (W := fun p : T × Fin k => U p.1) (fun _ => isOpen_ball) F
    (fun p => (hFb p).1) (fun p => (hFb p).2)
  let Ys : Fin k → ℕ → P.Limit → ℝ := fun a n x =>
    y (P.subsequence (φ n)) a (t (P.subsequence (φ n))) (P.chart (φ n) x)
  let coordinate : Fin k → P.Limit → ℝ := fun a x => limUnder atTop (fun n => Ys a n x)
  have hid (j : T) (a : Fin k) (z : H) (hz : z ∈ U j) :
      coordinate a ((ch j).symm z) = g (j, a) z :=
    (tendsto_of_mapCInfConvergenceOnCompacts (hg (j, a)).2 hz).limUnder_eq
  have hgsm (j : T) (a : Fin k) :
      ContDiffOn ℝ ∞ (fun z => coordinate a ((ch j).symm z)) (U j) :=
    (hg (j, a)).1.congr (fun z hz => hid j a z hz)
  have hconvj (j : T) (a : Fin k) : MapCInfConvergenceOnCompacts (U j)
      (fun n z => Ys a n ((ch j).symm z)) (fun z => coordinate a ((ch j).symm z)) :=
    mapCInfConvergenceOnCompacts_congr_limit isOpen_ball (hg (j, a)).2
      (fun z hz => hid j a z hz)
  have hfsm (j : T) (a : Fin k) : ∀ᶠ n in atTop,
      ContDiffOn ℝ ∞ (fun z => Ys a n ((ch j).symm z)) (U j) :=
    hφ.tendsto_atTop.eventually (hFb (j, a)).1
  have hsm (a : Fin k) : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (coordinate a) := by
    intro x
    obtain ⟨j, hj, hxj⟩ := hcov x
    have hev : coordinate a =ᶠ[𝓝 x]
        fun x' => (fun z => coordinate a ((ch j).symm z)) (ch j x') := by
      filter_upwards [(hO j).mem_nhds hxj] with x' hx'
      simp only [(ch j).left_inv hx'.1]
    have h1 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (ch j) x :=
      (contMDiffOn_chart (x := j)).contMDiffAt
        ((ch j).open_source.mem_nhds hxj.1)
    have h2 : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun z => coordinate a ((ch j).symm z))
        (ch j x) :=
      ((hgsm ⟨j, hj⟩ a).contDiffAt (isOpen_ball.mem_nhds hxj.2)).contMDiffAt
    exact (h2.comp x h1).congr_of_eventuallyEq hev
  refine ⟨φ, hφ, coordinate, hsm, fun a c hc => ?_⟩
  have h := RicciFlow.Geometry.Manifold.mapCInfConvergenceOnCompacts_in_smooth_coordinates
    (I := 𝓡 n) univ
    (fun j : T => ch j) (fun j => U j)
    (fun j => contMDiffOn_chart (x := j.1)) (fun _ => isOpen_ball)
    (fun x _ => by
      obtain ⟨j, hj, hxj⟩ := hcov x
      exact ⟨⟨j, hj⟩, hxj⟩)
    (Ys a) (coordinate a) (fun j => hfsm j a) (fun j => hgsm j a) (fun j => hconvj j a)
    c (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc))
  rw [preimage_univ, inter_univ] at h
  exact h

/-! ## Assembly -/

/-- **The splitting child closed over its three children.** -/
theorem rowSliceSplittingGen_of_children {n k : ℕ}
    (hbd : RowSliceCoordinateBoundsStatementGen'.{u} E n k)
    (hid : RowSliceCoordinateLimitIdentitiesStatementGen'.{u} E n k)
    (hsplit : ParallelCoordinatesLocalSplitStatementGen'.{u} n k) :
    RowSliceSplittingStatementGen'.{u} E n k := by
  intro hdim hn A X δ y hrows htime t hage P₀
  obtain ⟨φ, hφ, coordinate, hsm, hconv⟩ := exists_reindex_coordinate_limits_gen y P₀
    (fun c hc U _ hUc hUt a => ⟨rowSliceCoordinateSeqGen_eventually_contDiffOn hrows hage P₀
      hc hUc hUt a, hbd hdim hn A X δ y hrows htime t hage P₀ c hc U ‹_› hUc hUt a⟩)
  let P := P₀.reindex φ hφ
  have hI := hid hdim hn A X δ y hrows htime t hage P coordinate hsm hconv
  exact ⟨P, coordinate, hsm, hconv, hsplit P.Limit P.metric coordinate hsm hI⟩

end RicciFlow.Bamler.Structure
