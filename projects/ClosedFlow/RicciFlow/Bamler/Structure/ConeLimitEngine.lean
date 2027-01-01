/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitRowAdapter
import RicciFlow.Bamler.Structure.WorkingAssumption
import RicciFlow.Bamler.Structure.Prop173Skeleton
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure

/-! # The shared cone-limit engine: rows and the parabolic static split limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`. Interface agreed in the
coordination log (2026-11-28, 19:35Z and revisions), layers:

* **E1** `SplitStaticRows k A X δ y`: closed unit sources with `k` strong
  splitting coordinates and almost staticity at tolerances `δ i → 0` at scale
  one, a regular kernel slab and one entropy budget. This generalizes
  `NormalizedTwoSplitRows` to `k` coordinates and arbitrary pole times.
* **E2′** `SplitStaticParabolicLimit k X y t q`: along a subsequence, charts of
  a smooth Riemannian four-manifold (the regular part of the limit slice at age
  `τ∞`) into the rows, converging smoothly on compact sets for times in a
  neighbourhood of the selected slices `t i`, with the same time-independent
  limit metric (the regular part is static); convergence of potentials and
  coordinates on the slice; compact-test convergence of the row conjugate
  measures to `(4πτ∞)^{-2} e^{-f∞} dg∞`; convergence of the given points `q i`;
  Ricci flatness; and the local isometric splitting off `ℝ^k` along the limit
  coordinates (Bamler III, proof of `Thm_limit_from_almost_cone`, first part, and
  `Lem_improve_rrm_10`). No conclusion needing `Δ ≥ 3` is included.

The producer statement takes Bamler III's working assumption at `Δ = 2` as a
named hypothesis (it is a corollary of `Prop_eps_reg_codim_2` in the source,
line 5873). The cone layer E3 is stated separately.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## E1: the rows -/

/-- Rows with `k` strong splitting coordinates and almost staticity at scale one,
tolerances tending to zero, a regular kernel slab and one entropy budget. -/
structure SplitStaticRows (k : ℕ) (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (δ : ℕ → ℝ) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) : Prop where
  tolerance_pos : ∀ i, 0 < δ i
  tolerance_tendsto : Tendsto δ atTop (𝓝 0)
  tolerance_le : ∀ i, δ i ≤ 1 / 4
  kernel_start : ∀ i, (X i).kernelStart ≤ splittingStart (X i).time (δ i) 1
  regular : ∀ i, Icc (X i).kernelStart (X i).time ⊆ (X i).domain.regular
  entropy : ∀ i, -A ≤ (X i).entropy
  split : ∀ i, IsStrongSplittingMap (X i).data.S.base.metric (X i).kernel
    (X i).time (δ i) 1 (X i).data.basepoint (y i)
  static : ∀ i, (X i).almostStatic (δ i)

/-- Normalized two-split rows are split static rows with two coordinates. -/
theorem NormalizedTwoSplitRows.toSplitStaticRows {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} (h : NormalizedTwoSplitRows A X δ y) :
    SplitStaticRows 2 A X δ y where
  tolerance_pos := h.tolerance_pos
  tolerance_tendsto := h.tolerance_tendsto
  tolerance_le := h.tolerance_le
  kernel_start i := by rw [h.time_eq i]; exact h.kernel_start i
  regular i := by rw [h.time_eq i]; exact h.regular i
  entropy := h.entropy
  split i := by rw [h.time_eq i]; exact h.split i
  static := h.static

/-- Split static rows have nondegenerate regular kernel slabs. -/
theorem SplitStaticRows.hasRegularKernelSlab {k : ℕ} {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} (h : SplitStaticRows k A X δ y) (i : ℕ) :
    (X i).HasRegularKernelSlab := by
  refine ⟨(h.kernel_start i).trans_lt ?_, h.regular i⟩
  simp only [splittingStart, one_pow, mul_one]
  exact sub_lt_self _ (inv_pos.mpr (h.tolerance_pos i))

/-! ## Coordinate expressions -/

/-- The coordinate expression of a pulled back row metric at time `t + σ`, read
through a chart `c` of the limit: `(σ, z, v, w) ↦ g(t+σ)(dφ v, dφ w)`. -/
def rowMetricCoord {m : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (t : ℝ) (φ : N → M)
    (c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin m))) :
    ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin m) → ℝ :=
  fun q => (g (t + q.1)).inner (φ (c.symm q.2.1))
    (mfderiv (𝓡 m) 𝓘(ℝ, E) (φ ∘ c.symm) q.2.1 q.2.2.1)
    (mfderiv (𝓡 m) 𝓘(ℝ, E) (φ ∘ c.symm) q.2.1 q.2.2.2)

/-- The coordinate expression of the static limit metric, independent of `σ`. -/
def limitMetricCoord {m : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) N] [IsManifold (𝓡 m) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 m) N)
    (c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin m))) :
    ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) ×
      EuclideanSpace ℝ (Fin m) → ℝ :=
  fun q => g.inner (c.symm q.2.1)
    (mfderiv (𝓡 m) (𝓡 m) c.symm q.2.1 q.2.2.1)
    (mfderiv (𝓡 m) (𝓡 m) c.symm q.2.1 q.2.2.2)

/-! ## E2′: the parabolic static split limit -/

/-- The static split limit of rows at slices `t i` (the unpointed core of E2′).
See the module docstring. -/
structure SplitStaticLimit (k : ℕ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (t : ℕ → ℝ) where
  /-- The selected subsequence. -/
  subsequence : ℕ → ℕ
  /-- Order is retained. -/
  strictMono : StrictMono subsequence
  /-- The limit `W∞` of the row entropies. -/
  entropy : ℝ
  /-- The limit is tied to the given rows. -/
  entropy_converges : Tendsto (fun i => (X (subsequence i)).entropy) atTop (𝓝 entropy)
  /-- The limit age of the slices. -/
  age : ℝ
  /-- The age is positive. -/
  age_pos : 0 < age
  /-- The slice ages converge. -/
  age_converges : Tendsto (fun i => (X (subsequence i)).time - t (subsequence i)) atTop
    (𝓝 age)
  /-- The regular part of the limit slice. -/
  Limit : Type u
  [topology : TopologicalSpace Limit]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin 4)) Limit]
  [smooth : IsManifold (𝓡 4) ∞ Limit]
  [t2 : T2Space Limit]
  [sigmaCompact : SigmaCompactSpace Limit]
  /-- The static limit metric. -/
  metric : SmoothRiemannianMetric (𝓡 4) Limit
  /-- The limit potential `f∞` on the slice. -/
  potential : Limit → ℝ
  /-- The limit splitting coordinates. -/
  coordinate : Fin k → Limit → ℝ
  /-- The limit potential is smooth. -/
  potential_smooth : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ potential
  /-- The limit coordinates are smooth. -/
  coordinate_smooth : ∀ a, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (coordinate a)
  /-- The open chart domains. -/
  domain : ℕ → Set Limit
  /-- The chart domains are open. -/
  domain_open : ∀ i, IsOpen (domain i)
  /-- The chart domains exhaust the limit. -/
  exhausts : ∀ K : Set Limit, IsCompact K → ∀ᶠ i in atTop, K ⊆ domain i
  /-- The spatial charts into the rows (time is carried along). -/
  chart : ∀ i, Limit → (X (subsequence i)).data.M
  /-- The charts are smooth on their domains. -/
  chart_smooth : ∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, E) ∞ (chart i) (domain i)
  /-- On its domain each chart is a measurable embedding. -/
  chart_embedding : ∀ i, letI : MeasurableSpace Limit := borel Limit
    MeasurableEmbedding ((domain i).domRestrict (chart i))
  /-- Parabolic smooth convergence: on every compact set of every chart there is
  a time window around the slices on which the pulled back row metrics converge
  smoothly, uniformly in time, to the static limit metric. -/
  metric_converges : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) Limit,
    ∀ K ⊆ c.target, IsCompact K → ∃ η : ℝ, 0 < η ∧ ∀ p : ℕ,
      MapCPConvergenceOn
        (Icc (-η) η ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) p
        (fun i => rowMetricCoord (X (subsequence i)).data.S.base.metric
          (t (subsequence i)) (chart i) c)
        (limitMetricCoord metric c)
  /-- Smooth convergence of the potentials on the slice. -/
  potential_converges : ∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) Limit,
    MapCInfConvergenceOnCompacts c.target
      (fun i z => kernelPotential (X (subsequence i)).data.S.base.metric
        (X (subsequence i)).kernel (t (subsequence i)) (X (subsequence i)).time
        (X (subsequence i)).data.basepoint (chart i (c.symm z)))
      (fun z => potential (c.symm z))
  /-- Smooth convergence of the splitting coordinates on the slice. -/
  coordinate_converges : ∀ a : Fin k, ∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) Limit,
    MapCInfConvergenceOnCompacts c.target
      (fun i z => y (subsequence i) a (t (subsequence i)) (chart i (c.symm z)))
      (fun z => coordinate a (c.symm z))
  /-- Compact-test convergence of the actual row conjugate measures on the slice. -/
  tests : ∀ h : CompactlySupportedContinuousMap Limit ℝ, 0 ≤ h → (∀ x, h x ≤ 1) →
    letI : MeasurableSpace Limit := borel Limit
    Tendsto (fun i => ∫ x, h x ∂(Measure.map Subtype.val
      ((conjugateKernelMeasure (X (subsequence i)).data.S.base.metric
        (X (subsequence i)).kernel (X (subsequence i)).time
        (X (subsequence i)).data.basepoint (t (subsequence i))).comap
          ((domain i).domRestrict (chart i))))) atTop
      (𝓝 (∫ x, h x ∂((riemannianVolumeMeasure (𝓡 4) Limit metric).withDensity
        fun x => ENNReal.ofReal ((4 * Real.pi * age)⁻¹ ^ 2 * Real.exp (-potential x)))))
  /-- The static limit is Ricci flat. -/
  ricci_flat : ∀ x : Limit, metricRicciAt metric x = 0
  /-- Local isometric splitting off `ℝ^k` along the limit coordinates. -/
  local_split : ∀ x : Limit, ∃ V : Set (EuclideanSpace ℝ (Fin (4 - k)) ×
      EuclideanSpace ℝ (Fin k)), IsOpen V ∧
    ∃ ψ : EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k) → Limit,
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4) ∞
        ψ V ∧ InjOn ψ V ∧ IsOpen (ψ '' V) ∧ x ∈ ψ '' V ∧
      (∀ z ∈ V, Function.Injective (mfderiv
        𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4) ψ z)) ∧
      (∀ z ∈ V, ∀ a, coordinate a (ψ z) = z.2 a) ∧
      (∀ z ∈ V, ∀ v w : EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k),
        metric.inner (ψ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4)
              ψ z (0, v.2))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4)
              ψ z (0, w.2)) = inner ℝ v.2 w.2 ∧
        metric.inner (ψ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4)
              ψ z (v.1, 0))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4)
              ψ z (0, w.2)) = 0) ∧
      (∀ z ∈ V, ∀ z' ∈ V, z.1 = z'.1 →
        ∀ v w : EuclideanSpace ℝ (Fin (4 - k)),
        metric.inner (ψ z)
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4)
              ψ z (v, 0))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4)
              ψ z (w, 0)) =
          metric.inner (ψ z')
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4)
              ψ z' (v, 0))
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (4 - k)) × EuclideanSpace ℝ (Fin k)) (𝓡 4)
              ψ z' (w, 0)))

attribute [instance] SplitStaticLimit.topology SplitStaticLimit.charts
  SplitStaticLimit.smooth SplitStaticLimit.t2 SplitStaticLimit.sigmaCompact

/-- E2′: the static split limit together with the limit of given points `q i`
of the slices (Chat A's requirement (a) for `Lem_improve_rrm_10`). -/
structure SplitStaticParabolicLimit (k : ℕ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (t : ℕ → ℝ) (q : ∀ i, (X i).data.M)
    extends SplitStaticLimit k X y t where
  /-- The limit of the given points. -/
  basepoint : Limit
  /-- Lifts of the given points. -/
  lift : ℕ → Limit
  /-- The lifts are chart preimages of the given points on late rows. -/
  lift_spec : ∀ᶠ i in atTop, lift i ∈ domain i ∧ chart i (lift i) = q (subsequence i)
  /-- The lifts converge to the basepoint. -/
  lift_tendsto : Tendsto lift atTop (𝓝 basepoint)

/-- **E2′ producer.** Split static rows, slices of age in `[1, 2]`, and points
on them with a uniform curvature-radius floor and a uniform potential bound have
a parabolic static split limit, given the working assumption at `Δ = 2`. -/
def SplitStaticParabolicLimitStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ),
  SplitStaticRows k A X δ y →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ q : ∀ i, (X i).data.M,
    (∃ ρ : ℝ, 0 < ρ ∧ ∀ i, ENNReal.ofReal ρ ≤ curvatureRadius (X i).data.S (q i) (t i)) →
    (∃ G : ℝ, ∀ i, kernelPotential (X i).data.S.base.metric (X i).kernel (t i) (X i).time
      (X i).data.basepoint (q i) ≤ G) →
    Nonempty (SplitStaticParabolicLimit k X y t q)

end RicciFlow.Bamler.Structure
