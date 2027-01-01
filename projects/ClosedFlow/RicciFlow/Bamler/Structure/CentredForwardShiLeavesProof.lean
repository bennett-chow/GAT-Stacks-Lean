/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredForwardInteriorShiProof
import RicciFlow.Bamler.Structure.ClosedPastThreeSplitRegularityNoExtension
import RicciFlow.Analysis.Heat.HamiltonChartNoInjective
import RicciFlow.Analysis.Heat.ChartCurvDerivJetBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.IteratedCovariantDerivativeBridge

/-! # The two leaves of the centred forward interior Shi bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, TeX line 7147; the two children
`CentredForwardShiInputStatement` (child A) and `CentredForwardCoordinateShiStatement`
(child B) of `CentredForwardInteriorShiProof.lean`.

Both children combine a *past* ingredient, which only uses the past `C^q` convergence of the
coordinate metrics, with the *forward* hypotheses. The past ingredients are isolated as
smaller children, stated under the chart and past convergence hypotheses only:

* `CentredPastCurvDerivBoundStatement`: every `|∇^m Rm|` is eventually uniformly bounded at
  the chart images of each compact set of the limit, on a past window `[sᵢ - η, sᵢ]`;
* `CentredPastChartBallStatement`: uniform past row balls about chart images of a compact
  set lie in the chart image of a larger compact set;
* `CentredTwoSidedCoordinateShiStatement`: Hamilton's coordinate lemma on a window
  `[sᵢ - θ, sᵢ + θ]` around the convergence time, with curvature derivative bounds on both
  sides.

Proved here:

* `centredForwardShiInput_of_children`: child A from the past curvature bound (order `0`)
  and the past ball capture; the forward part of the curvature bound is the hypothesis;
* `centredForwardCoordinateShi_of_children`: child B from the past curvature derivative
  bound and the two-sided coordinate lemma;
* `centredForwardInteriorShi_of_leaves`: the consumer `CentredForwardInteriorShiStatement`
  over these three children.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The past children -/

/-- **Past curvature derivative bounds at chart images.** Under the chart and past
convergence hypotheses of `CentredForwardInteriorShiStatement` (no forward hypothesis), for
each compact `K` of the limit there is `η > 0` such that every `|∇^m Rm|` is eventually
uniformly bounded at the points `chart i x`, `x ∈ K`, at the times `sᵢ + t`, `t ∈ [-η, 0]`.

*Why true.* Cover `K` by finitely many compacta `K_j ⊆ c_j.target` of atlas charts and take
`η` at most the past convergence windows. Put `Φᵢ = chart i ∘ c_j.symm` and
`G_i(t) = Φᵢ^* g_i(sᵢ + t)`, whose coefficients are `rowMetricCoord … (t, ·, ·, ·)`. By the
past `C^{m+2}` convergence on `[-η, 0] × K_j × B̄ × B̄`, eventually every `∂^{≤ m+2} G_i(t)`
is uniformly bounded and `G_i(t) ≥ λ` (the limit coefficients are positive definite on the
compact `K_j`). Then `dΦᵢ` is injective, so `Φᵢ` is a local diffeomorphism near `K_j`
(`dim = 4` on both sides), `|∇^m Rm|(g_i)(Φᵢ z) = |∇^m Rm|(G_i)(z)`, and the coordinate
components of `∇^m Rm(G)` are universal polynomials in `G⁻¹` and `∂^{≤ m+2} G`. Source:
Bamler III, TeX line 7147 (smooth past convergence); Hamilton, Amer. J. Math. 117 (1995),
§2. Smaller than its consumers: it involves only the past window and no forward data. -/
def CentredPastCurvDerivBoundStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (s : ℕ → ℝ) (Limit : Type u)
    [TopologicalSpace Limit] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Limit]
    [IsManifold (𝓡 4) ∞ Limit] [T2Space Limit] [SigmaCompactSpace Limit]
    (metric : SmoothRiemannianMetric (𝓡 4) Limit) (domain : ℕ → Set Limit)
    (chart : ∀ i, Limit → (X i).data.M),
  (∀ i, Icc (s i - 1) (s i + 1) ⊆ (X i).domain.regular) →
  (∀ i, IsOpen (domain i)) →
  (∀ K : Set Limit, IsCompact K → ∀ᶠ i in atTop, K ⊆ domain i) →
  (∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, E) ∞ (chart i) (domain i)) →
  (∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) Limit, ∀ K ⊆ c.target, IsCompact K →
    ∃ η : ℝ, 0 < η ∧ ∀ q : ℕ,
      MapCPConvergenceOn
        (Icc (-η) 0 ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) q
        (fun i => rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c)
        (limitMetricCoord metric c)) →
  ∀ K : Set Limit, IsCompact K → ∃ η : ℝ, 0 < η ∧ ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop,
    ∀ x ∈ K, ∀ t ∈ Icc (-η) 0,
      Real.sqrt (nablaKRm04NormSqIntrinsic (I := 𝓘(ℝ, E)) (X i).data.S m (s i + t)
        (chart i x)) ≤ C

/-- **Past ball capture.** Under the chart and past convergence hypotheses, for each
compact `K` of the limit there are a compact `K''` and `η₀ > 0` such that for every
`η ∈ (0, η₀]` there is `ρ > 0` with: eventually, every point of the closed
time-`(sᵢ - η)` row ball of radius `ρ` about `chart i x`, `x ∈ K`, is `chart i z` for some
`z ∈ K''`.

*Why true.* Cover `K` by finitely many closed coordinate balls `c_j.symm B̄(z_j, r_j)` with
`B̄(z_j, 3 r_j) ⊆ c_j.target`, let `K''` be the union of the `c_j.symm B̄(z_j, 2 r_j)` and
`η₀` the minimum of the past convergence windows of the `B̄(z_j, 3 r_j)`. By the `C⁰`
convergence at `σ = -η`, eventually `Φᵢ = chart i ∘ c_j.symm` satisfies
`Φᵢ^* g_i(sᵢ - η) ≥ λ |·|²` on `B̄(z_j, 3 r_j)` with `λ > 0` uniform, so `Φᵢ` is a local
diffeomorphism there (`dim = 4`). A curve of `g_i(sᵢ - η)`-length `< 2ρ` from `Φᵢ z`,
`|z - z_j| ≤ r_j`, lifts through `Φᵢ` (the maximal lift is `λ^{-1/2}`-Lipschitz for the
arclength parameter, so it stays in `B̄(z, r_j)` when `2ρ < √λ r_j`, has a limit at the end
of its interval, and extends past it by the local inverse there). Its endpoint is the
required `z`. Injectivity of `chart i` is not needed. Source: Bamler III, TeX line 7147; the
standard ball capture in Hamilton, Amer. J. Math. 117 (1995), §2. Smaller than child A: no
curvature enters. -/
def CentredPastChartBallStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (s : ℕ → ℝ) (Limit : Type u)
    [TopologicalSpace Limit] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Limit]
    [IsManifold (𝓡 4) ∞ Limit] [T2Space Limit] [SigmaCompactSpace Limit]
    (metric : SmoothRiemannianMetric (𝓡 4) Limit) (domain : ℕ → Set Limit)
    (chart : ∀ i, Limit → (X i).data.M),
  (∀ i, Icc (s i - 1) (s i + 1) ⊆ (X i).domain.regular) →
  (∀ i, IsOpen (domain i)) →
  (∀ K : Set Limit, IsCompact K → ∀ᶠ i in atTop, K ⊆ domain i) →
  (∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, E) ∞ (chart i) (domain i)) →
  (∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) Limit, ∀ K ⊆ c.target, IsCompact K →
    ∃ η : ℝ, 0 < η ∧ ∀ q : ℕ,
      MapCPConvergenceOn
        (Icc (-η) 0 ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) q
        (fun i => rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c)
        (limitMetricCoord metric c)) →
  ∀ K : Set Limit, IsCompact K → ∃ K'' : Set Limit, IsCompact K'' ∧
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioc (0 : ℝ) η₀, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ i in atTop, ∀ x ∈ K,
      ∀ y : (X i).data.M,
        riemannianEDistOf (I := 𝓘(ℝ, E)) ((X i).data.S.base.metric (s i - η)) (chart i x) y ≤
            ENNReal.ofReal ρ →
          ∃ z ∈ K'', chart i z = y

/-- **Hamilton's coordinate lemma around the convergence time.** As
`CentredForwardCoordinateShiStatement`, but with the curvature derivative bounds assumed on a
two-sided window `[sᵢ - θ, sᵢ + θ]` around the time `sᵢ` of the past convergence.

*Why true.* This is Hamilton's lemma (Amer. J. Math. 117 (1995), Lemma 2.4) for
`Φᵢ = chart i ∘ c.symm` on an open `U ⊇ K` with compact closure in `c.target`, window
`ρ² = θ` and base time `sᵢ`, i.e. `HamiltonChartMetricDerivativeStatement`, proved in this
project (`hamiltonChartMetricDerivative_of_tensor`, `hamiltonChartMetricTensor_of_growth`,
`chartRicciDerivativeGrowth`). Its inputs: the `σ = 0` slice of the past `C^q` convergence,
`|Rm|` and `|∇^m Rm|` bounds on the window (the hypothesis), the Ricci flow on
`[sᵢ - 1, sᵢ + 1]`, and smoothness of `chart i ∘ c.symm` near `closure U`. That statement
also lists `InjOn Φᵢ (closure U)`, which is not available here (the charts need not be
injective) but is not used in its proof, which is pointwise in `z`
(`hamiltonChartSpatial_of_growth` uses only injectivity of `dΦᵢ`). Strictly smaller than
child B: the backward half of the curvature hypothesis is an extra input. -/
def CentredTwoSidedCoordinateShiStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (s : ℕ → ℝ) (Limit : Type u)
    [TopologicalSpace Limit] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Limit]
    [IsManifold (𝓡 4) ∞ Limit] [T2Space Limit] [SigmaCompactSpace Limit]
    (metric : SmoothRiemannianMetric (𝓡 4) Limit) (domain : ℕ → Set Limit)
    (chart : ∀ i, Limit → (X i).data.M),
  (∀ i, Icc (s i - 1) (s i + 1) ⊆ (X i).domain.regular) →
  (∀ i, IsOpen (domain i)) →
  (∀ K : Set Limit, IsCompact K → ∀ᶠ i in atTop, K ⊆ domain i) →
  (∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, E) ∞ (chart i) (domain i)) →
  (∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) Limit, ∀ K ⊆ c.target, IsCompact K →
    ∃ η : ℝ, 0 < η ∧ ∀ q : ℕ,
      MapCPConvergenceOn
        (Icc (-η) 0 ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) q
        (fun i => rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c)
        (limitMetricCoord metric c)) →
  (∀ K : Set Limit, IsCompact K → ∃ θ : ℝ, 0 < θ ∧ ∀ m : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop,
    ∀ x ∈ K, ∀ t ∈ Icc (-θ) θ,
      Real.sqrt (nablaKRm04NormSqIntrinsic (I := 𝓘(ℝ, E)) (X i).data.S m (s i + t)
        (chart i x)) ≤ C) →
  ∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) Limit, ∀ K ⊆ c.target, IsCompact K →
    ∃ θ : ℝ, 0 < θ ∧ ∀ q : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop,
      ∀ v ∈ Icc 0 θ ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)),
        ‖iteratedFDeriv ℝ q (rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c) v‖ ≤
          C

/-! ## Child A -/

/-- **Child A** (`CentredForwardShiInputStatement`) from the past curvature bound at order
`0` and the past ball capture. Given `K`, the capture gives `K''` and `η₀`; on `K''` the past
bound holds on `[sᵢ - η₁, sᵢ]` and the forward hypothesis on `[sᵢ, sᵢ + 1/2]`. With
`η = min (min η₀ η₁) (1/2)` and `ρ` from the capture at `η`, a point `y` of the ball is
`chart i z`, `z ∈ K''`, and `|Rm|(y)` is bounded by one of the two bounds. -/
theorem centredForwardShiInput_of_children
    (hD : CentredPastCurvDerivBoundStatement.{u} E)
    (hball : CentredPastChartBallStatement.{u} E) :
    CentredForwardShiInputStatement.{u} E := by
  intro hdim X s Limit _ _ _ _ _ metric domain chart hreg hopen hexh hsm hpast hCurv K hK
  obtain ⟨K'', hK'', η₀, hη₀, hcap⟩ :=
    hball hdim X s Limit metric domain chart hreg hopen hexh hsm hpast K hK
  obtain ⟨η₁, hη₁, hpastD⟩ :=
    hD hdim X s Limit metric domain chart hreg hopen hexh hsm hpast K'' hK''
  obtain ⟨C₁, hC₁⟩ := hpastD 0
  obtain ⟨C₂, hC₂⟩ := hCurv K'' hK''
  set η : ℝ := min (min η₀ η₁) (1 / 2)
  have hη : 0 < η := lt_min (lt_min hη₀ hη₁) (by norm_num)
  have hηη₀ : η ≤ η₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hηη₁ : η ≤ η₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hη2 : η ≤ 1 / 2 := min_le_right _ _
  obtain ⟨ρ, hρ, hcapη⟩ := hcap η ⟨hη, hηη₀⟩
  refine ⟨η, ρ, max (max C₁ C₂) 0 + 1, hη, hη2, hρ, ?_, ?_⟩
  · linarith [le_max_right (max C₁ C₂) 0]
  filter_upwards [hcapη, hC₁, hC₂] with i hci hC₁i hC₂i
  intro x hx σ hσ y hy
  obtain ⟨z, hz, rfl⟩ := hci x hx y hy
  rcases le_or_gt σ (s i) with hσs | hσs
  · have h := hC₁i z hz (σ - s i) ⟨by linarith [hσ.1], by linarith⟩
    have hnn : 0 ≤ RicciFlow.Pseudolocality.curvatureNorm
        ((X i).data.S.base.metric σ) (chart i z) := Real.sqrt_nonneg _
    rw [show s i + (σ - s i) = σ by ring,
      ← RicciFlow.Pseudolocality.curvatureNorm_sq_solution, Real.sqrt_sq hnn] at h
    linarith [le_max_left C₁ C₂, le_max_left (max C₁ C₂) 0]
  · have h := hC₂i z hz (σ - s i) ⟨by linarith, by linarith [hσ.2]⟩
    rw [show s i + (σ - s i) = σ by ring] at h
    linarith [le_max_right C₁ C₂, le_max_left (max C₁ C₂) 0]

/-! ## Child B -/

/-- **Child B** (`CentredForwardCoordinateShiStatement`) from the past curvature derivative
bound and the two-sided coordinate lemma: on a compact `K` the forward bounds on `[0, θ]` and
the past bounds on `[-η, 0]` give two-sided bounds on `[-min θ η, min θ η]`. -/
theorem centredForwardCoordinateShi_of_children
    (hD : CentredPastCurvDerivBoundStatement.{u} E)
    (hT : CentredTwoSidedCoordinateShiStatement.{u} E) :
    CentredForwardCoordinateShiStatement.{u} E := by
  intro hdim X s Limit _ _ _ _ _ metric domain chart hreg hopen hexh hsm hpast hF
  refine hT hdim X s Limit metric domain chart hreg hopen hexh hsm hpast ?_
  intro K hK
  obtain ⟨θ, hθ, hFK⟩ := hF K hK
  obtain ⟨η, hη, hDK⟩ := hD hdim X s Limit metric domain chart hreg hopen hexh hsm hpast K hK
  refine ⟨min θ η, lt_min hθ hη, fun m => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hFK m
  obtain ⟨C₂, hC₂⟩ := hDK m
  refine ⟨max C₁ C₂, ?_⟩
  filter_upwards [hC₁, hC₂] with i h₁ h₂
  intro x hx t ht
  rcases le_or_gt 0 t with h0 | h0
  · exact (h₁ x hx t ⟨h0, ht.2.trans (min_le_left _ _)⟩).trans (le_max_left _ _)
  · exact (h₂ x hx t ⟨(neg_le_neg (min_le_right θ η)).trans ht.1, h0.le⟩).trans
      (le_max_right _ _)

/-! ## Smoothness of the coordinate expressions -/

open DifferentialGeometry.Geometry in
/-- The coordinate expression of a row metric is smooth at `(σ, z, v, w)` when `|σ| < 1`
and `φ ∘ c.symm` is smooth at `z`. -/
theorem ClosedUnitRicciSource.rowMetricCoord_contDiffAt (X : ClosedUnitRicciSource.{u} E)
    {s : ℝ} (hreg : Icc (s - 1) (s + 1) ⊆ X.domain.regular) {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N] (φ : N → X.data.M)
    (c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 4)))
    {y : ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hy : y.1 ∈ Ioo (-1 : ℝ) 1)
    (hΦ : ContMDiffAt (𝓡 4) 𝓘(ℝ, E) ∞ (φ ∘ c.symm) y.2.1) :
    ContDiffAt ℝ ∞ (rowMetricCoord X.data.S.base.metric s φ c) y := by
  have hflow := isRicciFlowOn_of_isOpen_subset_regular X.data.isSolution
    (isOpen_Ioo (a := s - 1) (b := s + 1)) (Ioo_subset_Icc_self.trans hreg)
  have hJ : Ioo (s - 1) (s + 1) ×ˢ (univ : Set X.data.M) ∈
      𝓝 (s + y.1, (φ ∘ c.symm) y.2.1) :=
    prod_mem_nhds (Ioo_mem_nhds (by linarith [hy.1]) (by linarith [hy.2])) univ_mem
  have hH := chartMetricTensorFamily_contDiffAt X.data.S.base.metric s (φ ∘ c.symm)
    (y.1, y.2.1) (hflow.metric_local_extension.contMDiffOn.contMDiffAt hJ) hΦ
  have hpr : ContDiffAt ℝ ∞ (fun y : ℝ × EuclideanSpace ℝ (Fin 4) ×
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) => (y.1, y.2.1)) y :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffAt
  have hR := ((hH.comp y hpr).clm_apply
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffAt).clm_apply
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  exact hR

/-! ## The two-sided coordinate lemma -/

open DifferentialGeometry.Geometry RicciFlow.Analysis.Heat.HamiltonChart in
/-- **The two-sided coordinate lemma, proved** from Hamilton's lemma without injectivity
(`hamiltonChartMetricDerivativeNoInj`) applied to `Φᵢ = chart i ∘ c.symm` on
`U₁ = thickening (δ/3) K`, with `ρ² = min θ (1/2)` and base time `sᵢ`. The `σ = 0` slice
of the past convergence is read through `inr` (`chartMetric_norm_iteratedFDeriv_comp_clm_le`)
on the open box over `U₂ = thickening (2δ/3) K ⊇ closure U₁`. -/
theorem centredTwoSidedCoordinateShi : CentredTwoSidedCoordinateShiStatement.{u} E := by
  intro hdim X s Limit _ _ _ _ _ metric domain chart hreg hopen hexh hsm hpast hT c hc K hKc
    hK
  -- coordinate neighbourhoods `K ⊆ U₁ ⊆ closure U₁ ⊆ U₂ ⊆ closure U₂ ⊆ c.target`
  obtain ⟨δ, hδ, hδt⟩ := hK.exists_cthickening_subset_open c.open_target hKc
  set U₁ := Metric.thickening (δ / 3) K
  set U₂ := Metric.thickening (2 * δ / 3) K
  have hU₁o : IsOpen U₁ := Metric.isOpen_thickening
  have hU₂o : IsOpen U₂ := Metric.isOpen_thickening
  have hKU₁ : K ⊆ U₁ := Metric.self_subset_thickening (by positivity) K
  have hcl₁ : closure U₁ ⊆ U₂ := (Metric.closure_thickening_subset_cthickening _ _).trans
    (Metric.cthickening_subset_thickening' (by positivity) (by linarith) K)
  have hcl₂ : closure U₂ ⊆ Metric.cthickening (2 * δ / 3) K :=
    Metric.closure_thickening_subset_cthickening _ _
  have hU₂c : IsCompact (closure U₂) :=
    (hK.cthickening (r := 2 * δ / 3)).of_isClosed_subset isClosed_closure hcl₂
  have hU₂t : closure U₂ ⊆ c.target :=
    hcl₂.trans ((Metric.cthickening_mono (by linarith) K).trans hδt)
  have hU₁c : IsCompact (closure U₁) :=
    hU₂c.of_isClosed_subset isClosed_closure (hcl₁.trans subset_closure)
  have hU₁t : closure U₁ ⊆ c.target := hcl₁.trans (subset_closure.trans hU₂t)
  have hcs : ContMDiffOn (𝓡 4) (𝓡 4) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  set L := c.symm '' closure U₂
  have hLc : IsCompact L := hU₂c.image_of_continuousOn (hcs.continuousOn.mono hU₂t)
  obtain ⟨η, hη, hconvP⟩ := hpast c hc (closure U₁) hU₁t hU₁c
  obtain ⟨θ, hθ, hTL⟩ := hT L hLc
  -- the window
  set r : ℝ := min θ (1 / 2)
  have hr0 : 0 < r := lt_min hθ (by norm_num)
  have hrθ : r ≤ θ := min_le_left _ _
  have hr2 : r ≤ 1 / 2 := min_le_right _ _
  set ρ : ℝ := Real.sqrt r
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr hr0
  have hρ2 : ρ ^ 2 = r := Real.sq_sqrt hr0.le
  -- the limit coefficients
  set Ginf : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
      ℝ := fun q => pullbackMetricCoefficients metric c.symm q.1 q.2.1 q.2.2
  have hB₀ : ContDiffOn ℝ ∞ (pullbackMetricCoefficients metric c.symm) c.target :=
    contDiffOn_pullback_metric_coefficients _ c.open_target hcs
  have hG : ContDiffOn ℝ ∞ Ginf (c.target ×ˢ univ) := by
    have h1 := (hB₀.comp contDiffOn_fst fun q hq => hq.1).clm_apply
      ((contDiff_fst.comp contDiff_snd).contDiffOn (s := c.target ×ˢ
        (univ : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)))))
    exact h1.clm_apply ((contDiff_snd.comp contDiff_snd).contDiffOn (s := c.target ×ˢ
      (univ : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)))))
  have hmd : c.MDifferentiable (𝓡 4) (𝓡 4) := mdifferentiable_of_mem_atlas hc
  have hGpos : ∀ z ∈ c.target, ∀ v, v ≠ 0 → 0 < Ginf (z, v, v) := by
    intro z hz v hv
    have hbij := hmd.symm.mfderiv_bijective (x := z) (by rwa [c.symm_source])
    exact pullbackMetricCoefficients_pos metric hbij.1 hv
  -- the flow and the maps
  have hflowAll : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn ((X i).data.S.base.metric)
      (Icc (s i - ρ ^ 2) (s i + ρ ^ 2)) := fun i =>
    (isRicciFlowOn_of_isOpen_subset_regular (X i).data.isSolution isOpen_Ioo
      (Ioo_subset_Icc_self.trans (hreg i))).mono
      (Icc_subset_Ioo (by rw [hρ2]; linarith) (by rw [hρ2]; linarith))
  have hsm₂ : ∀ᶠ i in atTop, ∀ z ∈ closure U₂,
      ContMDiffAt (𝓡 4) 𝓘(ℝ, E) ∞ (chart i ∘ c.symm) z := by
    filter_upwards [hexh L hLc] with i hi z hz
    have hzt : z ∈ c.target := hU₂t hz
    have h1 : ContMDiffAt (𝓡 4) (𝓡 4) ∞ c.symm z :=
      (hcs z hzt).contMDiffAt (c.open_target.mem_nhds hzt)
    have h2 : ContMDiffAt (𝓡 4) 𝓘(ℝ, E) ∞ (chart i) (c.symm z) :=
      (hsm i _ (hi ⟨z, hz, rfl⟩)).contMDiffAt ((hopen i).mem_nhds (hi ⟨z, hz, rfl⟩))
    exact h2.comp z h1
  have hsm₁ : ∀ᶠ i in atTop, ∀ z ∈ closure U₁,
      ContMDiffAt (𝓡 4) 𝓘(ℝ, E) ∞ (chart i ∘ c.symm) z :=
    hsm₂.mono fun i hi z hz => hi z (subset_closure (hcl₁ hz))
  -- the `σ = 0` slice of the past convergence
  set S : Set (ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
      EuclideanSpace ℝ (Fin 4)) := Ioo (-r) r ×ˢ (U₂ ×ˢ univ)
  have hSo : IsOpen S := isOpen_Ioo.prod (hU₂o.prod isOpen_univ)
  have hconv : ∀ p : ℕ, MapCPConvergenceOn
      (closure U₁ ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) p
      (fun i q => ((X i).data.S.base.metric (s i)).inner ((chart i ∘ c.symm) q.1)
        (mfderiv (𝓡 4) 𝓘(ℝ, E) (chart i ∘ c.symm) q.1 q.2.1)
        (mfderiv (𝓡 4) 𝓘(ℝ, E) (chart i ∘ c.symm) q.1 q.2.2)) Ginf := by
    intro p ε hε
    obtain ⟨k0, hk0⟩ := hconvP p ε hε
    obtain ⟨k1, hk1⟩ := eventually_atTop.1 hsm₂
    refine ⟨max k0 k1, fun k hk j hj x hx => ?_⟩
    have hsmk := hk1 k (le_of_max_le_right hk)
    have hRk : ContDiffOn ℝ ∞
        (fun y => rowMetricCoord (X k).data.S.base.metric (s k) (chart k) c y -
          limitMetricCoord metric c y) S := by
      intro y hy
      refine ContDiffAt.contDiffWithinAt ?_
      have hR : ContDiffAt ℝ ∞ (rowMetricCoord (X k).data.S.base.metric (s k) (chart k) c) y :=
        (X k).rowMetricCoord_contDiffAt (hreg k) (chart k) c
          ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩
          (hsmk y.2.1 (subset_closure hy.2.1))
      have hy2 : y.2 ∈ c.target ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 4) ×
          EuclideanSpace ℝ (Fin 4))) :=
        ⟨hU₂t (subset_closure hy.2.1), mem_univ _⟩
      have hGy : ContDiffAt ℝ ∞ Ginf y.2 :=
        hG.contDiffAt ((c.open_target.prod isOpen_univ).mem_nhds hy2)
      have hLy : ContDiffAt ℝ ∞ (limitMetricCoord metric c) y :=
        hGy.comp y contDiff_snd.contDiffAt
      exact hR.sub hLy
    have hxS : ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 4) ×
        EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) x ∈ S :=
      ⟨⟨by simp only [ContinuousLinearMap.inr_apply]; linarith,
        by simp only [ContinuousLinearMap.inr_apply]; linarith⟩, hcl₁ hx.1, mem_univ _⟩
    have hcomp := chartMetric_norm_iteratedFDeriv_comp_clm_le hSo hRk
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 4) ×
        EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))) hxS j
    have hfun : (fun y => ((X k).data.S.base.metric (s k)).inner ((chart k ∘ c.symm) y.1)
        (mfderiv (𝓡 4) 𝓘(ℝ, E) (chart k ∘ c.symm) y.1 y.2.1)
        (mfderiv (𝓡 4) 𝓘(ℝ, E) (chart k ∘ c.symm) y.1 y.2.2) - Ginf y) =
        (fun y => rowMetricCoord (X k).data.S.base.metric (s k) (chart k) c y -
          limitMetricCoord metric c y) ∘ ContinuousLinearMap.inr ℝ ℝ
            (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) := by
      funext y
      simp only [Function.comp_apply, ContinuousLinearMap.inr_apply, rowMetricCoord, add_zero]
      rfl
    have h0 := hk0 k (le_of_max_le_left hk) j hj (0, x) ⟨⟨neg_nonpos.mpr hη.le, le_rfl⟩, hx⟩
    simp only [mapDerivNorm] at h0 ⊢
    rw [hfun]
    refine hcomp.trans ?_
    have hn : ‖ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 4) ×
        EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))‖ ^ j ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ _ _)
    calc _ ≤ ε * 1 := mul_le_mul h0 hn (by positivity) hε.le
      _ = ε := mul_one ε
  -- curvature bounds
  have hcurv : ∃ A : ℝ, ∀ᶠ i in atTop, ∀ z ∈ closure U₁,
      ∀ σ ∈ Icc (s i - ρ ^ 2) (s i + ρ ^ 2),
        Real.sqrt (normSq0S ((X i).data.S.base.metric σ) ((chart i ∘ c.symm) z) 4
          (metricRm04At ((X i).data.S.base.metric σ) ((chart i ∘ c.symm) z))) ≤ A := by
    obtain ⟨A, hA⟩ := hTL 0
    refine ⟨A, hA.mono fun i hi z hz σ hσ => ?_⟩
    rw [hρ2] at hσ
    have h := hi (c.symm z) ⟨z, subset_closure (hcl₁ hz), rfl⟩ (σ - s i)
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have hnn : 0 ≤ RicciFlow.Pseudolocality.curvatureNorm
        ((X i).data.S.base.metric σ) (chart i (c.symm z)) := Real.sqrt_nonneg _
    rw [show s i + (σ - s i) = σ by ring,
      ← RicciFlow.Pseudolocality.curvatureNorm_sq_solution, Real.sqrt_sq hnn] at h
    exact h
  have hcd : ∀ K' ⊆ U₁, IsCompact K' → ∀ δ' : ℝ, 0 < δ' → ∀ m : ℕ, ∃ C : ℝ,
      ∀ᶠ i in atTop, ∀ z ∈ K', ∀ σ ∈ Icc (-ρ ^ 2 + δ') (ρ ^ 2),
        curvDerivNorm m ((X i).data.S.base.metric (s i + σ)) ((chart i ∘ c.symm) z) ≤ C := by
    intro K' hK'U _ δ' _ m
    obtain ⟨C, hC⟩ := hTL m
    refine ⟨C, hC.mono fun i hi z hz σ hσ => ?_⟩
    rw [hρ2] at hσ
    have h := hi (c.symm z) ⟨z, subset_closure (hcl₁ (subset_closure (hK'U hz))), rfl⟩ σ
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    rw [nablaKRm04NormSqIntrinsic_eq_curvDerivNormSq] at h
    exact h
  -- Hamilton's lemma
  have hham := hamiltonChartMetricDerivativeNoInj E (fun i => (X i).data.M)
    (fun i => (X i).data.S.base.metric) s ρ 4 (fun i => chart i ∘ c.symm) U₁ c.target Ginf
    hdim.symm hρ0 hU₁o hU₁c c.open_target hU₁t (Eventually.of_forall hflowAll) hsm₁ hG hGpos
    hconv hcurv hcd
  have hQc : IsCompact (Icc 0 (r / 2) ×ˢ (K ×ˢ (Metric.closedBall
      (0 : EuclideanSpace ℝ (Fin 4)) 1 ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1))) :=
    isCompact_Icc.prod (hK.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hQsub : Icc 0 (r / 2) ×ˢ (K ×ˢ (Metric.closedBall
      (0 : EuclideanSpace ℝ (Fin 4)) 1 ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) ⊆
        Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ (U₁ ×ˢ univ) := by
    rintro ⟨σ, z, v, w⟩ ⟨hσ, hz, -⟩
    rw [hρ2]
    exact ⟨⟨by linarith [hσ.1], by linarith [hσ.2]⟩, hKU₁ hz, mem_univ _⟩
  refine ⟨r / 2, by positivity, fun q => ?_⟩
  obtain ⟨C, hC⟩ := hham _ hQc hQsub q
  exact ⟨C, hC.mono fun i hi v hv => hi v hv⟩

/-! ## The past curvature derivative bound -/

open DifferentialGeometry.Geometry RicciFlow.Analysis.Heat.HamiltonChart in
/-- **The past curvature derivative bound on one coordinate ball**, from the jet child: on
`B̄(z₀, r)` with `B̄(z₀, 2r) ⊆ c.target`, the past `C^{m+2}` convergence gives eventually
uniform ellipticity and `C^{m+2}` bounds of the pulled back coefficients at the times
`sᵢ + t`, `t ∈ [-min η (1/2), 0]`. -/
theorem centredPastCurvDerivBound_chart (hJ : ChartCurvDerivJetBoundStatement.{u} E)
    (hdim : Module.finrank ℝ E = 4) (X : ℕ → ClosedUnitRicciSource.{u} E) (s : ℕ → ℝ)
    {Limit : Type u} [TopologicalSpace Limit] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Limit]
    [IsManifold (𝓡 4) ∞ Limit] (metric : SmoothRiemannianMetric (𝓡 4) Limit)
    (domain : ℕ → Set Limit) (chart : ∀ i, Limit → (X i).data.M)
    (hreg : ∀ i, Icc (s i - 1) (s i + 1) ⊆ (X i).domain.regular)
    (hexh : ∀ K : Set Limit, IsCompact K → ∀ᶠ i in atTop, K ⊆ domain i)
    (hsm : ∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, E) ∞ (chart i) (domain i))
    {c : OpenPartialHomeomorph Limit (EuclideanSpace ℝ (Fin 4))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin 4)) Limit) {z₀ : EuclideanSpace ℝ (Fin 4)} {r : ℝ}
    (hr : 0 < r) (hball : Metric.closedBall z₀ (2 * r) ⊆ c.target) {η : ℝ} (m : ℕ)
    (hconv : MapCPConvergenceOn (Icc (-η) 0 ×ˢ (Metric.closedBall z₀ r ×ˢ
        (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))) (m + 2)
      (fun i => rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c)
      (limitMetricCoord metric c)) :
    ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ Metric.closedBall z₀ r, ∀ t ∈ Icc (-min η (1 / 2)) 0,
      curvDerivNorm m ((X i).data.S.base.metric (s i + t)) (chart i (c.symm z)) ≤ C := by
  have hcs : ContMDiffOn (𝓡 4) (𝓡 4) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hr2 : Metric.closedBall z₀ r ⊆ Metric.closedBall z₀ (2 * r) :=
    Metric.closedBall_subset_closedBall (by linarith)
  -- the limit coefficients
  set Ginf : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
      ℝ := fun q => pullbackMetricCoefficients metric c.symm q.1 q.2.1 q.2.2
  have hB₀ : ContDiffOn ℝ ∞ (pullbackMetricCoefficients metric c.symm) c.target :=
    contDiffOn_pullback_metric_coefficients _ c.open_target hcs
  have hG : ContDiffOn ℝ ∞ Ginf (c.target ×ˢ univ) := by
    have h1 := (hB₀.comp contDiffOn_fst fun q hq => hq.1).clm_apply
      ((contDiff_fst.comp contDiff_snd).contDiffOn (s := c.target ×ˢ
        (univ : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)))))
    exact h1.clm_apply ((contDiff_snd.comp contDiff_snd).contDiffOn (s := c.target ×ˢ
      (univ : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)))))
  have hmd : c.MDifferentiable (𝓡 4) (𝓡 4) := mdifferentiable_of_mem_atlas hc
  have hGpos : ∀ z ∈ c.target, ∀ v, v ≠ 0 → 0 < Ginf (z, v, v) := by
    intro z hz v hv
    have hbij := hmd.symm.mfderiv_bijective (x := z) (by rwa [c.symm_source])
    exact pullbackMetricCoefficients_pos metric hbij.1 hv
  -- bounds of the derivatives of the limit on the compact set
  set O : Set (ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
      EuclideanSpace ℝ (Fin 4)) := univ ×ˢ (c.target ×ˢ univ)
  have hO : IsOpen O := isOpen_univ.prod (c.open_target.prod isOpen_univ)
  have hLsm : ContDiffOn ℝ ∞ (limitMetricCoord metric c) O :=
    hG.comp contDiffOn_snd fun q hq => hq.2
  set Q : Set (ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
      EuclideanSpace ℝ (Fin 4)) := Icc (-η) 0 ×ˢ (Metric.closedBall z₀ r ×ˢ
        (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1))
  have hQc : IsCompact Q := isCompact_Icc.prod ((isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))
  have hQO : Q ⊆ O := fun q hq => ⟨mem_univ _, hball (hr2 hq.2.1), mem_univ _⟩
  have hLb : ∀ j : ℕ, ∃ D : ℝ, ∀ q ∈ Q,
      ‖iteratedFDeriv ℝ j (limitMetricCoord metric c) q‖ ≤ D := by
    intro j
    have hcont : ContinuousOn (iteratedFDeriv ℝ j (limitMetricCoord metric c)) O :=
      (hLsm.continuousOn_iteratedFDerivWithin (natCast_le_infty j) hO.uniqueDiffOn).congr
        fun x hx => (iteratedFDerivWithin_of_isOpen j hO hx).symm
    exact hQc.exists_bound_of_continuousOn (hcont.mono hQO)
  choose D hD using hLb
  obtain ⟨Dm, hDm0, hDm⟩ := exists_nonneg_bound_le (m + 2) D
  -- the minimum of the limit on unit vectors
  obtain ⟨μ, hμ, hμle⟩ : ∃ μ : ℝ, 0 < μ ∧ ∀ z ∈ Metric.closedBall z₀ r,
      ∀ v : EuclideanSpace ℝ (Fin 4), ‖v‖ = 1 → μ ≤ Ginf (z, v, v) := by
    have hPc : IsCompact (Metric.closedBall z₀ r ×ˢ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
    have hPne : (Metric.closedBall z₀ r ×ˢ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).Nonempty :=
      (Metric.nonempty_closedBall.mpr hr.le).prod (NormedSpace.sphere_nonempty.mpr zero_le_one)
    have hfc : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) =>
        Ginf (p.1, p.2, p.2)) (Metric.closedBall z₀ r ×ˢ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      hG.continuousOn.comp (continuous_fst.prodMk
        (continuous_snd.prodMk continuous_snd)).continuousOn
        fun p hp => ⟨hball (hr2 hp.1), mem_univ _⟩
    obtain ⟨p₀, hp₀, hmin⟩ := hPc.exists_isMinOn hPne hfc
    have hp₀0 : p₀.2 ≠ 0 := by
      intro h0
      have h1 := hp₀.2
      rw [h0, mem_sphere_iff_norm, sub_zero, norm_zero] at h1
      exact zero_ne_one h1
    refine ⟨Ginf (p₀.1, p₀.2, p₀.2), hGpos _ (hball (hr2 hp₀.1)) _ hp₀0, ?_⟩
    intro z hz v hv
    exact isMinOn_iff.1 hmin (z, v) ⟨hz, by rwa [mem_sphere_iff_norm, sub_zero]⟩
  -- the jet child
  obtain ⟨C, hC⟩ := hJ 4 m (μ / 2) (1 + Dm) (half_pos hμ)
  obtain ⟨k0, hk0⟩ := hconv (min (μ / 2) 1) (lt_min (half_pos hμ) one_pos)
  have hLc : IsCompact (c.symm '' Metric.closedBall z₀ (2 * r)) :=
    (isCompact_closedBall _ _).image_of_continuousOn (hcs.continuousOn.mono hball)
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop k0, hexh _ hLc] with i hik hiL z hz t ht
  have hη' : -η ≤ t := le_trans (neg_le_neg (min_le_left _ _)) ht.1
  have ht1 : t ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [ht.1, min_le_right η (1 / 2)], by linarith [ht.2]⟩
  set U := Metric.ball z₀ (2 * r)
  have hΦU : ContMDiffOn (𝓡 4) 𝓘(ℝ, E) ∞ (chart i ∘ c.symm) U :=
    (hsm i).comp (hcs.mono (Metric.ball_subset_closedBall.trans hball))
      fun y hy => hiL ⟨y, Metric.ball_subset_closedBall hy, rfl⟩
  have hzU : z ∈ U := Metric.mem_ball.2 (lt_of_le_of_lt (Metric.mem_closedBall.1 hz)
    (by linarith))
  have hRsm : ∀ y : ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
      EuclideanSpace ℝ (Fin 4), y.1 ∈ Ioo (-1 : ℝ) 1 → y.2.1 ∈ U →
      ContDiffAt ℝ ∞ (rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c) y :=
    fun y hy1 hy2 => (X i).rowMetricCoord_contDiffAt (hreg i) (chart i) c hy1
      ((hΦU _ hy2).contMDiffAt (Metric.isOpen_ball.mem_nhds hy2))
  -- the pulled back coefficients at time `sᵢ + t`
  set H := pullbackMetricCoefficients ((X i).data.S.base.metric (s i + t))
    (chart i ∘ c.symm)
  have hRH : ∀ y v w : EuclideanSpace ℝ (Fin 4),
      rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c (t, y, v, w) = H y v w :=
    fun _ _ _ => rfl
  -- ellipticity
  have hlow : ∀ v, μ / 2 * ‖v‖ ^ 2 ≤ H z v v := by
    have hunit : ∀ u : EuclideanSpace ℝ (Fin 4), ‖u‖ = 1 → μ / 2 ≤ H z u u := by
      intro u hu
      have hmem : (t, z, u, u) ∈ Q := ⟨⟨hη', ht.2⟩, hz, by simp [hu], by simp [hu]⟩
      have h0 := hk0 i hik 0 (Nat.zero_le _) (t, z, u, u) hmem
      simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
      have h4 := abs_le.mp (h0.trans (min_le_left _ _))
      rw [hRH] at h4
      have h2 : Ginf (z, u, u) = limitMetricCoord metric c (t, z, u, u) := rfl
      have h3 := hμle z hz u hu
      linarith [h4.1]
    intro v
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have hvu : ‖v‖ • (‖v‖⁻¹ • v) = v := by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    have hexp : H z v v = ‖v‖ ^ 2 * H z (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := by
      conv_lhs => rw [← hvu]
      simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hexp]
    have := hunit _ hu
    nlinarith [sq_nonneg ‖v‖]
  -- jets
  have hHz : ContDiffAt ℝ ∞ H z :=
    (contDiffOn_pullback_metric_coefficients _ Metric.isOpen_ball hΦU).contDiffAt
      (Metric.isOpen_ball.mem_nhds hzU)
  have hjets : ∀ j ≤ m + 2, ‖iteratedFDeriv ℝ j H z‖ ≤ 1 + Dm := by
    intro j hj
    refine norm_iteratedFDeriv_bilin_le hHz j (by linarith) fun v w hv hw => ?_
    let Λ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 4) ×
        EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
      (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))).prod 0)
    have hΛ : ‖Λ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => by simp [Λ, Prod.norm_def]
    let a : ℝ × EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ×
        EuclideanSpace ℝ (Fin 4) := (t, 0, v, w)
    have hΛa (y : EuclideanSpace ℝ (Fin 4)) : Λ y + a = (t, y, v, w) := by simp [Λ, a]
    set R := rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c
    have hS : IsOpen ((fun p => p + a) ⁻¹' (Ioo (-1 : ℝ) 1 ×ˢ (U ×ˢ
        (univ : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)))))) :=
      (isOpen_Ioo.prod (Metric.isOpen_ball.prod isOpen_univ)).preimage
        (continuous_id.add continuous_const)
    have hRS : ContDiffOn ℝ ∞ (fun p => R (p + a)) ((fun p => p + a) ⁻¹' (Ioo (-1 : ℝ) 1 ×ˢ
        (U ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)))))) := by
      intro p hp
      exact ((hRsm _ hp.1 hp.2.1).comp p
        (contDiff_id.add contDiff_const).contDiffAt).contDiffWithinAt
    have hzS : Λ z ∈ (fun p => p + a) ⁻¹' (Ioo (-1 : ℝ) 1 ×ˢ
        (U ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))))) := by
      rw [Set.mem_preimage, hΛa]
      exact ⟨ht1, hzU, mem_univ _⟩
    have hcomp := chartMetric_norm_iteratedFDeriv_comp_clm_le hS hRS Λ hzS j
    have hfun : (fun y => H y v w) = (fun p => R (p + a)) ∘ Λ := by
      funext y
      simp only [Function.comp_apply, hΛa]
      rfl
    rw [hfun]
    refine hcomp.trans ?_
    rw [iteratedFDeriv_comp_add_right, hΛa]
    have hmem : (t, z, v, w) ∈ Q :=
      ⟨⟨hη', ht.2⟩, hz, by simp [hv], by simp [hw]⟩
    have hRt : ContDiffAt ℝ ∞ R (t, z, v, w) := hRsm _ ht1 hzU
    have hLt : ContDiffAt ℝ ∞ (limitMetricCoord metric c) (t, z, v, w) :=
      hLsm.contDiffAt (hO.mem_nhds (hQO hmem))
    have hsplit : R = (fun y => R y - limitMetricCoord metric c y) +
        limitMetricCoord metric c := by
      funext y
      simp
    have hdiff := hk0 i hik j hj (t, z, v, w) hmem
    simp only [mapDerivNorm] at hdiff
    have hb : ‖iteratedFDeriv ℝ j R (t, z, v, w)‖ ≤ 1 + Dm := by
      rw [hsplit, iteratedFDeriv_add_apply ((hRt.sub hLt).of_le (natCast_le_infty j))
        (hLt.of_le (natCast_le_infty j))]
      exact (norm_add_le _ _).trans (add_le_add (hdiff.trans (min_le_right _ _))
        ((hD j _ hmem).trans (hDm j hj)))
    have hpow : ‖Λ‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) hΛ
    calc _ ≤ (1 + Dm) * 1 := mul_le_mul hb hpow (by positivity) (by linarith)
      _ = 1 + Dm := mul_one _
  exact hC (X i).data.M ((X i).data.S.base.metric (s i + t)) (chart i ∘ c.symm) U z
    hdim.symm Metric.isOpen_ball hΦU hzU hlow hjets

open RicciFlow.Analysis.Heat.HamiltonChart in
/-- **The past curvature derivative bound, from the jet child.** Cover `K` by finitely many
coordinate balls `B(z_x, r_x)` of atlas charts with `B̄(z_x, 2 r_x) ⊆ target`, apply
`centredPastCurvDerivBound_chart` on each, and take the minimum window and the maximum
constant. -/
theorem centredPastCurvDerivBound_of_jet (hJ : ChartCurvDerivJetBoundStatement.{u} E) :
    CentredPastCurvDerivBoundStatement.{u} E := by
  classical
  intro hdim X s Limit _ _ _ _ _ metric domain chart hreg _ hexh hsm hpast K hK
  have hloc : ∀ x : Limit, ∃ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) Limit,
      ∃ r : ℝ, 0 < r ∧ x ∈ c.source ∧ Metric.closedBall (c x) (2 * r) ⊆ c.target := by
    intro x
    refine ⟨chartAt _ x, chart_mem_atlas _ x, ?_⟩
    have hmem := (chartAt (EuclideanSpace ℝ (Fin 4)) x).map_source (mem_chart_source _ x)
    obtain ⟨ε, hε, hεt⟩ := Metric.isOpen_iff.mp (chartAt _ x).open_target _ hmem
    exact ⟨ε / 4, by positivity, mem_chart_source _ x,
      (Metric.closedBall_subset_ball (by linarith)).trans hεt⟩
  choose cx hcx rx hrx hxs hxt using hloc
  let O : Limit → Set Limit := fun x => (cx x).source ∩ (cx x) ⁻¹' Metric.ball (cx x x) (rx x)
  have hOo : ∀ x, IsOpen (O x) := fun x => (cx x).isOpen_inter_preimage Metric.isOpen_ball
  have hxO : ∀ x, x ∈ O x := fun x => ⟨hxs x, Metric.mem_ball_self (hrx x)⟩
  obtain ⟨t, htK⟩ := hK.elim_finite_subcover O hOo
    (fun x _ => mem_iUnion.2 ⟨x, hxO x⟩)
  have hball : ∀ x, Metric.closedBall (cx x x) (rx x) ⊆ (cx x).target := fun x =>
    (Metric.closedBall_subset_closedBall (by linarith [hrx x])).trans (hxt x)
  choose ηx hηx hconvx using fun x => hpast (cx x) (hcx x) _ (hball x)
    (isCompact_closedBall _ _)
  have hηmin : ∀ t : Finset Limit, ∃ η : ℝ, 0 < η ∧ ∀ x ∈ t, η ≤ min (ηx x) (1 / 2) := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert a t _ ih =>
      obtain ⟨η, h1, h2⟩ := ih
      refine ⟨min η (min (ηx a) (1 / 2)), lt_min h1 (lt_min (hηx a) (by norm_num)), ?_⟩
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h2 x hx)
  obtain ⟨η, hη, hηle⟩ := hηmin t
  refine ⟨η, hη, fun m => ?_⟩
  have hcomb : ∀ t : Finset Limit, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ t,
      ∀ z ∈ Metric.closedBall (cx x x) (rx x), ∀ τ ∈ Icc (-min (ηx x) (1 / 2)) 0,
        curvDerivNorm m ((X i).data.S.base.metric (s i + τ)) (chart i ((cx x).symm z)) ≤
          C := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨0, Eventually.of_forall fun _ x hx => absurd hx (by simp)⟩
    | insert a t _ ih =>
      obtain ⟨C, hC⟩ := ih
      obtain ⟨Ca, hCa⟩ := centredPastCurvDerivBound_chart hJ hdim X s metric domain chart
        hreg hexh hsm (hcx a) (hrx a) (hxt a) m (hconvx a (m + 2))
      refine ⟨max C Ca, (hC.and hCa).mono fun i hi x hx z hz τ hτ => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact (hi.2 z hz τ hτ).trans (le_max_right _ _)
      · exact (hi.1 x hx z hz τ hτ).trans (le_max_left _ _)
  obtain ⟨C, hC⟩ := hcomb t
  refine ⟨C, hC.mono fun i hi y hy τ hτ => ?_⟩
  obtain ⟨x, hxt', hyx⟩ := Set.mem_iUnion₂.1 (htK hy)
  have hz : cx x y ∈ Metric.closedBall (cx x x) (rx x) :=
    Metric.ball_subset_closedBall hyx.2
  have h := hi x hxt' (cx x y) hz τ ⟨(neg_le_neg (hηle x hxt')).trans hτ.1, hτ.2⟩
  rw [(cx x).left_inv hyx.1] at h
  rw [nablaKRm04NormSqIntrinsic_eq_curvDerivNormSq]
  exact h

/-! ## The consumer -/

/-- **Child B over the past curvature derivative bound only.** -/
theorem centredForwardCoordinateShi_of_pastBound
    (hD : CentredPastCurvDerivBoundStatement.{u} E) :
    CentredForwardCoordinateShiStatement.{u} E :=
  centredForwardCoordinateShi_of_children hD centredTwoSidedCoordinateShi

/-- **`CentredForwardInteriorShiStatement` over the past ball capture and the jet child.** -/
theorem centredForwardInteriorShi_of_jet_ball
    (hJ : RicciFlow.Analysis.Heat.HamiltonChart.ChartCurvDerivJetBoundStatement.{u} E)
    (hball : CentredPastChartBallStatement.{u} E) :
    CentredForwardInteriorShiStatement.{u} E :=
  centredForwardInteriorShi_of_children
    (centredForwardShiInput_of_children (centredPastCurvDerivBound_of_jet hJ) hball)
    (centredForwardCoordinateShi_of_pastBound (centredPastCurvDerivBound_of_jet hJ))

/-- **`CentredForwardInteriorShiStatement` over the two past leaves.** -/
theorem centredForwardInteriorShi_of_leaves
    (hD : CentredPastCurvDerivBoundStatement.{u} E)
    (hball : CentredPastChartBallStatement.{u} E) :
    CentredForwardInteriorShiStatement.{u} E :=
  centredForwardInteriorShi_of_children (centredForwardShiInput_of_children hD hball)
    (centredForwardCoordinateShi_of_pastBound hD)

end RicciFlow.Bamler.Structure
