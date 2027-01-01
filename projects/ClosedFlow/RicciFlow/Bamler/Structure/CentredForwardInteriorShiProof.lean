/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredForwardExtensionShiftedProof
import RicciFlow.Geometry.Flow.RicciFlow.LocalInteriorShi

/-! # Interior Shi bounds on the centred forward window

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, TeX line 7147; child 1
(`CentredForwardInteriorShiStatement`) of `CentredForwardExtensionShiftedProof.lean`.

The consumer is proved from the generic local interior Shi estimate
`RicciFlow.Geometry.Flow.LocalInteriorShi.localInteriorShi` (proved, any dimension) and two
children:

* `CentredForwardShiInputStatement` (geometric): the hypotheses of the consumer give, for each
  compact `K` of the limit, a uniform `|Rm|` bound on uniform time-`(sᵢ - η)` row balls
  about the chart images of `K`, for times `[sᵢ - η, sᵢ + η]`;
* `CentredForwardCoordinateShiStatement` (coordinates, Hamilton 1995 §2): uniform bounds of
  every `|∇^m Rm|` at the chart images on a forward window, plus the past convergence, give
  uniform bounds of every derivative of the coordinate coefficients `rowMetricCoord`.

The parent applies the Shi estimate on the window `[sᵢ - η, sᵢ + η]` (length `T = 2η`,
centre-time ball at the initial time `sᵢ - η`), whose half window is `[sᵢ, sᵢ + η]`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry.Flow.LocalInteriorShi
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child A: the Shi input on uniform row balls.** Under the hypotheses of
`CentredForwardInteriorShiStatement`, for each compact `K` of the limit there are
`η ∈ (0, 1/2]`, a radius `ρ > 0` and a bound `Λ > 0` such that eventually, for `x ∈ K`, the
closed time-`(sᵢ - η)` row ball of radius `ρ` about `chart i x` has `|Rm| ≤ Λ` at every time
in `[sᵢ - η, sᵢ + η]`.

*Why true.* Cover `K` by finitely many compact coordinate balls `K'_j ⊆ c_j.target` with
compact neighbourhoods `K''_j ⊆ c_j.target`, and take `η` at most the minimum of the past
convergence windows and `1/2`. By the `C⁰` past convergence at `σ = 0` and `σ = -η` to the
positive-definite limit coefficients, eventually `chart i` is an immersion between manifolds
of the same dimension 4 on `K''_j` with pulled-back metric `g_i(sᵢ - η)` uniformly
bi-Lipschitz to the limit metric. Lifting nearly minimizing curves then puts the
`g_i(sᵢ - η)`-ball of a uniform radius `ρ` about `chart i x` inside `chart i '' K''_j`. On
`[sᵢ - η, sᵢ]`, `|Rm|` at chart images of `K''_j` is bounded by the `C²` past convergence
(curvature is a smooth function of the 2-jet of nondegenerate coefficients); on
`[sᵢ, sᵢ + η] ⊆ [sᵢ, sᵢ + 1/2]` it is bounded by the hypothesis applied to `⋃ⱼ K''_j`.
Source: Bamler III, TeX line 7147, and Hamilton, Amer. J. Math. 117 (1995), §2–§4. -/
def CentredForwardShiInputStatement (E : Type uE) [NormedAddCommGroup E]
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
  (∀ K : Set Limit, IsCompact K → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K,
    ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      RicciFlow.Pseudolocality.curvatureNorm ((X i).data.S.base.metric (s i + t)) (chart i x) ≤
        C) →
  ∀ K : Set Limit, IsCompact K →
    ∃ η ρ Λ : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 0 < ρ ∧ 0 < Λ ∧ ∀ᶠ i in atTop, ∀ x ∈ K,
      ∀ σ ∈ Icc (s i - η) (s i + η), ∀ y : (X i).data.M,
        riemannianEDistOf (I := 𝓘(ℝ, E)) ((X i).data.S.base.metric (s i - η)) (chart i x) y ≤
            ENNReal.ofReal ρ →
          RicciFlow.Pseudolocality.curvatureNorm ((X i).data.S.base.metric σ) y ≤ Λ

/-- **Child B: covariant bounds give coefficient bounds** (Hamilton, *A compactness property
for solutions of the Ricci flow*, Amer. J. Math. 117 (1995), §2). Under the chart and past
convergence hypotheses of `CentredForwardInteriorShiStatement`, if for each compact `K` there
is a forward window `[0, θ]` on which every `|∇^m Rm|` is eventually uniformly bounded at the
chart images of `K`, then the coordinate coefficients have uniformly bounded derivatives of
every order on a forward window.

*Why true.* By the `C⁰` past convergence at `σ = 0`, eventually `chart i` is a local
diffeomorphism near `c.symm '' K` (same dimension 4), so the pulled-back metrics are Ricci
flows in the coordinates of `c`, and their `|∇^m Rm|` at a point equals that of the row at the
chart image. At `σ = 0` all spatial derivatives of the coefficients are uniformly bounded by
the past convergence. Hamilton's pointwise argument at fixed `z`: `|Ric| ≤ C` gives uniform
equivalence of `g(σ)` and `g(0)` on `[0, θ]`; `∂_σ Γ = g⁻¹ * ∇Ric` bounds `Γ`; inductively
`∂_σ ∂^k Γ` is linear in `∂^k Γ` with coefficients controlled by `∇^{≤k+1} Rm` and lower
derivatives, so integration from `σ = 0` bounds `∂^k g` for every `k`. Time derivatives follow
from `∂_σ g = -2 Ric` again. The coefficients are bilinear in `(v, w)` on unit balls, so all
mixed derivatives in `(σ, z, v, w)` are bounded, at `σ = 0` by continuity from the smooth flow
(regular on `[sᵢ - 1, sᵢ + 1]`). -/
def CentredForwardCoordinateShiStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) θ,
      Real.sqrt (nablaKRm04NormSqIntrinsic (I := 𝓘(ℝ, E)) (X i).data.S m (s i + t)
        (chart i x)) ≤ C) →
  ∀ c ∈ atlas (EuclideanSpace ℝ (Fin 4)) Limit, ∀ K ⊆ c.target, IsCompact K →
    ∃ θ : ℝ, 0 < θ ∧ ∀ q : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop,
      ∀ v ∈ Icc 0 θ ×ˢ (K ×ˢ (Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1)),
        ‖iteratedFDeriv ℝ q (rowMetricCoord (X i).data.S.base.metric (s i) (chart i) c) v‖ ≤
          C

/-- **Child 1 of the shifted forward extension**, from the local interior Shi estimate and
children A and B. -/
theorem centredForwardInteriorShi_of_children
    (hA : CentredForwardShiInputStatement.{u} E)
    (hB : CentredForwardCoordinateShiStatement.{u} E) :
    CentredForwardInteriorShiStatement.{u} E := by
  intro hdim X s Limit _ _ _ _ _ metric domain chart hreg hopen hexh hsm hpast hCurv
  have hin := hA hdim X s Limit metric domain chart hreg hopen hexh hsm hpast hCurv
  refine hB hdim X s Limit metric domain chart hreg hopen hexh hsm hpast ?_
  intro K hK
  obtain ⟨η, ρ, Λ, hη, hη2, hρ, hΛ, hev⟩ := hin K hK
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  refine ⟨η, hη, fun m => ⟨localInteriorShiConst (Module.finrank ℝ E) m Λ ρ (2 * η), ?_⟩⟩
  filter_upwards [hev] with i hi
  intro x hx t ht
  have he : s i + η - 2 * η = s i - η := by ring
  refine localInteriorShi 𝓘(ℝ, E) (X i).data.M (X i).data.S (X i).data.isSolution
    (a := s i - 1) (b := s i + 1) (t₀ := s i + η) (T := 2 * η) hΛ hρ (by linarith)
    (by linarith) (by linarith)
    (fun τ hτ => (X i).domain.regular_subset (hreg i hτ))
    (fun τ hτ => hreg i (Ioo_subset_Icc_self hτ)) (chart i x) ?_ ?_ m (s i + t)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩ (chart i x) ?_
  · rw [he]
    exact (isClosed_le (Geometry.Riemannian.continuous_riemannianEDist _ _)
      continuous_const).isCompact
  · rw [he]
    intro σ hσ y hy
    exact hi x hx σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ y hy
  · rw [riemannianEDistOf_self]
    exact zero_le

end RicciFlow.Bamler.Structure
