/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.WeightedBallEndpoints
import RicciFlow.CheegerNaber2015.Laplacian.HarmonicMapSingularScale
import RicciFlow.CheegerNaber2015.Splitting.Component

/-!
# Prefix variation at the harmonic map's singular scale

The positive-degree prefix measures are constructed on a relatively compact
harmonicity domain. Their test identities and their endpoint bounds use the
same original map, metric, and volume.
-/

noncomputable section

open Set MeasureTheory Manifold Bundle
open scoped ENNReal Topology ContDiff Manifold

namespace DifferentialGeometry

open Geometry.Riemannian Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual signed representatives for every positive-degree prefix obey (1.31)
at all positive radii between the singular scale and the cap, provided the
scale is strictly below the cap. -/
theorem exists_prefixLaplacians_with_endpoint_bounds (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g) {k : ℕ} (u : Fin k → M → ℝ)
    (x : M) (δ R : ℝ) (hc : IsCompact (closure (riemannianBallOf g x R)))
    (h : IsSmoothHarmonicMapNear g u (closure (riemannianBallOf g x R))) :
    let s := harmonicMapSingularScale g u x δ R hc h
    ∃ σ : Fin k → SignedMeasure M,
      (∀ j, IsLaplacianMeasureOn g (prefixDifferentialWedgeNorm g u j.succ)
        (riemannianBallOf g x R) (σ j)) ∧
      ∀ r, 0 < r → s ≤ r → r ≤ R → s < R → ∀ j,
        ENNReal.ofReal (r ^ 2) * (σ j).variation (riemannianBallOf g x r) ≤
          ENNReal.ofReal δ * ∫⁻ y in riemannianBallOf g x r,
            ENNReal.ofReal (prefixDifferentialWedgeNorm g u j.succ y)
              ∂riemannianVolumeMeasure I M g := by
  intro s
  have ho : IsOpen (riemannianBallOf g x R) :=
    isOpen_lt (continuous_riemannianEDist g x) continuous_const
  choose σ hσ using fun j : Fin k => h.exists_prefixLaplacian ho hc j.succ
  refine ⟨σ, hσ, ?_⟩
  intro r hr hsr hrR hsR j
  have he := harmonicMapSingularScale_eq_of_test g u x δ R hc h σ (fun i => (hσ i).test)
  have hweight (i : Fin k) : ContinuousOn (prefixDifferentialWedgeNorm g u i.succ)
      (riemannianBallOf g x R) := by
    obtain ⟨U, hU, hBU, hu, _⟩ := h
    exact (continuousOn_differentialWedgeNorm g _ hU (fun a => hu _)).mono
      (subset_closure.trans hBU)
  apply variation_bound_riemannianBall_of_singularScale g hg x (fun i => (σ i).variation)
    (fun i => prefixDifferentialWedgeNorm g u i.succ) δ hweight hr hrR _ _ j
  · exact he.ge.trans hsr
  · exact he.ge.trans_lt hsR

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space (TangentBundle I M)]
  [ConnectedSpace M] in
/-- A splitting on the radius-two ball gives smooth harmonicity near the
closed observation region used by Definition 1.30 at every center of B₁. -/
theorem IsComponentSplittingOnBall.harmonic_near_halfBall {g : SmoothRiemannianMetric I M}
    {k : ℕ} {u : Fin k → M → ℝ} {p x : M} {ε : ℝ}
    (hu : IsComponentSplittingOnBall g u p 2 ε) (hx : x ∈ riemannianBallOf g p 1) :
    IsSmoothHarmonicMapNear g u (closure (riemannianBallOf g x (1 / 2))) := by
  have hclosed := Geometry.Metric.isClosed_riemannianClosedBallOf g x (1 / 2)
  have hsub : riemannianBallOf g x (1 / 2) ⊆ riemannianClosedBallOf g x (1 / 2) :=
    fun y hy => (show riemannianEDistOf g x y < ENNReal.ofReal (1 / 2) from hy).le
  refine ⟨riemannianBallOf g p 2, isOpen_lt (continuous_riemannianEDist g p) continuous_const,
    (closure_minimal hsub hclosed).trans ?_, hu.smooth, hu.harmonic⟩
  intro y hy
  change riemannianEDistOf g p x < ENNReal.ofReal 1 at hx
  change riemannianEDistOf g x y ≤ ENNReal.ofReal (1 / 2) at hy
  change riemannianEDistOf g p y < ENNReal.ofReal 2
  calc
    _ ≤ _ := riemannianEDistOf_triangle g p x y
    _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal (1 / 2) := add_le_add hx.le hy
    _ < _ := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

end DifferentialGeometry
