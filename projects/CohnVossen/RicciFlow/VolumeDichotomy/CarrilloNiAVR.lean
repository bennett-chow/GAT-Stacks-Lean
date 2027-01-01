/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.SmoothTangentReferenceVolume
import DifferentialGeometry.Geometry.Metric.RicciSoliton.ChowLuYang

/-! The exact remaining published volume input, on an actual smooth shrinker.
Carrillo--Ni, *Sharp logarithmic Sobolev inequalities on gradient solitons and
applications*, Corollary 1.1 / Proposition 2.1, §2, arXiv:0806.2417;
author final PDF https://mathweb.ucsd.edu/~lni/academic/carrillo-ni-final.pdf.
The result has no Ricci upper-bound hypothesis. It is not yet in the pinned
library; the statement below is an explicit input, not an axiom or a proof.
Flat-shrinker Gaussian rigidity is instead proved by the pinned API. -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Published Carrillo--Ni volume decay for a complete nonflat shrinker with
nonnegative Ricci tensor, using its genuine intrinsic balls and volume. -/
def CarrilloNiShrinkerZeroAVRStatement
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (σ : ℝ) : Prop :=
  ConnectedSpace M → RiemannianMetricComplete g → gradientRicciSoliton g f σ → 0 < σ →
    (∀ x, ∀ v : TangentSpace I x, 0 ≤ ricciTensor g x v v) →
    (¬ (∀ x, metricRm04At g x = 0)) →
    ∀ o : M, Tendsto (fun R : ℝ => riemannianVolumeMeasure I M g
      (riemannianBallOf g o R) / ENNReal.ofReal (R^Module.finrank ℝ E)) atTop (𝓝 0)

/-- NonGaussian is enough: actual flat complete shrinking solitons are
Gaussian by the proved pinned Chow--Lu--Yang rigidity theorem. -/
theorem zero_volume_ratio_of_nonGaussian_shrinker
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯} {σ : ℝ}
    (hc : RiemannianMetricComplete g) (hs : gradientRicciSoliton g f σ) (hσ : 0 < σ)
    (hRic : ∀ x, ∀ v : TangentSpace I x, 0 ≤ ricciTensor g x v v)
    (hnot : ¬ isGaussianGradientRicciSoliton (E := E) g f σ)
    (hCN : CarrilloNiShrinkerZeroAVRStatement g f σ) (o : M) :
    Tendsto (fun R : ℝ => riemannianVolumeMeasure I M g (riemannianBallOf g o R) /
      ENNReal.ofReal (R^Module.finrank ℝ E)) atTop (𝓝 0) := by
  apply hCN inferInstance hc hs hσ hRic _ o
  intro hflat
  exact hnot ((gradientRicciSoliton_isGaussian_iff_metricRm04At_eq_zero hc hs hσ).2 hflat)

end RicciFlow.VolumeDichotomy
