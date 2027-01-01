/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.FailureRadius
import RicciFlow.CheegerNaber2015.Slicing.PrefixDomination
import RicciFlow.CheegerNaber2015.Splitting.SingularScale

/-!
# Charging positive singular radii to the prefix Laplacians

A single family of representatives on the common reference ball computes all
the singular scales. A positive scale charges full wedge mass to the total
variation of the prefix Laplacians on the same open ball. This is the local
mass inequality needed for (1.40).
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Metric
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- Every radius-half observation ball centered in the unit ball lies in the
common radius-three-halves reference ball. -/
theorem riemannianBall_half_subset_three_halves (g : SmoothRiemannianMetric I M)
    {p x : M} (hx : x ∈ riemannianBallOf g p 1) :
    riemannianBallOf g x (1 / 2) ⊆ riemannianBallOf g p (3 / 2) := by
  intro y hy
  have hh := ENNReal.add_lt_add (show riemannianEDistOf g p x < ENNReal.ofReal 1 from hx)
    (show riemannianEDistOf g x y < ENNReal.ofReal (1 / 2) from hy)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)] at hh
  apply (riemannianEDistOf_triangle g p x y).trans_lt
  convert hh using 1
  norm_num

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [ConnectedSpace M] in
/-- Splitting on the radius-two ball supplies one common family of finite
signed prefix Laplacians on the radius-three-halves reference ball. -/
theorem IsComponentSplittingOnBall.exists_reference_representatives
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ} {p : M} {η : ℝ}
    (hu : IsComponentSplittingOnBall g u p 2 η) (hg : RiemannianMetricComplete g) :
    ∃ σ : Fin k → SignedMeasure M, ∀ j,
      IsLaplacianMeasureOn g (prefixDifferentialWedgeNorm g u j.succ)
        (riemannianBallOf g p (3 / 2)) (σ j) := by
  let U := riemannianBallOf g p (3 / 2)
  have hopen : IsOpen U := isOpen_lt (continuous_riemannianEDist g p) continuous_const
  have hc := hg.isCompact_closure_ball p (3 / 2)
  have hnear : IsSmoothHarmonicMapNear g u (closure U) := by
    refine ⟨riemannianBallOf g p 2, isOpen_lt (continuous_riemannianEDist g p) continuous_const,
      ?_, hu.smooth, hu.harmonic⟩
    have hsub : U ⊆ riemannianClosedBallOf g p (3 / 2) := fun y hy =>
      (show riemannianEDistOf g p y < ENNReal.ofReal (3 / 2) from hy).le
    apply (closure_minimal hsub (hg.closedEBall_isCompact p (3 / 2)).isClosed).trans
    intro y hy
    exact (show riemannianEDistOf g p y ≤ ENNReal.ofReal (3 / 2) from hy).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num))
  choose σ hσ using fun j : Fin k => hnear.exists_prefixLaplacian hopen hc j.succ
  exact ⟨σ, hσ⟩

omit [ConnectedSpace M] in
/-- A family of signed prefix representatives on the common reference ball
computes the actual geometric scale at every observation center. -/
theorem IsComponentSplittingOnBall.singularScale_eq_of_reference_representatives
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ} {p x : M} {η : ℝ}
    (hu : IsComponentSplittingOnBall g u p 2 η) (hg : RiemannianMetricComplete g)
    (hx : x ∈ riemannianBallOf g p 1) (σ : Fin k → SignedMeasure M)
    (hσ : ∀ j, IsLaplacianMeasureOn g (prefixDifferentialWedgeNorm g u j.succ)
      (riemannianBallOf g p (3 / 2)) (σ j)) :
    hu.singularScale hg hx =
      variationSingularScale (riemannianBallOf g x) (fun j => (σ j).variation)
      (fun j => (riemannianVolumeMeasure I M g).withDensity
        (fun y => ENNReal.ofReal (prefixDifferentialWedgeNorm g u j.succ y))) η (1 / 2) := by
  exact harmonicMapSingularScale_eq_of_test g u x η (1 / 2)
    (hg.isCompact_closure_ball x (1 / 2)) (hu.harmonic_near_halfBall hx) σ
    (fun j φ hc hs => (hσ j).test φ hc (hs.trans (riemannianBall_half_subset_three_halves g hx)))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- At a positive singular scale the full original wedge mass is charged
to the sum of all prefix Laplacian variations, using the same representatives
for every center and the same open ball for every term. -/
theorem IsComponentSplittingOnBall.wedge_mass_le_prefix_variations_at_singularScale
    {g : SmoothRiemannianMetric I M} {k : ℕ} {u : Fin k → M → ℝ} {p x : M} {η : ℝ}
    (hu : IsComponentSplittingOnBall g u p 2 η) (hg : RiemannianMetricComplete g) (hη : η ≤ 1)
    (hx : x ∈ riemannianBallOf g p 1) (σ : Fin k → SignedMeasure M)
    (hσ : ∀ j, IsLaplacianMeasureOn g (prefixDifferentialWedgeNorm g u j.succ)
      (riemannianBallOf g p (3 / 2)) (σ j)) (hs : 0 < hu.singularScale hg hx) :
    let s := hu.singularScale hg hx
    ENNReal.ofReal η * differentialWedgeMeasure g u (riemannianBallOf g x s) ≤
      ENNReal.ofReal ((2 : ℝ) ^ k) * (ENNReal.ofReal (s ^ 2) *
        ∑ j, (σ j).variation (riemannianBallOf g x s)) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro y v w; rfl⟩⟩
  let : MetricSpace M := HopfRinow.riemMetricSpace (I := I) (M := M)
  have he (a b : M) : edist a b = riemannianEDistOf g a b :=
    IsRiemannianManifold.out (I := I) a b
  have hb : riemannianBallOf g x = ball x := by
    funext r
    ext y
    change riemannianEDistOf g x y < ENNReal.ofReal r ↔ dist y x < r
    rw [← he, edist_dist, dist_comm x y, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg]
  let V := fun j : Fin k => (σ j).variation
  let W := fun j : Fin k => (riemannianVolumeMeasure I M g).withDensity
    (fun y => ENNReal.ofReal (prefixDifferentialWedgeNorm g u j.succ y))
  have hs' : hu.singularScale hg hx = variationSingularScale (ball x) V W η (1 / 2) := by
    rw [← hb]
    exact hu.singularScale_eq_of_reference_representatives hg hx σ hσ
  have hdom (r : ℝ) (_ : 0 ≤ r) (hr : r < 1 / 2) (j : Fin k) :
      differentialWedgeMeasure g u (ball x r) ≤ ENNReal.ofReal ((2 : ℝ) ^ k) * W j (ball x r) := by
    apply differentialWedgeMeasure_le_prefix_of_gradients_le_two g u j.succ
      isOpen_ball.measurableSet
    intro y hy a
    rw [← hb] at hy
    have hsub := (riemannianBallOf_mono g x hr.le).trans
      (riemannianBall_half_subset_three_halves g hx)
    have hy2 := (riemannianBallOf_mono g p (by norm_num : (3 / 2 : ℝ) ≤ 2)) (hsub hy)
    exact (hu.gradient a y hy2).trans (by linarith)
  dsimp only
  rw [hb, hs']
  exact weighted_mass_le_variation_sum_at_positive_scale x V W (differentialWedgeMeasure g u) η
    (by norm_num) _ hdom (hs' ▸ hs)

end DifferentialGeometry
