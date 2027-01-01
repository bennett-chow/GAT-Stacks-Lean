/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Geometry.Comparison.TerminalDistanceSupport
import RicciFlow.CheegerNaber2015.AlmostSplitting.Recovered.Analysis.Elliptic.LocalLipschitzDistribution

/-! Distributional comparison of a remote normalized distance on a locally controlled ball. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
open Geometry.Riemannian.VolumeComparison Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A remote pole has the distributional distance comparison on a ball using
Ricci control only near that ball. Arbitrary additive normalization, cut-locus
points and empty balls are retained. -/
theorem riemannian_normalized_distance_isLaplacianLEDistributionalOn_ball
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o p : M)
    (c : ℝ) {R s q : ℝ} (hs : 0 < s) (hq : 0 ≤ q)
    (hfar : R + s ≤ (riemannianEDistOf g o p).toReal)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (R + 3 * s))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2)))) :
    IsLaplacianLEDistributionalOn g (fun x => (riemannianEDistOf g p x).toReal - c)
      (fun _ => 2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / s +
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * q) (riemannianBallOf g o R) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  have hd (y z : M) : (riemannianEDistOf g y z).toReal = dist y z := rfl
  have hf : ∀ x y, edist ((riemannianEDistOf g p x).toReal - c)
      ((riemannianEDistOf g p y).toReal - c) ≤
        (1 : ℝ≥0) * riemannianEDistOf g x y :=
    by
      have hL : LipschitzWith 1 (fun x : M => dist p x - c) := by
        apply LipschitzWith.of_dist_le_mul
        intro x y
        simpa only [dist_sub_right] using (LipschitzWith.dist_right p).dist_le_mul x y
      exact hL
  apply isLaplacianLEDistributionalOn_of_lipschitz_lower_tests g hf
    (isOpen_lt (continuous_riemannianEDist g o) continuous_const)
  intro x hx ψ hψ hm
  have hox : dist o x < R := ENNReal.toReal_lt_of_lt_ofReal hx
  have hpx : s ≤ (riemannianEDistOf g p x).toReal := by
    rw [hd] at hfar ⊢
    have hh := dist_triangle o x p
    rw [dist_comm x p] at hh
    linarith
  obtain ⟨ρ, hρ, heq, hup, _, hlap⟩ :=
    exists_upper_riemannian_distance_support_of_nearby_ricci g hg o p x
      hs hq hox.le hpx hRic
  let θ := fun y => ψ y - (ψ x - ρ x)
  have hθ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ θ x := hψ.sub contMDiffAt_const
  have hcontact : θ x = ρ x := by dsimp only [θ]; ring
  have hle : ∀ᶠ y in 𝓝 x, θ y ≤ ρ y := by
    filter_upwards [hup, hm] with y hy hm
    change (riemannianEDistOf g p x).toReal - c - ψ x ≤
      (riemannianEDistOf g p y).toReal - c - ψ y at hm
    dsimp only [θ]
    linarith
  have hh := Geometry.Topology.laplacian_le_of_smooth_upper_support g hθ hρ hcontact hle
  have hl := Geometry.Topology.laplacian_sub_of_contMDiffAt (LeviCivita g) g hψ
    (contMDiffAt_const (c := ψ x - ρ x))
  change laplacian (LeviCivita g) g θ x = _ at hl
  rw [hl, laplacian_const, sub_zero] at hh
  exact hh.trans hlap
end DifferentialGeometry
