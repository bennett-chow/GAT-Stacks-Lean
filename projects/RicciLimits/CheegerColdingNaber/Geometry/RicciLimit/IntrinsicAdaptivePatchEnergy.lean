/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.AdaptiveCoarsePatch
import CheegerColdingNaber.Geometry.Metric.IntrinsicRealizationExtension
import CheegerColdingNaber.Geometry.Measure.RealizationFinitePatchEnergy

/-! Finite-region energy transplantation constructed from actual target Lipschitz data. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology NNReal ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual source competitors are constructed with finite-region energy control.
Slopes below the sampling scale are unrestricted. The hypotheses concern
only the target function, radius-dependent coarse restrictions, relative
separation of ambient regions, and the original isometric realization. The
global Lipschitz bound does not involve the smallest reference radius. -/
theorem exists_intrinsic_adaptive_patch_energy_transplant
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {ρ : ℝ} (hρ : 0 < ρ)
    {Z ι : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Fintype ι]
    (e : riemannianClosedBallOf g o ρ → Z)
    (he : ∀ x y, edist (e x) (e y) = riemannianEDistOf g (x : M) (y : M))
    {F : Z → ℝ} {A c ξ Rmax : ℝ≥0}
    (hF : LipschitzWith A F) (hc : 0 < c) (hξ : 0 < ξ)
    {S : Set Z} (hS : IsCompact S) (hne : S.Nonempty)
    (hfin : hausdorffEDist (range e) S ≠ ⊤)
    (z : ι → Z) (r R : ι → ℝ) (a K : ι → ℝ≥0)
    (ha : ∀ j, 0 < a j) (hamax : ∀ j, a j ≤ Rmax) (hKA : ∀ j, K j ≤ A)
    (hsmall : ∀ j, hausdorffDist (range e) S ≤ (ξ : ℝ) * a j)
    (hmargin : ∀ j, r j + hausdorffDist (range e) S ≤ R j)
    (hcoarse : ∀ j, ∀ x ∈ S ∩ closedBall (z j) (R j),
      ∀ y ∈ S ∩ closedBall (z j) (R j), (ξ : ℝ) * a j < dist x y →
        |F x - F y| ≤ (K j : ℝ) * dist x y)
    (hsep : ∀ j k, j ≠ k → ∀ x ∈ closedBall (z j) (r j),
      ∀ y ∈ closedBall (z k) (r k),
        (c : ℝ) * ((a j : ℝ) + a k) ≤ dist x y) :
    let C : ℝ≥0 := A + 4 * A * ξ / c
    let ν := (riemannianBallProbability g hg o ρ hρ).map e
    ∃ u : M → ℝ,
      (∀ x y, edist (u x) (u y) ≤ (C : ℝ≥0∞) * riemannianEDistOf g x y) ∧
      (∀ x : riemannianClosedBallOf g o ρ,
        |u x - F (e x)| ≤ 4 * (A : ℝ) * ξ * Rmax) ∧
      (∫ x in riemannianBallOf g o ρ, normGradSqFun g u x ∂riemannianVolumeMeasure I M g) /
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g o ρ) ≤
      (∑ j, (K j : ℝ) ^ 2 * (ν : Measure Z).real (ball (z j) (r j))) +
        (C : ℝ) ^ 2 * (ν : Measure Z).real (⋃ j, ball (z j) (r j))ᶜ := by
  classical
  obtain ⟨G, Gs, hG, hGs, heq, hclose⟩ :=
    hF.exists_adaptive_coarse_patch_transplant hc hξ hS hne hfin z r R a K
      ha hamax hKA hsmall hmargin hcoarse
      (fun j k hjk x hx y hy => hsep j k hjk x hx.2 y hy.2)
  obtain ⟨u, hu, huG⟩ := exists_intrinsic_lipschitz_extension_of_realization g e he hG
  refine ⟨u, hu, fun x => by rw [huG x]; exact hclose (e x), ?_⟩
  have hdis : Pairwise (Disjoint on fun j => ball (z j) (r j)) := by
    intro j k hjk
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hh := hsep j k hjk x (ball_subset_closedBall hx) x (ball_subset_closedBall hy)
    rw [dist_self] at hh
    have hcR : (0 : ℝ) < c := hc
    have haj : (0 : ℝ) < a j := ha j
    have hak : (0 : ℝ) < a k := ha k
    exact (not_le_of_gt (mul_pos hcR (add_pos haj hak))) hh
  apply normalized_energy_le_realization_finite_patches g hg o hρ e he hu
    (fun j => ball (z j) (r j)) (fun _ => isOpen_ball) hdis Gs K
    (fun j => (hGs j).lipschitzOnWith)
  intro j x hx
  rw [huG x]
  exact heq j (e x) ⟨mem_range_self x, ball_subset_closedBall hx⟩
end DifferentialGeometry
