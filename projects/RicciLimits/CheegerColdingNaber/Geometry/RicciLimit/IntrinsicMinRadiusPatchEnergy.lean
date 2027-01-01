/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.IntrinsicAdaptivePatchEnergy
import CheegerColdingNaber.Topology.MetricSpace.MinRadiusSeparation

/-! Actual energy transplantation with minimum-radius separation and explicit scale loss. -/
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

/-- Minimum-radius separation and a common positive scale ratio suffice
for actual source transplantation. The distortion explicitly includes the
ratio loss; the stronger fixed sum-gap covering assertion is unnecessary. -/
theorem exists_intrinsic_min_radius_patch_energy_transplant
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (o : M) {ρ : ℝ} (hρ : 0 < ρ)
    {Z ι : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Fintype ι]
    (e : riemannianClosedBallOf g o ρ → Z)
    (he : ∀ x y, edist (e x) (e y) = riemannianEDistOf g (x : M) (y : M))
    {F : Z → ℝ} {A c β ξ Rmax : ℝ≥0}
    (hF : LipschitzWith A F) (hc : 0 < c) (hβ : 0 < β) (hξ : 0 < ξ)
    {S : Set Z} (hS : IsCompact S) (hne : S.Nonempty)
    (hfin : hausdorffEDist (range e) S ≠ ⊤)
    (z : ι → Z) (r R : ι → ℝ) (a K : ι → ℝ≥0)
    (ha : ∀ j, 0 < a j) (hamax : ∀ j, a j ≤ Rmax)
    (halower : ∀ j, β * Rmax ≤ a j) (hKA : ∀ j, K j ≤ A)
    (hsmall : ∀ j, hausdorffDist (range e) S ≤ (ξ : ℝ) * a j)
    (hmargin : ∀ j, r j + hausdorffDist (range e) S ≤ R j)
    (hcoarse : ∀ j, ∀ x ∈ S ∩ closedBall (z j) (R j),
      ∀ y ∈ S ∩ closedBall (z j) (R j), (ξ : ℝ) * a j < dist x y →
        |F x - F y| ≤ (K j : ℝ) * dist x y)
    (hsep : ∀ j k, j ≠ k → ∀ x ∈ closedBall (z j) (r j),
      ∀ y ∈ closedBall (z k) (r k),
        (c : ℝ) * min (a j : ℝ) (a k) ≤ dist x y) :
    let C : ℝ≥0 := A + 8 * A * ξ / (c * β)
    let ν := (riemannianBallProbability g hg o ρ hρ).map e
    ∃ u : M → ℝ,
      (∀ x y, edist (u x) (u y) ≤ (C : ℝ≥0∞) * riemannianEDistOf g x y) ∧
      (∀ x : riemannianClosedBallOf g o ρ,
        |u x - F (e x)| ≤ 4 * (A : ℝ) * ξ * Rmax) ∧
      (∫ x in riemannianBallOf g o ρ, normGradSqFun g u x ∂riemannianVolumeMeasure I M g) /
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g o ρ) ≤
      (∑ j, (K j : ℝ) ^ 2 * (ν : Measure Z).real (ball (z j) (r j))) +
        (C : ℝ) ^ 2 * (ν : Measure Z).real (⋃ j, ball (z j) (r j))ᶜ := by
  have hrel := Metric.separation_sum_of_min_radius
    (fun j => closedBall (z j) (r j)) (fun j => (a j : ℝ)) hc.le hβ.le
    (fun j => show (β : ℝ) * Rmax ≤ a j from halower j)
    (fun j => show (a j : ℝ) ≤ Rmax from hamax j) hsep
  have heq : A + 4 * A * ξ / (c * β / 2) = A + 8 * A * ξ / (c * β) := by
    apply NNReal.eq
    simp only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat]
    have hcR : (0 : ℝ) < c := hc
    have hβR : (0 : ℝ) < β := hβ
    field_simp
    ring
  have hh := exists_intrinsic_adaptive_patch_energy_transplant g hg o hρ e he hF
    (c := c * β / 2) (by positivity) hξ hS hne hfin z r R a K ha hamax hKA
    hsmall hmargin hcoarse
    (by
      intro j k hjk x hx y hy
      simpa only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat] using!
        hrel j k hjk x hx y hy)
  simpa only [heq] using hh
end DifferentialGeometry
