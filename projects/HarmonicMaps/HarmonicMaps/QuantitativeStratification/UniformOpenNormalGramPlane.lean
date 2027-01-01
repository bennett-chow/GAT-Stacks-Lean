/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.UniformNormalWindow
import HarmonicMaps.Analysis.Sobolev.ParametricH1Bounds
import HarmonicMaps.Analysis.Sobolev.OpenIntrinsicEnergy
import HarmonicMaps.Analysis.Sobolev.UniformOpenIntrinsicEnergy
import HarmonicMaps.QuantitativeStratification.GramPlaneSelection

import HarmonicMaps.Analysis.Sobolev.UniformOpenNormalDisplacementDrop

/-! # Map-selected planes in one original-source normal chart

Use the actual coordinate weak differential to select one affine plane per
radius, before every comparison point. Stationarity is on the original metric
domain; the coordinate map is not assumed to be flat stationary.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {d : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
local notation "E" => EuclideanSpace ℝ (Fin d)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- One original-source chart and coordinate H1 witness select an affine plane
at each radius from a genuine frame-energy lower bound. The same plane retains
Gram minimality, orthogonality and coercivity, and its normalized coordinate
distance is controlled by the shifted intrinsic drop and quartic curvature error.
The frame lower bound is an explicit input, not a proved consequence of symmetry. -/
theorem exists_uniform_open_normal_chart_gram_plane
    (g : SmoothRiemannianMetric I M) (p : M)
    (U : TopologicalSpace.Opens M) (hBU : riemannianBallOf g p 2 ⊆ U)
    {K ι : ℝ} (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ z ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g z)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (hd : 0 < d) (x : U) (hx : x.val ∈ riemannianBallOf g p 1) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    let c := (159 / 160 : ℝ) ^ d
    ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞,
      Ψ.source = Metric.ball (0 : E) (2 * ρ) ∧
      Ψ.target = Subtype.val ⁻¹' riemannianBallOf g x (2 * ρ) ∧
      (∀ z ∈ Ψ.source, (Ψ z : M) = framedExpMap g x z) ∧
      (∀ z ∈ Ψ.source, mfderiv 𝓘(ℝ, E) I Ψ z =
        mfderiv 𝓘(ℝ, E) I (framedExpMap g x) z) ∧
      ∀ {n : ℕ} {u : U → EuclideanSpace ℝ (Fin n)}
        (hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun q => u q a)),
        ∃ hv : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψ z) a) Ψ.source,
          (∀ a z i, (hv a).weakGrad z i = (g.restrictOpen U).inner (Ψ z)
            ((hu a).weakGrad (Ψ z)) (mfderiv 𝓘(ℝ, E) I Ψ z (EuclideanSpace.single i 1))) ∧
          ∀ {r : ℝ}, 0 < r → 4 * r ≤ ρ → ∀ {k : ℕ}, k < d → ∀ α : ℝ≥0,
          (∀ w : Fin (k + 1) → E, Orthonormal ℝ w →
            (α : ℝ) ≤ ∑ i, ∫ z in Metric.ball (0 : E) r,
              ‖DeGiorgi.weakDifferential hv z (w i)‖ ^ 2) →
          ∃ (P : Submodule ℝ E) (z : E), Module.finrank ℝ P = k ∧
            (∀ Q : Submodule ℝ E, Module.finrank ℝ Q = k →
              (∫ y in Metric.ball (0 : E) r, DeGiorgi.weakTangentialEnergyDensity hv P y) ≤
                ∫ y in Metric.ball (0 : E) r, DeGiorgi.weakTangentialEnergyDensity hv Q y) ∧
            (∀ v ∈ P, ∀ w ∈ Pᗮ,
              (∫ y in Metric.ball (0 : E) r,
                inner ℝ (DeGiorgi.weakDifferential hv y v)
                  (DeGiorgi.weakDifferential hv y w)) = 0) ∧
            (∀ v ∈ Pᗮ, ((α : ℝ) / ((k : ℝ) + 1)) * ‖v‖ ^ 2 ≤
              ∫ y in Metric.ball (0 : E) r, ‖DeGiorgi.weakDifferential hv y v‖ ^ 2) ∧
            z ∈ Pᗮ ∧
            (∀ ξ : E, ((α : ℝ) / ((k : ℝ) + 1)) *
              Metric.infDist ξ (AffineSubspace.mk' z P : Set E) ^ 2 ≤
                ∫ y in Metric.ball (0 : E) r, ‖DeGiorgi.weakDifferential hv y (ξ - y)‖ ^ 2) ∧
            ∀ (_ : IsIntrinsicDomainStationary hu) {Λ : ℝ},
            (∫ q in riemannianBallOf g p 2,
              ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q
                ∂riemannianVolumeMeasure I M g) ≤ Λ →
            ∀ ξ : E, ‖ξ‖ ≤ r →
              let m := (d : ℝ)
              let M₀ := Real.exp ((m + 2) * K ^ 2 * ρ ^ 2 / 2) * ρ ^ (2 - m) * Λ
              r ^ (-m) * (((α : ℝ) / ((k : ℝ) + 1)) *
                Metric.infDist ξ (AffineSubspace.mk' z P : Set E) ^ 2) ≤
                (2 / c) * (2 : ℝ) ^ m * (m / (4 * (1 - (2 : ℝ) ^ (-m)))) *
                  (correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (4 * r) -
                    correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (2 * r)) +
                (8 / (3 * c)) * (46 / 15 : ℝ) ^ 2 * (2 : ℝ) ^ (m - 2) * M₀ * K ^ 4 * r ^ 4 := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  obtain ⟨Ψ, hsrc, htgt, hval, hdiff, hmaps⟩ :=
    exists_uniform_open_normal_chart_displacement_drop g p U hBU hK hι hinj hsec hd x hx
  refine ⟨Ψ, hsrc, htgt, hval, hdiff, ?_⟩
  intro n u hu
  obtain ⟨hv, hgrad, hres⟩ := hmaps hu
  refine ⟨hv, hgrad, ?_⟩
  intro r hr hrρ k hk α hframe
  have hball : Metric.ball (0 : E) r ⊆ Ψ.source := by
    rw [hsrc]
    exact Metric.ball_subset_ball (by linarith : r ≤ 2 * ρ)
  obtain ⟨P, z, hP, hmin, horth, hnormal, hz, _, hfit⟩ :=
    DeGiorgi.exists_minimizing_affine_plane_of_directional_energy_lower_bound
      hv 0 r hball hk α hframe
  refine ⟨P, z, hP, hmin, horth, hnormal, ?_, hfit, ?_⟩
  · simpa only [sub_zero] using hz
  · intro h Λ henergy ξ hξ
    exact (mul_le_mul_of_nonneg_left (hfit ξ)
      (Real.rpow_nonneg hr.le (-(d : ℝ)))).trans (hres h henergy hr hrρ ξ hξ).2

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
