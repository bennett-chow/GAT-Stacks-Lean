/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.UniformNormalWindow
import HarmonicMaps.Analysis.Sobolev.ParametricH1Bounds
import HarmonicMaps.Analysis.Sobolev.OpenIntrinsicEnergy
import HarmonicMaps.Analysis.Sobolev.UniformOpenNormalDisplacementDrop
import HarmonicMaps.QuantitativeStratification.GramPlaneSelection
import HarmonicMaps.QuantitativeStratification.SymmetryScale


/-! # The same original-source Gram plane from actual coordinate symmetry

Outer coordinate symmetry and inner nonsymmetry supply the frame bound. The
retained map-selected plane has score and anchor control and the curved drop
estimate; no flat stationarity of the coordinate pullback is used.
A persistent native nonsymmetry band supplies all half-scale transition windows
for the same selected plane and anchor; its original physical fit is unchanged.
Book: Chapter 4, `e:regularized_energy:coordinate_symmetry_windows`, V203.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators
namespace DeGiorgi

private theorem retained_plane_half_scale_windows
    {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hv : ∀ a, MemW1pWitness 2 (fun z => u z a) Ω)
    (P : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {r ε D : ℝ} {k : ℕ} (hr : 0 < r)
    (hball : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r ⊆ Ω)
    (hscore : weakSymmetryEnergy hv P 0 r < D)
    (hband : ∀ s : ℝ, 63 * r / 128 ≤ s → s ≤ r →
      ¬ IsQuantitativelySymmetric hv (k + 1) ε 0 s) :
    ∀ η : ℝ, 0 ≤ η → η ≤ 1 / 64 →
      let Rplus := (1 + η) * (r / 2)
      let rminus := (1 - η) * (r / 2)
      0 < Rplus ∧ 0 < rminus ∧
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) Rplus ⊆ Ω ∧
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) rminus ⊆ Ω ∧
        weakSymmetryEnergy hv P 0 Rplus < (2 : ℝ) ^ d * D ∧
        ¬ IsQuantitativelySymmetric hv (k + 1) ε 0 rminus := by
  intro η hη hη64
  dsimp only
  have hηr0 : 0 ≤ η * r := mul_nonneg hη hr.le
  have hηr64 : η * r ≤ r / 64 := by
    nlinarith only [mul_le_mul_of_nonneg_right hη64 hr.le]
  have hplus : 0 < (1 + η) * (r / 2) :=
    mul_pos (by linarith only [hη]) (half_pos hr)
  have hminus : 0 < (1 - η) * (r / 2) :=
    mul_pos (by linarith only [hη64]) (half_pos hr)
  have hplus_lower : r / 2 ≤ (1 + η) * (r / 2) := by
    nlinarith only [hηr0]
  have hplus_upper : (1 + η) * (r / 2) ≤ r := by
    nlinarith only [hηr64, hr]
  have hminus_lower : 63 * r / 128 ≤ (1 - η) * (r / 2) := by
    nlinarith only [hηr64]
  have hminus_upper : (1 - η) * (r / 2) ≤ r := by
    nlinarith only [hηr0, hr]
  refine ⟨hplus, hminus, (Metric.ball_subset_ball hplus_upper).trans hball,
    (Metric.ball_subset_ball hminus_upper).trans hball, ?_,
    hband _ hminus_lower hminus_upper⟩
  have hratio : r / ((1 + η) * (r / 2)) ≤ 2 :=
    (div_le_iff₀ hplus).mpr (by linarith only [hplus_lower])
  have hpower : (r / ((1 + η) * (r / 2))) ^ d ≤ (2 : ℝ) ^ d :=
    pow_le_pow_left₀ (div_nonneg hr.le hplus.le) hratio d
  have hscale := weakSymmetryEnergy_le_scale_ratio hv P 0 hplus hplus_upper hball
  have hretained := hscale.trans (mul_le_mul_of_nonneg_right hpower
    (weakSymmetryEnergy_nonneg hv P 0 r))
  exact hretained.trans_lt
    (mul_lt_mul_of_pos_left hscore (pow_pos (by norm_num : (0 : ℝ) < 2) d))

end DeGiorgi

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
/-- Original metric stationarity controls the fit of the same coordinate plane
selected from actual symmetry and nonsymmetry on the geometry-selected chart.
Outer symmetry supplies the radial smallness needed for the frame lower bound. -/
theorem exists_uniform_open_normal_chart_gram_plane_of_symmetry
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
          ∀ {r : ℝ}, 0 < r → 4 * r ≤ ρ → ∀ {k : ℕ}, k < d →
          ∀ {ε δ R : ℝ}, 0 < ε → r ≤ R →
          DeGiorgi.IsQuantitativelySymmetric hv k δ 0 R →
          ¬ DeGiorgi.IsQuantitativelySymmetric hv (k + 1) ε 0 r →
          2 * (R / r) ^ d * δ ≤ ε / 4 →
          ∃ (P : Submodule ℝ E) (z : E), Module.finrank ℝ P = k ∧
            (∀ Q : Submodule ℝ E, Module.finrank ℝ Q = k →
              (∫ y in Metric.ball (0 : E) r, DeGiorgi.weakTangentialEnergyDensity hv P y) ≤
                ∫ y in Metric.ball (0 : E) r, DeGiorgi.weakTangentialEnergyDensity hv Q y) ∧
            z ∈ Pᗮ ∧
            DeGiorgi.weakSymmetryEnergy hv P 0 r < 7 * (R / r) ^ d * δ ∧
            ‖z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (R / r) ^ d * δ * r ^ 2 / ε ∧
            ∀ (_ : IsIntrinsicDomainStationary hu) {Λ : ℝ},
            (∫ q in riemannianBallOf g p 2,
              ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q
                ∂riemannianVolumeMeasure I M g) ≤ Λ →
            ∀ ξ : E, ‖ξ‖ ≤ r →
              let m := (d : ℝ)
              let M₀ := Real.exp ((m + 2) * K ^ 2 * ρ ^ 2 / 2) * ρ ^ (2 - m) * Λ
              r ^ (-m) *
                ((ε * volume.real (Metric.ball (0 : E) r) / (6 * r ^ 2 * ((k : ℝ) + 1))) *
                  Metric.infDist ξ (AffineSubspace.mk' z P : Set E) ^ 2) ≤
                (2 / c) * (2 : ℝ) ^ m * (m / (4 * (1 - (2 : ℝ) ^ (-m)))) *
                  (correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (4 * r) -
                    correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (2 * r)) +
                (8 / (3 * c)) * (46 / 15 : ℝ) ^ 2 * (2 : ℝ) ^ (m - 2) * M₀ * K ^ 4 * r ^ 4 := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  obtain ⟨Ψ, hsrc, htgt, hval, hdiff, hmaps⟩ :=
    exists_uniform_open_normal_chart_displacement_drop g p U hBU hK hι hinj hsec hd x hx
  refine ⟨Ψ, hsrc, htgt, hval, hdiff, ?_⟩
  intro n u hu
  obtain ⟨hv, hgrad, hres⟩ := hmaps hu
  refine ⟨hv, hgrad, ?_⟩
  intro r hr hrρ k hk ε δ R hε hrR houter hn hδ
  obtain ⟨P, z, hP, hmin, hz, hscore, hanchor, hfit⟩ :=
    DeGiorgi.exists_minimizing_affine_plane_of_outer_symmetry hv hk hε hr hrR houter hn hδ
  refine ⟨P, z, hP, hmin, ?_, hscore, ?_, ?_⟩
  · simpa only [sub_zero] using hz
  · simpa only [sub_zero] using hanchor
  · intro h Λ henergy ξ hξ
    exact (mul_le_mul_of_nonneg_left (hfit ξ)
      (Real.rpow_nonneg hr.le (-(d : ℝ)))).trans (hres h henergy hr hrρ ξ hξ).2

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Select one original-source Gram plane from a native nonsymmetry band, and
retain its fit together with every half-scale transition window. The chart is
chosen before the map, the witness before the scales, and the plane and anchor
before every distortion parameter, stationarity witness, energy budget and query.
The physical corrected-energy drop remains exactly `[2r,4r]`. -/
theorem exists_uniform_open_normal_chart_gram_plane_with_transition_windows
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
          ∀ {r : ℝ}, 0 < r → 4 * r ≤ ρ → ∀ {k : ℕ}, k < d →
          ∀ {ε δ R : ℝ}, 0 < ε → r ≤ R →
          DeGiorgi.IsQuantitativelySymmetric hv k δ 0 R →
          (∀ s : ℝ, 63 * r / 128 ≤ s → s ≤ r →
            ¬ DeGiorgi.IsQuantitativelySymmetric hv (k + 1) ε 0 s) →
          2 * (R / r) ^ d * δ ≤ ε / 4 →
          ∃ (P : Submodule ℝ E) (z : E), Module.finrank ℝ P = k ∧
            (∀ Q : Submodule ℝ E, Module.finrank ℝ Q = k →
              (∫ y in Metric.ball (0 : E) r, DeGiorgi.weakTangentialEnergyDensity hv P y) ≤
                ∫ y in Metric.ball (0 : E) r, DeGiorgi.weakTangentialEnergyDensity hv Q y) ∧
            z ∈ Pᗮ ∧
            DeGiorgi.weakSymmetryEnergy hv P 0 r < 7 * (R / r) ^ d * δ ∧
            ‖z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (R / r) ^ d * δ * r ^ 2 / ε ∧
            (∀ η : ℝ, 0 ≤ η → η ≤ 1 / 64 →
              let Rplus := (1 + η) * (r / 2)
              let rminus := (1 - η) * (r / 2)
              0 < Rplus ∧ 0 < rminus ∧
                Metric.ball (0 : E) Rplus ⊆ Ψ.source ∧
                Metric.ball (0 : E) rminus ⊆ Ψ.source ∧
                DeGiorgi.weakSymmetryEnergy hv P 0 Rplus <
                  (2 : ℝ) ^ d * (7 * (R / r) ^ d * δ) ∧
                ¬ DeGiorgi.IsQuantitativelySymmetric hv (k + 1) ε 0 rminus) ∧
            ∀ (_ : IsIntrinsicDomainStationary hu) {Λ : ℝ},
            (∫ q in riemannianBallOf g p 2,
              ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q
                ∂riemannianVolumeMeasure I M g) ≤ Λ →
            ∀ ξ : E, ‖ξ‖ ≤ r →
              let m := (d : ℝ)
              let M₀ := Real.exp ((m + 2) * K ^ 2 * ρ ^ 2 / 2) * ρ ^ (2 - m) * Λ
              r ^ (-m) *
                ((ε * volume.real (Metric.ball (0 : E) r) / (6 * r ^ 2 * ((k : ℝ) + 1))) *
                  Metric.infDist ξ (AffineSubspace.mk' z P : Set E) ^ 2) ≤
                (2 / c) * (2 : ℝ) ^ m * (m / (4 * (1 - (2 : ℝ) ^ (-m)))) *
                  (correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (4 * r) -
                    correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (2 * r)) +
                (8 / (3 * c)) * (46 / 15 : ℝ) ^ 2 * (2 : ℝ) ^ (m - 2) * M₀ * K ^ 4 * r ^ 4 := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  obtain ⟨Ψ, hsrc, htgt, hval, hdiff, hmaps⟩ :=
    exists_uniform_open_normal_chart_gram_plane_of_symmetry
      g p U hBU hK hι hinj hsec hd x hx
  refine ⟨Ψ, hsrc, htgt, hval, hdiff, ?_⟩
  intro n u hu
  obtain ⟨hv, hgrad, hplanes⟩ := hmaps hu
  refine ⟨hv, hgrad, ?_⟩
  intro r hr hrρ k hk ε δ R hε hrR houter hband hδ
  have hn : ¬ DeGiorgi.IsQuantitativelySymmetric hv (k + 1) ε 0 r :=
    hband r (by linarith only [hr]) le_rfl
  obtain ⟨P, z, hP, hmin, hz, hscore, hanchor, hfit⟩ :=
    hplanes hr hrρ hk hε hrR houter hn hδ
  refine ⟨P, z, hP, hmin, hz, hscore, hanchor, ?_, hfit⟩
  exact DeGiorgi.retained_plane_half_scale_windows hv P hr
    ((Metric.ball_subset_ball hrR).trans houter.2.1) hscore hband

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
