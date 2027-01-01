/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.IntrinsicRadialVirial

import HarmonicMaps.Geometry.Riemannian.LocalSquaredDistance
import HarmonicMaps.Geometry.Riemannian.SquaredDistanceSmoothness
import HarmonicMaps.Geometry.Riemannian.RadialProfiles


import HarmonicMaps.Geometry.Riemannian.UniformNormalWindow

/-! # Uniform geometric windows for actual stationary radial tests -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
open scoped Manifold Topology ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : SmoothRiemannianMetric I M} {n : ℕ} {u : M → Fin n → ℝ}

/-- One explicit geometry-dependent radius supports all compact radial tests
at all interior centers. Compactness and the potential identities are derived. -/
theorem IsIntrinsicDomainStationary.abs_integral_radial_virial_le_on_uniform_ball
    {hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)}
    (h : IsIntrinsicDomainStationary hu) (p : M) {K ι : ℝ}
    (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p (3 / 2),
      ENNReal.ofReal ι ≤ Geometry.Riemannian.framedInjRadius g y)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2) :
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ y ∈ riemannianBallOf g p (3 / 2), ∀ r : ℝ, 0 < r → r ≤ ρ →
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∀ s, 1 / 2 ≤ s → φ s = 0) →
      let f := fun q => (1 / 2 : ℝ) * (riemannianEDistOf g y q).toReal ^ 2
      let η := (riemannianBallOf g y (2 * ρ)).indicator (fun q => φ (f q / r ^ 2))
      let c := fun q => deriv φ (f q / r ^ 2) / r ^ 2
      let V := (riemannianBallOf g y (2 * ρ)).indicator (fun x =>
        (((Module.finrank ℝ E : ℝ) - 2) * φ (f x / r ^ 2) + 2 * c x * f x) *
            weakIntrinsicEnergyDensity hu x -
          2 * c x * ∑ a, (mvfderiv I f x ((hu a).weakGrad x)) ^ 2)
      Integrable V (riemannianVolumeMeasure I M g) ∧
        |∫ x, V x ∂riemannianVolumeMeasure I M g| ≤
          ((Module.finrank ℝ E : ℝ) + 2) * (K ^ 2 * r ^ 2) *
            ∫ x, |η x| * weakIntrinsicEnergyDensity hu x ∂riemannianVolumeMeasure I M g := by
  dsimp only
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  have hgeo := Geometry.Riemannian.NormalCoordinates.squaredDistance_potential_on_uniform_ball
    g p hK hι hinj hsec
  change 0 < ρ ∧ ρ ≤ 1 / 16 ∧ _ at hgeo
  intro y hy r hr hrρ φ hφ hzero
  have hp := (hgeo.2.2 y hy).2
  have hr2ρ : r < 2 * ρ := by linarith [hgeo.1]
  have heik := fun q hq => (hp.2.2 q hq).1
  simp only [gradient_eq_gradFun] at heik
  apply h.abs_integral_radial_virial_le y hp.1 hp.2.1 heik hr hr2ρ φ hφ hzero
  intro q hq v
  have hq2ρ : q ∈ riemannianBallOf g y (2 * ρ) :=
    hq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2 * ρ)).mpr hr2ρ)
  have hb := (hp.2.2 q hq2ρ).2 v
  have hd : (riemannianEDistOf g y q).toReal ≤ r := by
    have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top hq
    rwa [ENNReal.toReal_ofReal hr.le] at hl
  exact hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ ENNReal.toReal_nonneg hr.le).mpr hd) (sq_nonneg K))
    (metric_inner_self_nonneg g q v))

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
