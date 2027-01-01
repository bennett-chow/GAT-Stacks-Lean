/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.UniformOpenNormalGramSymmetry
import HarmonicMaps.Geometry.JonesBetaPointwiseError
import HarmonicMaps.Geometry.Riemannian.OpenNormalChartMeasure
import HarmonicMaps.MeasureTheory.Average

/-! # Retained native Gram planes and original arbitrary-measure fits

The same geometric chart, original weak witness, minimizing plane and normal
anchor precede every sampling measure and measurable subset. -/

open Set Metric MeasureTheory Module
open scoped ENNReal
noncomputable section
namespace DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Exact normalization with the literal Euclidean unit-ball volume. -/
private theorem normalized_gram_coefficient_eq
    {r : ℝ} (hr : 0 < r) (ε : ℝ) (k : ℕ) :
    r ^ (-(d : ℝ)) *
        (ε * volume.real (ball (0 : E) r) / (6 * r ^ 2 * ((k : ℝ) + 1))) =
      (ε * volume.real (ball (0 : E) 1) / (6 * ((k : ℝ) + 1))) / r ^ 2 := by
  have hvol : volume.real (ball (0 : E) r) =
      r ^ d * volume.real (ball (0 : E) 1) := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos volume 0 hr,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
    rfl
  rw [hvol, Real.rpow_neg hr.le, Real.rpow_natCast]
  field_simp

end DeGiorgi
end


/-! # The actual selected normal-coordinate plane against arbitrary measures

Outer coordinate symmetry and inner nonsymmetry supply the frame bound. The
retained map-selected plane has score and anchor control and the curved drop
estimate; no flat stationarity of the coordinate pullback is used.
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
/-- Original metric stationarity controls the fit of the same coordinate plane
selected from actual symmetry and nonsymmetry on the geometry-selected chart.
Outer symmetry supplies the radial smallness needed for the frame lower bound. -/
theorem exists_uniform_open_normal_chart_gram_plane_beta_of_symmetry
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
            let m := (d : ℝ)
            let M₀ := Real.exp ((m + 2) * K ^ 2 * ρ ^ 2 / 2) * ρ ^ (2 - m) * Λ
            let C := ε * volume.real (Metric.ball (0 : E) 1) / (6 * ((k : ℝ) + 1))
            let D := (2 / c) * (2 : ℝ) ^ m * (m / (4 * (1 - (2 : ℝ) ^ (-m))))
            let b := (8 / (3 * c)) * (46 / 15 : ℝ) ^ 2 * (2 : ℝ) ^ (m - 2) *
              M₀ * K ^ 4 * r ^ 4
            ∀ μ : Measure E,
              (μ.jonesBetaSq k 0 r ≤ (ENNReal.ofReal r)⁻¹ ^ (k + 2) *
                ∫⁻ ξ in Metric.ball (0 : E) r,
                  ENNReal.ofReal (Metric.infDist ξ (AffineSubspace.mk' z P : Set E) ^ 2) ∂μ) ∧
              ((ENNReal.ofReal r)⁻¹ ^ (k + 2) *
                (∫⁻ ξ in Metric.ball (0 : E) r,
                  ENNReal.ofReal (Metric.infDist ξ (AffineSubspace.mk' z P : Set E) ^ 2) ∂μ) ≤
                (ENNReal.ofReal r)⁻¹ ^ k * ENNReal.ofReal (C⁻¹) *
                  (ENNReal.ofReal D *
                    (∫⁻ ξ in Metric.ball (0 : E) r,
                      ENNReal.ofReal (correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (4 * r) -
                        correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (2 * r)) ∂μ) +
                    ENNReal.ofReal b * μ (Metric.ball (0 : E) r))) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  obtain ⟨Ψ, hsrc, htgt, hval, hdiff, hmaps⟩ :=
    exists_uniform_open_normal_chart_gram_plane_of_symmetry g p U hBU hK hι hinj hsec hd x hx
  refine ⟨Ψ, hsrc, htgt, hval, hdiff, ?_⟩
  intro n u hu
  obtain ⟨hv, hgrad, hplanes⟩ := hmaps hu
  refine ⟨hv, hgrad, ?_⟩
  intro r hr hrρ k hk ε δ R hε hrR houter hn hδ
  obtain ⟨P, z, hP, hmin, hz, hscore, hanchor, hfit⟩ :=
    hplanes hr hrρ hk hε hrR houter hn hδ
  refine ⟨P, z, hP, hmin, hz, hscore, hanchor, ?_⟩
  intro h Λ henergy μ
  let C := ε * volume.real (Metric.ball (0 : E) 1) / (6 * ((k : ℝ) + 1))
  have hV : 0 < volume.real (Metric.ball (0 : E) 1) := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 (by norm_num : (0 : ℝ) < 1)).ne'
    (measure_ball_lt_top (μ := (volume : Measure E))).ne
  have hC : 0 < C := by dsimp only [C]; positivity
  have hD : 0 ≤ (2 / (159 / 160 : ℝ) ^ d) * (2 : ℝ) ^ (d : ℝ) *
      ((d : ℝ) / (4 * (1 - (2 : ℝ) ^ (-(d : ℝ))))) := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hp : (2 : ℝ) ^ (-(d : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hd')
    positivity
  have hpoint (ξ : E) (hξ : ξ ∈ Metric.ball (0 : E) r) :=
    hfit h henergy ξ (show ‖ξ‖ ≤ r from (show ‖ξ‖ < r by
      simpa only [Metric.mem_ball, dist_zero_right] using hξ).le)
  have hnormalized (ξ : E) (hξ : ξ ∈ Metric.ball (0 : E) r) := hpoint ξ hξ
  simp only [← mul_assoc, DeGiorgi.normalized_gram_coefficient_eq hr ε k] at hnormalized
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  let M₀ := Real.exp (((d : ℝ) + 2) * K ^ 2 * ρ ^ 2 / 2) * ρ ^ (2 - (d : ℝ)) * Λ
  let b := (8 / (3 * (159 / 160 : ℝ) ^ d)) * (46 / 15 : ℝ) ^ 2 *
    (2 : ℝ) ^ ((d : ℝ) - 2) * M₀ * K ^ 4 * r ^ 4
  have hfitμ := μ.normalized_affine_fit_le_of_pointwise k 0 hr (b := b)
    (AffineSubspace.mk' z P) hC hD
    (fun ξ => correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (4 * r) -
      correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (2 * r))
    (fun ξ hξ => by
      convert hnormalized ξ hξ using 1 <;> dsimp only [C, b, M₀, ρ] <;> ring)
  refine ⟨μ.jonesBetaSq_le_affine_competitor k 0 r (AffineSubspace.mk' z P)
    (AffineSubspace.mk'_nonempty z P) ?_, hfitμ⟩
  rw [AffineSubspace.direction_mk']
  exact hP

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end


/-! # The retained plane for a measure on the original metric ball

The fitting measure is the explicit inverse-chart image of the whole original
metric ball. Its mass and drop integral are controlled on the original source.
The same plane is selected before the measure; no flat stationarity is used.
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
/-- Original metric stationarity controls the fit of the same coordinate plane
selected from actual symmetry and nonsymmetry on the geometry-selected chart.
Outer symmetry supplies the radial smallness needed for the frame lower bound. -/
theorem exists_uniform_open_normal_chart_gram_plane_beta_for_original_measure_of_symmetry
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
            let m := (d : ℝ)
            let M₀ := Real.exp ((m + 2) * K ^ 2 * ρ ^ 2 / 2) * ρ ^ (2 - m) * Λ
            let C := ε * volume.real (Metric.ball (0 : E) 1) / (6 * ((k : ℝ) + 1))
            let D := (2 / c) * (2 : ℝ) ^ m * (m / (4 * (1 - (2 : ℝ) ^ (-m))))
            let b := (8 / (3 * c)) * (46 / 15 : ℝ) ^ 2 * (2 : ℝ) ^ (m - 2) *
              M₀ * K ^ 4 * r ^ 4
            ∀ ν : Measure U,
              let B := (Subtype.val : U → M) ⁻¹' riemannianBallOf g x.val r
              let μ := (ν.restrict B).map Ψ.symm
              (μ.jonesBetaSq k 0 r ≤ (ENNReal.ofReal r)⁻¹ ^ (k + 2) *
                ∫⁻ ξ in Metric.ball (0 : E) r,
                  ENNReal.ofReal (Metric.infDist ξ (AffineSubspace.mk' z P : Set E) ^ 2) ∂μ) ∧
              ((ENNReal.ofReal r)⁻¹ ^ (k + 2) *
                (∫⁻ ξ in Metric.ball (0 : E) r,
                  ENNReal.ofReal (Metric.infDist ξ (AffineSubspace.mk' z P : Set E) ^ 2) ∂μ) ≤
                (ENNReal.ofReal r)⁻¹ ^ k * ENNReal.ofReal (C⁻¹) *
                  (ENNReal.ofReal D *
                    (∫⁻ q in B,
                      ENNReal.ofReal (correctedIntrinsicDirichletEnergy hu q K (4 * r) -
                        correctedIntrinsicDirichletEnergy hu q K (2 * r)) ∂ν) +
                    ENNReal.ofReal b * ν B)) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  obtain ⟨Ψ, hsrc, htgt, hval, hdiff, hmaps⟩ :=
    exists_uniform_open_normal_chart_gram_plane_beta_of_symmetry g p U hBU hK hι hinj hsec hd x hx
  refine ⟨Ψ, hsrc, htgt, hval, hdiff, ?_⟩
  intro n u hu
  obtain ⟨hv, hgrad, hplanes⟩ := hmaps hu
  refine ⟨hv, hgrad, ?_⟩
  intro r hr hrρ k hk ε δ R hε hrR houter hn hδ
  obtain ⟨P, z, hP, hmin, hz, hscore, hanchor, hfit⟩ :=
    hplanes hr hrρ hk hε hrR houter hn hδ
  refine ⟨P, z, hP, hmin, hz, hscore, hanchor, ?_⟩
  intro h Λ henergy ν
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  let B := (Subtype.val : U → M) ⁻¹' riemannianBallOf g x.val r
  let μ := (ν.restrict B).map Ψ.symm
  have hrR : r ≤ 2 * ρ := by change 4 * r ≤ ρ at hrρ; linarith
  obtain ⟨hmass, _, hintegral⟩ :=
    map_restrict_open_normal_ball g x.val U hrR Ψ hsrc htgt hval ν
  obtain ⟨hbeta, hplane⟩ := hfit h henergy μ
  refine ⟨hbeta, hplane.trans ?_⟩
  apply mul_le_mul_right
  apply add_le_add
  · apply mul_le_mul_right
    exact hintegral (fun q => ENNReal.ofReal
      (correctedIntrinsicDirichletEnergy hu q K (4 * r) -
        correctedIntrinsicDirichletEnergy hu q K (2 * r)))
  · exact le_of_eq (congrArg (fun t => _ * t) hmass)

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end

open Set Metric MeasureTheory Filter
open scoped ENNReal
noncomputable section

private theorem unnormalize_native_fit {r : ℝ} (hr : 0 < r) (k : ℕ)
    (I J : ℝ≥0∞)
    (h : (ENNReal.ofReal r)⁻¹ ^ (k + 2) * I ≤ (ENNReal.ofReal r)⁻¹ ^ k * J) :
    I ≤ ENNReal.ofReal r ^ 2 * J := by
  let t := ENNReal.ofReal r
  have ht : t ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hr
  have htop : t ≠ ⊤ := ENNReal.ofReal_ne_top
  have hh := mul_le_mul_right h (t ^ (k + 2))
  have hleft : t ^ (k + 2) * (t⁻¹ ^ (k + 2) * I) = I := by
    rw [← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel ht htop, one_pow, one_mul]
  have hright : t ^ (k + 2) * (t⁻¹ ^ k * J) = t ^ 2 * J := by
    calc
      _ = (t * t⁻¹) ^ k * (t ^ 2 * J) := by
        rw [pow_add, mul_pow]
        ring
      _ = _ := by rw [ENNReal.mul_inv_cancel ht htop, one_pow, one_mul]
  change t ^ (k + 2) * (t⁻¹ ^ (k + 2) * I) ≤ t ^ (k + 2) * (t⁻¹ ^ k * J) at hh
  rw [hleft, hright] at hh
  exact hh

open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology

section Restriction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [MeasurableSpace N] [BorelSpace N]

/-- The private restriction mechanism consumes the existing normalized estimate
for every original measure. Its hypotheses retain the actual inverse on the
sampling ball; they do not assume an unnormalized subset fit. -/
private theorem native_subset_fit_of_normalized_original_fit
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E N ∞) (B : Set N)
    (hB : MeasurableSet B) (hBt : B ⊆ Ψ.target)
    {r : ℝ} (hr : 0 < r) (k : ℕ)
    (hInv : ∀ q ∈ B, Ψ.symm q ∈ Metric.ball (0 : E) r)
    (L : AffineSubspace ℝ E) (C D b : ℝ) (f : N → ℝ≥0∞)
    (hfit : ∀ ν : Measure N,
      let μ := (ν.restrict B).map Ψ.symm
      (ENNReal.ofReal r)⁻¹ ^ (k + 2) *
          (∫⁻ ξ in Metric.ball (0 : E) r,
            ENNReal.ofReal (Metric.infDist ξ (L : Set E) ^ 2) ∂μ) ≤
        (ENNReal.ofReal r)⁻¹ ^ k * ENNReal.ofReal (C⁻¹) *
          (ENNReal.ofReal D * (∫⁻ q in B, f q ∂ν) + ENNReal.ofReal b * ν B))
    (ν : Measure N) (S : Set N) (hS : MeasurableSet S) (hSB : S ⊆ B) :
    (∫⁻ q in S, ENNReal.ofReal (Metric.infDist (Ψ.symm q) (L : Set E) ^ 2) ∂ν) ≤
      ENNReal.ofReal (r ^ 2 * C⁻¹) *
        (ENNReal.ofReal D * (∫⁻ q in S, f q ∂ν) + ENNReal.ofReal b * ν S) := by
  have hrestrict : (ν.restrict S).restrict B = ν.restrict S := by
    rw [Measure.restrict_restrict hB, Set.inter_eq_right.mpr hSB]
  have hmass : (ν.restrict S) B = ν S := by
    rw [Measure.restrict_apply hB, Set.inter_eq_right.mpr hSB]
  have hinv : AEMeasurable Ψ.symm (ν.restrict S) :=
    (Ψ.contMDiffOn_invFun.continuousOn.mono (hSB.trans hBt)).aemeasurable hS
  let μ := (ν.restrict S).map Ψ.symm
  have hconcentrated : μ.restrict (Metric.ball (0 : E) r) = μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply (MeasureTheory.ae_map_iff hinv measurableSet_ball).mpr
    filter_upwards [ae_restrict_mem (μ := ν) hS] with q hq
    exact hInv q (hSB hq)
  have hf : Measurable (fun ξ : E => ENNReal.ofReal (Metric.infDist ξ (L : Set E) ^ 2)) :=
    ((continuous_infDist_pt (L : Set E)).pow 2).measurable.ennreal_ofReal
  have hidentity :
      (∫⁻ ξ in Metric.ball (0 : E) r,
        ENNReal.ofReal (Metric.infDist ξ (L : Set E) ^ 2) ∂μ) =
      ∫⁻ q in S, ENNReal.ofReal (Metric.infDist (Ψ.symm q) (L : Set E) ^ 2) ∂ν := by
    rw [hconcentrated]
    exact lintegral_map' hf.aemeasurable hinv
  have hh := hfit (ν.restrict S)
  dsimp only at hh
  simp only [hrestrict, hmass] at hh
  change (ENNReal.ofReal r)⁻¹ ^ (k + 2) *
      (∫⁻ ξ in Metric.ball (0 : E) r,
        ENNReal.ofReal (Metric.infDist ξ (L : Set E) ^ 2) ∂μ) ≤ _ at hh
  rw [hidentity, mul_assoc] at hh
  have hu := unnormalize_native_fit hr k _ _ hh
  calc
    _ ≤ ENNReal.ofReal r ^ 2 * (ENNReal.ofReal (C⁻¹) *
        (ENNReal.ofReal D * (∫⁻ q in S, f q ∂ν) + ENNReal.ofReal b * ν S)) := hu
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_pow hr.le,
        ← ENNReal.ofReal_mul (sq_nonneg r)]

end Restriction

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped NNReal BigOperators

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
/-- The original arbitrary-measure Gram producer supplies the unnormalized
fit on every measurable subset of its physical ball, for the same retained
chart, weak witness, minimizing plane and anchor. The sampling measure and
subset are quantified after that plane and after the original energy budget. -/
theorem exists_uniform_open_normal_chart_gram_plane_subset_fit_of_symmetry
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
            let m := (d : ℝ)
            let M₀ := Real.exp ((m + 2) * K ^ 2 * ρ ^ 2 / 2) * ρ ^ (2 - m) * Λ
            let C := ε * volume.real (Metric.ball (0 : E) 1) / (6 * ((k : ℝ) + 1))
            let D := (2 / c) * (2 : ℝ) ^ m * (m / (4 * (1 - (2 : ℝ) ^ (-m))))
            let E₀ := (8 / (3 * c)) * (46 / 15 : ℝ) ^ 2 * (2 : ℝ) ^ (m - 2)
            ∀ (ν : Measure U) (S : Set U), MeasurableSet S →
              S ⊆ (Subtype.val : U → M) ⁻¹' riemannianBallOf g x.val r →
              (∫⁻ q in S,
                ENNReal.ofReal (Metric.infDist (Ψ.symm q)
                  (AffineSubspace.mk' z P : Set E) ^ 2) ∂ν) ≤
                ENNReal.ofReal ((C⁻¹ * D) * r ^ 2) *
                    (∫⁻ q in S, ENNReal.ofReal
                      (correctedIntrinsicDirichletEnergy hu q K (4 * r) -
                        correctedIntrinsicDirichletEnergy hu q K (2 * r)) ∂ν) +
                  ENNReal.ofReal ((C⁻¹ * E₀) * M₀ * K ^ 4 * r ^ 6) * ν S := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  obtain ⟨Ψ, hsrc, htgt, hval, hdiff, hmaps⟩ :=
    exists_uniform_open_normal_chart_gram_plane_beta_for_original_measure_of_symmetry
      g p U hBU hK hι hinj hsec hd x hx
  refine ⟨Ψ, hsrc, htgt, hval, hdiff, ?_⟩
  intro n u hu
  obtain ⟨hv, hgrad, hplanes⟩ := hmaps hu
  refine ⟨hv, hgrad, ?_⟩
  intro r hr hrρ k hk ε δ R hε hrR houter hn hδ
  obtain ⟨P, z, hP, hmin, hz, hscore, hanchor, hfit⟩ :=
    hplanes hr hrρ hk hε hrR houter hn hδ
  refine ⟨P, z, hP, hmin, hz, hscore, hanchor, ?_⟩
  intro h Λ henergy ν S hS hSB
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  let c := (159 / 160 : ℝ) ^ d
  let m := (d : ℝ)
  let M₀ := Real.exp ((m + 2) * K ^ 2 * ρ ^ 2 / 2) * ρ ^ (2 - m) * Λ
  let C := ε * volume.real (Metric.ball (0 : E) 1) / (6 * ((k : ℝ) + 1))
  let D := (2 / c) * (2 : ℝ) ^ m * (m / (4 * (1 - (2 : ℝ) ^ (-m))))
  let E₀ := (8 / (3 * c)) * (46 / 15 : ℝ) ^ 2 * (2 : ℝ) ^ (m - 2)
  let b := E₀ * M₀ * K ^ 4 * r ^ 4
  let B := (Subtype.val : U → M) ⁻¹' riemannianBallOf g x.val r
  have hrρ' : r ≤ 2 * ρ := by change 4 * r ≤ ρ at hrρ; linarith
  have hB : MeasurableSet B :=
    ((isOpen_lt (continuous_riemannianEDist g x.val) continuous_const).preimage
      continuous_subtype_val).measurableSet
  have hBt : B ⊆ Ψ.target := by
    intro q hq
    rw [htgt]
    exact riemannianBallOf_mono g x.val hrρ' hq
  have hInv (q : U) (hq : q ∈ B) : Ψ.symm q ∈ Metric.ball (0 : E) r := by
    rw [Metric.mem_ball, dist_zero_right,
      norm_symm_eq_riemannianEDist_of_open_normal_chart g x.val U Ψ hsrc hval (hBt hq)]
    exact ENNReal.toReal_lt_of_lt_ofReal hq
  have hh := native_subset_fit_of_normalized_original_fit Ψ B hB hBt hr k hInv
    (AffineSubspace.mk' z P) C D b
    (fun q => ENNReal.ofReal (correctedIntrinsicDirichletEnergy hu q K (4 * r) -
      correctedIntrinsicDirichletEnergy hu q K (2 * r)))
    (fun η => (hfit h henergy η).2) ν S hS hSB
  have hV : 0 < volume.real (Metric.ball (0 : E) 1) := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 (by norm_num : (0 : ℝ) < 1)).ne'
    (measure_ball_lt_top (μ := (volume : Measure E))).ne
  have hC : 0 < C := by dsimp only [C]; positivity
  have hcoef : 0 ≤ r ^ 2 * C⁻¹ := mul_nonneg (sq_nonneg r) (inv_nonneg.mpr hC.le)
  have hdropcoef : r ^ 2 * C⁻¹ * D = (C⁻¹ * D) * r ^ 2 := by ring
  have herrorcoef : r ^ 2 * C⁻¹ * b = (C⁻¹ * E₀) * M₀ * K ^ 4 * r ^ 6 := by
    dsimp only [b]
    ring
  apply hh.trans_eq
  rw [mul_add]
  congr 1
  · rw [← mul_assoc, ← ENNReal.ofReal_mul hcoef, hdropcoef]
  · rw [← mul_assoc, ← ENNReal.ofReal_mul hcoef, herrorcoef]

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

end
