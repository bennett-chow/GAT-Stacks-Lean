/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.JonesBetaScaling
import HarmonicMaps.QuantitativeStratification.UniformOpenNormalGramBeta
import HarmonicMaps.QuantitativeStratification.SymmetryScaling

/-! # Transport of the retained plane estimate under physical rescaling -/
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal Pointwise
namespace MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem rescaled_affine_fit_le (μ : Measure E) (k : ℕ)
    {t : ℝ} (ht : 0 < t) (s : ℝ) (L : AffineSubspace ℝ E)
    (C D b : ℝ≥0∞) (f : E → ℝ≥0∞)
    (hfit : (ENNReal.ofReal (t * s))⁻¹ ^ (k + 2) *
        (∫⁻ y in ball (0 : E) (t * s), ENNReal.ofReal (infDist y (L : Set E) ^ 2) ∂μ) ≤
      (ENNReal.ofReal (t * s))⁻¹ ^ k * C *
        (D * (∫⁻ y in ball (0 : E) (t * s), f y ∂μ) +
          b * μ (ball (0 : E) (t * s)))) :
    let μt := (ENNReal.ofReal t)⁻¹ ^ k • μ.map (fun y => t⁻¹ • y)
    (ENNReal.ofReal s)⁻¹ ^ (k + 2) *
        (∫⁻ y in ball (0 : E) s,
          ENNReal.ofReal (infDist y ((t⁻¹ • L : AffineSubspace ℝ E) : Set E) ^ 2) ∂μt) ≤
      (ENNReal.ofReal s)⁻¹ ^ k * C *
        (D * (∫⁻ y in ball (0 : E) s, f (t • y) ∂μt) +
          b * μt (ball (0 : E) s)) := by
  dsimp only
  rw [μ.normalized_affine_fit_rescale k ht s L]
  have hf := μ.setLIntegral_rescale_ball k ht s (fun y => f (t • y))
  simp only [smul_smul, mul_inv_cancel₀ ht.ne', one_smul] at hf
  have hm := μ.setLIntegral_rescale_ball k ht s (fun _ => 1)
  simp only [lintegral_one, Measure.restrict_apply_univ] at hm
  rw [hf, hm]
  convert hfit using 1
  rw [ENNReal.ofReal_mul ht.le,
    ENNReal.mul_inv (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr ht))
      (Or.inl ENNReal.ofReal_ne_top), mul_pow]
  simp only [mul_add]
  ac_rfl

end MeasureTheory
end

/-! # Physical-scale fitting for the original curved-source map -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators Pointwise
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
/-- Exact physical rescaling retains the original chart, weak-gradient witness and
map-selected Gram plane. Drop radii stay physical and the curvature error
continues to multiply the fitting mass. -/
theorem exists_uniform_open_normal_chart_rescaled_gram_plane_beta_of_symmetry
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
          ∀ {t : ℝ} (ht : 0 < t),
          let hvt := fun a => (hv a).compAddSmul (0 : E) ht.ne'
          ∀ {r : ℝ}, 0 < r → 4 * (t * r) ≤ ρ → ∀ {k : ℕ}, k < d →
          ∀ {ε δ R : ℝ}, 0 < ε → r ≤ R →
          DeGiorgi.IsQuantitativelySymmetric hvt k δ 0 R →
          ¬ DeGiorgi.IsQuantitativelySymmetric hvt (k + 1) ε 0 r →
          2 * (R / r) ^ d * δ ≤ ε / 4 →
          ∃ (P : Submodule ℝ E) (z : E), Module.finrank ℝ P = k ∧
            (∀ Q : Submodule ℝ E, Module.finrank ℝ Q = k →
              (∫ y in Metric.ball (0 : E) r, DeGiorgi.weakTangentialEnergyDensity hvt P y) ≤
                ∫ y in Metric.ball (0 : E) r, DeGiorgi.weakTangentialEnergyDensity hvt Q y) ∧
            t⁻¹ • z ∈ Pᗮ ∧
            DeGiorgi.weakSymmetryEnergy hvt P 0 r < 7 * (R / r) ^ d * δ ∧
            ‖t⁻¹ • z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (R / r) ^ d * δ * r ^ 2 / ε ∧
            ∀ (_ : IsIntrinsicDomainStationary hu) {Λ : ℝ},
            (∫ q in riemannianBallOf g p 2,
              ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q
                ∂riemannianVolumeMeasure I M g) ≤ Λ →
            let m := (d : ℝ)
            let M₀ := Real.exp ((m + 2) * K ^ 2 * ρ ^ 2 / 2) * ρ ^ (2 - m) * Λ
            let C := ε * volume.real (Metric.ball (0 : E) 1) / (6 * ((k : ℝ) + 1))
            let D := (2 / c) * (2 : ℝ) ^ m * (m / (4 * (1 - (2 : ℝ) ^ (-m))))
            let b := (8 / (3 * c)) * (46 / 15 : ℝ) ^ 2 * (2 : ℝ) ^ (m - 2) *
              M₀ * (t * K) ^ 4 * r ^ 4
            ∀ μ : Measure E,
              let μt := (ENNReal.ofReal t)⁻¹ ^ k • μ.map (fun ξ => t⁻¹ • ξ)
              (μt.jonesBetaSq k 0 r ≤ (ENNReal.ofReal r)⁻¹ ^ (k + 2) *
                ∫⁻ ξ in Metric.ball (0 : E) r,
                  ENNReal.ofReal (Metric.infDist ξ
                    ((t⁻¹ • AffineSubspace.mk' z P : AffineSubspace ℝ E) : Set E) ^ 2) ∂μt) ∧
              ((ENNReal.ofReal r)⁻¹ ^ (k + 2) *
                (∫⁻ ξ in Metric.ball (0 : E) r,
                  ENNReal.ofReal (Metric.infDist ξ
                    ((t⁻¹ • AffineSubspace.mk' z P : AffineSubspace ℝ E) : Set E) ^ 2) ∂μt) ≤
                (ENNReal.ofReal r)⁻¹ ^ k * ENNReal.ofReal (C⁻¹) *
                  (ENNReal.ofReal D *
                    (∫⁻ ξ in Metric.ball (0 : E) r,
                      ENNReal.ofReal
                        (correctedIntrinsicDirichletEnergy hu (Ψ (t • ξ)) K (4 * (t * r)) -
                        correctedIntrinsicDirichletEnergy hu (Ψ (t • ξ)) K (2 * (t * r))) ∂μt) +
                    ENNReal.ofReal b * μt (Metric.ball (0 : E) r))) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  obtain ⟨Ψ, hsrc, htgt, hval, hdiff, hmaps⟩ :=
    exists_uniform_open_normal_chart_gram_plane_beta_of_symmetry
      g p U hBU hK hι hinj hsec hd x hx
  refine ⟨Ψ, hsrc, htgt, hval, hdiff, ?_⟩
  intro n u hu
  obtain ⟨hv, hgrad, hplanes⟩ := hmaps hu
  refine ⟨hv, hgrad, ?_⟩
  intro t ht r hr hrρ k hk ε δ R hε hrR houter hn hδ
  let hvt := fun a => (hv a).compAddSmul (0 : E) ht.ne'
  have houter' : DeGiorgi.IsQuantitativelySymmetric hv k δ 0 (t * R) := by
    simpa only [smul_zero, zero_add] using
      (DeGiorgi.isQuantitativelySymmetric_compAddSmul_iff hv k δ 0 0 ht R).mp houter
  have hn' : ¬ DeGiorgi.IsQuantitativelySymmetric hv (k + 1) ε 0 (t * r) := by
    intro hh
    apply hn
    exact (DeGiorgi.isQuantitativelySymmetric_compAddSmul_iff hv (k + 1) ε 0 0 ht r).mpr
      (by simpa only [smul_zero, zero_add] using hh)
  have hratio : (t * R) / (t * r) = R / r := by field_simp
  obtain ⟨P, z, hP, hmin, hz, hscore, hanchor, hfit⟩ :=
    hplanes (mul_pos ht hr) hrρ hk hε (mul_le_mul_of_nonneg_left hrR ht.le)
      houter' hn' (by simpa only [hratio] using hδ)
  simp only [hratio] at hscore hanchor
  have hpre : (fun y : E => (0 : E) + t • y) ⁻¹' Metric.ball (0 : E) (t * r) =
      Metric.ball (0 : E) r := by
    simpa only [smul_zero, zero_add] using Metric.preimage_add_smul_ball (0 : E) 0 ht r
  have htangent (Q : Submodule ℝ E) :
      (∫ y in Metric.ball (0 : E) r, DeGiorgi.weakTangentialEnergyDensity hvt Q y) =
        (t ^ 2 * |(t ^ d)⁻¹|) *
          ∫ y in Metric.ball (0 : E) (t * r), DeGiorgi.weakTangentialEnergyDensity hv Q y := by
    simp only [hvt, DeGiorgi.weakTangentialEnergyDensity_compAddSmul]
    rw [integral_const_mul, ← hpre,
      integral_comp_add_smul volume (DeGiorgi.weakTangentialEnergyDensity hv Q) 0 ht.ne',
      finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc]
  have hmin' (Q : Submodule ℝ E) (hQ : Module.finrank ℝ Q = k) :
      (∫ y in Metric.ball (0 : E) r, DeGiorgi.weakTangentialEnergyDensity hvt P y) ≤
        ∫ y in Metric.ball (0 : E) r, DeGiorgi.weakTangentialEnergyDensity hvt Q y := by
    rw [htangent P, htangent Q]
    exact mul_le_mul_of_nonneg_left (hmin Q hQ) (by positivity)
  have hscore' : DeGiorgi.weakSymmetryEnergy hvt P 0 r < 7 * (R / r) ^ d * δ := by
    change DeGiorgi.weakSymmetryEnergy (fun a => (hv a).compAddSmul (0 : E) ht.ne')
      P 0 r < _
    rw [DeGiorgi.weakSymmetryEnergy_compAddSmul hv P 0 0 ht r, smul_zero, zero_add]
    exact hscore
  have hanchor' : ‖t⁻¹ • z‖ ^ 2 ≤
      12 * ((k : ℝ) + 1) * (R / r) ^ d * δ * r ^ 2 / ε := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), mul_pow]
    have hh := mul_le_mul_of_nonneg_left hanchor (sq_nonneg t⁻¹)
    convert hh using 1
    field_simp
  refine ⟨P, z, hP, hmin', Pᗮ.smul_mem t⁻¹ hz, hscore', hanchor', ?_⟩
  intro h Λ henergy μ
  obtain ⟨hbeta, hbound⟩ := hfit h henergy μ
  constructor
  · rw [μ.jonesBetaSq_rescale_radius k ht r, μ.normalized_affine_fit_rescale k ht r]
    exact hbeta
  · have hh := MeasureTheory.rescaled_affine_fit_le μ k ht r (AffineSubspace.mk' z P)
      _ _ _ _ hbound
    have hscale (c : ℝ) : c * K ^ 4 * (t * r) ^ 4 = c * (t * K) ^ 4 * r ^ 4 := by
      ring
    simpa only [hscale] using hh

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end

/-! # Physical-scale fitting for the original curved-source map -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators Pointwise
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
/-- Exact physical rescaling retains the original chart, weak-gradient witness and
map-selected Gram plane. Drop radii stay physical and the curvature error
continues to multiply the fitting mass. -/
theorem exists_uniform_open_normal_chart_rescaled_gram_plane_beta_for_original_measure_of_symmetry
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
          ∀ {t : ℝ} (ht : 0 < t),
          let hvt := fun a => (hv a).compAddSmul (0 : E) ht.ne'
          ∀ {r : ℝ}, 0 < r → 4 * (t * r) ≤ ρ → ∀ {k : ℕ}, k < d →
          ∀ {ε δ R : ℝ}, 0 < ε → r ≤ R →
          DeGiorgi.IsQuantitativelySymmetric hvt k δ 0 R →
          ¬ DeGiorgi.IsQuantitativelySymmetric hvt (k + 1) ε 0 r →
          2 * (R / r) ^ d * δ ≤ ε / 4 →
          ∃ (P : Submodule ℝ E) (z : E), Module.finrank ℝ P = k ∧
            (∀ Q : Submodule ℝ E, Module.finrank ℝ Q = k →
              (∫ y in Metric.ball (0 : E) r, DeGiorgi.weakTangentialEnergyDensity hvt P y) ≤
                ∫ y in Metric.ball (0 : E) r, DeGiorgi.weakTangentialEnergyDensity hvt Q y) ∧
            t⁻¹ • z ∈ Pᗮ ∧
            DeGiorgi.weakSymmetryEnergy hvt P 0 r < 7 * (R / r) ^ d * δ ∧
            ‖t⁻¹ • z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (R / r) ^ d * δ * r ^ 2 / ε ∧
            ∀ (_ : IsIntrinsicDomainStationary hu) {Λ : ℝ},
            (∫ q in riemannianBallOf g p 2,
              ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q
                ∂riemannianVolumeMeasure I M g) ≤ Λ →
            let m := (d : ℝ)
            let M₀ := Real.exp ((m + 2) * K ^ 2 * ρ ^ 2 / 2) * ρ ^ (2 - m) * Λ
            let C := ε * volume.real (Metric.ball (0 : E) 1) / (6 * ((k : ℝ) + 1))
            let D := (2 / c) * (2 : ℝ) ^ m * (m / (4 * (1 - (2 : ℝ) ^ (-m))))
            let b := (8 / (3 * c)) * (46 / 15 : ℝ) ^ 2 * (2 : ℝ) ^ (m - 2) *
              M₀ * (t * K) ^ 4 * r ^ 4
            ∀ ν : Measure U,
              let B := (Subtype.val : U → M) ⁻¹' riemannianBallOf g x.val (t * r)
              let μ := (ν.restrict B).map Ψ.symm
              let μt := (ENNReal.ofReal t)⁻¹ ^ k • μ.map (fun ξ => t⁻¹ • ξ)
              (μt.jonesBetaSq k 0 r ≤ (ENNReal.ofReal r)⁻¹ ^ (k + 2) *
                ∫⁻ ξ in Metric.ball (0 : E) r,
                  ENNReal.ofReal (Metric.infDist ξ
                    ((t⁻¹ • AffineSubspace.mk' z P : AffineSubspace ℝ E) : Set E) ^ 2) ∂μt) ∧
              ((ENNReal.ofReal r)⁻¹ ^ (k + 2) *
                (∫⁻ ξ in Metric.ball (0 : E) r,
                  ENNReal.ofReal (Metric.infDist ξ
                    ((t⁻¹ • AffineSubspace.mk' z P : AffineSubspace ℝ E) : Set E) ^ 2) ∂μt) ≤
                (ENNReal.ofReal r)⁻¹ ^ k * ENNReal.ofReal (C⁻¹) *
                  (ENNReal.ofReal D *
                    ((ENNReal.ofReal t)⁻¹ ^ k * ∫⁻ q in B,
                      ENNReal.ofReal
                        (correctedIntrinsicDirichletEnergy hu q K (4 * (t * r)) -
                        correctedIntrinsicDirichletEnergy hu q K (2 * (t * r))) ∂ν) +
                    ENNReal.ofReal b * ((ENNReal.ofReal t)⁻¹ ^ k * ν B))) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  obtain ⟨Ψ, hsrc, htgt, hval, hdiff, hmaps⟩ :=
    exists_uniform_open_normal_chart_rescaled_gram_plane_beta_of_symmetry
      g p U hBU hK hι hinj hsec hd x hx
  refine ⟨Ψ, hsrc, htgt, hval, hdiff, ?_⟩
  intro n u hu
  obtain ⟨hv, hgrad, hplanes⟩ := hmaps hu
  refine ⟨hv, hgrad, ?_⟩
  intro t ht r hr hrρ k hk ε δ R hε hrR houter hn hδ
  obtain ⟨P, z, hP, hmin, hz, hscore, hanchor, hfit⟩ :=
    hplanes ht hr hrρ hk hε hrR houter hn hδ
  refine ⟨P, z, hP, hmin, hz, hscore, hanchor, ?_⟩
  intro h Λ henergy ν
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  let B := (Subtype.val : U → M) ⁻¹' riemannianBallOf g x.val (t * r)
  let μ := (ν.restrict B).map Ψ.symm
  have hrR : t * r ≤ 2 * ρ := by change 4 * (t * r) ≤ ρ at hrρ; nlinarith
  obtain ⟨hmass, _, hintegral⟩ :=
    map_restrict_open_normal_ball_rescale g x.val U k ht hrR Ψ hsrc htgt hval ν
  obtain ⟨hbeta, hplane⟩ := hfit h henergy μ
  refine ⟨hbeta, hplane.trans ?_⟩
  apply mul_le_mul_right
  apply add_le_add
  · apply mul_le_mul_right
    exact hintegral (fun q => ENNReal.ofReal
      (correctedIntrinsicDirichletEnergy hu q K (4 * (t * r)) -
        correctedIntrinsicDirichletEnergy hu q K (2 * (t * r))))
  · exact le_of_eq (congrArg (fun a => _ * a) hmass)

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
