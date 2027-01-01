/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.SignedDistanceCoordinates
import HarmonicMaps.MeasureTheory.AffinePlaneFit
import HarmonicMaps.Geometry.AffineDistance
import HarmonicMaps.Analysis.Sobolev.IntrinsicCorrectedEnergy
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import HarmonicMaps.QuantitativeStratification.UniformOpenNormalGramBeta
import HarmonicMaps.Geometry.Riemannian.OpenNormalChartRadius
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # The retained native plane fitted in fixed landmark coordinates

Actual native Gram choices precede arbitrary original or root-coordinate
measures. The genuine root inverse returns the measure restriction exactly;
the geometric Taylor error remains separate from the original energy budget.

Book: Chapter4, c:regularized_energy:landmark_native_fit and
e:regularized_energy:landmark_root_measure_fit (V207). -/

open Set Metric MeasureTheory
open scoped ENNReal
noncomputable section
open Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

variable {d n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

local notation "E" => EuclideanSpace ℝ (Fin d)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A native retained fit for the original intrinsic witness transfers to its
affine image in a supplied coordinate map. The same sampling measure and
original corrected-energy drops occur on both sides. In the original-open-
source application, M is U and g is the restricted ambient metric.

The supplied chart is never reselected, the map and gradient are never
extended, and the native plane is retained. The geometric term does not carry
an assumed energy factor. Source membership is used through the actual right
inverse, so the estimate does not evaluate a totalized inverse outside its
target. The root-coordinate measure is the literal pushforward of the same
restricted original-source measure, with no Jacobian substitution. The theorem
also allows zero radius as an unnormalized estimate. -/
private theorem lintegral_affine_image_fit_le_of_retained_intrinsic_fit
    {g : SmoothRiemannianMetric I M} {u : M → Fin n → ℝ}
    (hu : ∀ j, MemW1pIntrinsicWitness g 2 (fun q => u q j))
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (φ : M → E)
    (μ : Measure M) (S : Set M) (hS : MeasurableSet S)
    (hφ : AEMeasurable φ (μ.restrict S))
    (L : AffineSubspace ℝ E) [Nonempty L] (A : E →ᵃ[ℝ] E)
    {r Hbound β C D M₀ K : ℝ} (hr : 0 ≤ r) (hH : 0 ≤ Hbound) (hβ : 0 ≤ β)
    (hlinear : ∀ v : E, ‖A.linear v‖ ≤ β * ‖v‖)
    (htarget : S ⊆ Ψ.target)
    (hradius : ∀ q ∈ S, ‖Ψ.symm q‖ ≤ r)
    (htaylor : ∀ v ∈ Ψ.source, ‖v‖ ≤ r →
      ‖φ (Ψ v) - A v‖ ≤ (Hbound / 2) * ‖v‖ ^ 2)
    (hfit :
      (∫⁻ q in S, ENNReal.ofReal (infDist (Ψ.symm q) (L : Set E) ^ 2) ∂μ) ≤
        ENNReal.ofReal (C * r ^ 2) *
            (∫⁻ q in S, ENNReal.ofReal
              (correctedIntrinsicDirichletEnergy hu q K (4 * r) -
                correctedIntrinsicDirichletEnergy hu q K (2 * r)) ∂μ) +
          ENNReal.ofReal (D * M₀ * K ^ 4 * r ^ 6) * μ S) :
    (∫⁻ z, ENNReal.ofReal (infDist z (L.map A : Set E) ^ 2)
        ∂((μ.restrict S).map φ)) ≤
      ENNReal.ofReal (2 * β ^ 2) *
          (ENNReal.ofReal (C * r ^ 2) *
              (∫⁻ q in S, ENNReal.ofReal
                (correctedIntrinsicDirichletEnergy hu q K (4 * r) -
                  correctedIntrinsicDirichletEnergy hu q K (2 * r)) ∂μ) +
            ENNReal.ofReal (D * M₀ * K ^ 4 * r ^ 6) * μ S) +
        ENNReal.ofReal (Hbound ^ 2 * r ^ 4 / 2) * μ S := by
  have hf : Measurable (fun z : E =>
      ENNReal.ofReal (infDist z (L.map A : Set E) ^ 2)) :=
    ((continuous_infDist_pt (L.map A : Set E)).pow 2).measurable.ennreal_ofReal
  rw [lintegral_map' hf.aemeasurable hφ]
  have herror (q : M) (hq : q ∈ S) :
      ‖φ q - A (Ψ.symm q)‖ ≤ (Hbound / 2) * r ^ 2 := by
    have hqtarget := htarget hq
    have ht := htaylor (Ψ.symm q) (Ψ.map_target hqtarget) (hradius q hq)
    have hright : Ψ.toPartialEquiv (Ψ.symm.toPartialEquiv q) = q :=
      Ψ.toPartialEquiv.right_inv hqtarget
    rw [hright] at ht
    have hs : ‖Ψ.symm q‖ ^ 2 ≤ r ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) hr).mpr (hradius q hq)
    exact ht.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  have hh := μ.lintegral_infDist_affine_image_sq_le_of_remainder S hS
    Ψ.symm φ L A hβ (show 0 ≤ (Hbound / 2) * r ^ 2 by positivity) hlinear herror
  have hconstant : 2 * ((Hbound / 2) * r ^ 2) ^ 2 = Hbound ^ 2 * r ^ 4 / 2 := by
    ring
  rw [hconstant] at hh
  exact hh.trans (add_le_add (mul_le_mul_right hfit _) le_rfl)

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

end

noncomputable section

open Bundle Filter Function Manifold Set Metric MeasureTheory DifferentialGeometry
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
/-- The actual signed-distance map sends the same retained native plane to a
rank-preserving affine competitor. Its literal original-measure pushforward
has factor eight times the native drop/error estimate, plus the separate pure
geometric mass error. Neither a native subset fit nor the transferred fit is
assumed: the former is obtained from the original stationary Gram producer. -/
theorem exists_uniform_open_normal_chart_landmark_plane_fit_of_symmetry
    (g : SmoothRiemannianMetric I M) (p₀ : M)
    (U : TopologicalSpace.Opens M) (hBU : riemannianBallOf g p₀ 2 ⊆ U)
    {K ι : ℝ} (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p₀ (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ y ∈ riemannianBallOf g p₀ 2, ∀ v w : TangentSpace I y,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g y v w| ≤ K ^ 2)
    (hd : 0 < d) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    let c := (159 / 160 : ℝ) ^ d
    ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 →
    ∀ x : U, x.val ∈ riemannianBallOf g p₀ 1 →
      x.val ∈ riemannianBallOf g p
        (a / (16 * max 1 (Real.sqrt (Module.finrank ℝ E)))) →
      let Φ := signedSquaredDistanceCoordinates g p a
      let φU := fun q : U => Φ q.val
      let B : E →L[ℝ] E :=
        (mvfderiv I Φ x.val).comp (normalFrame g x.val).toContinuousLinearMap
      let A : E →ᵃ[ℝ] E := AffineMap.const ℝ E (Φ x.val) + B.toLinearMap.toAffineMap
      let Hbound := (25 / 16 : ℝ) * Real.sqrt (Module.finrank ℝ E) * K ^ 2 * a
      ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞,
        Ψ.source = Metric.ball (0 : E) (2 * ρ) ∧
        Ψ.target = Subtype.val ⁻¹' riemannianBallOf g x.val (2 * ρ) ∧
        (∀ z ∈ Ψ.source, (Ψ z : M) = framedExpMap g x.val z) ∧
        (∀ z ∈ Ψ.source, mfderiv 𝓘(ℝ, E) I Ψ z =
          mfderiv 𝓘(ℝ, E) I (framedExpMap g x.val) z) ∧
        ∀ {n : ℕ} {u : U → EuclideanSpace ℝ (Fin n)}
          (hu : ∀ j, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun q => u q j)),
          ∃ hv : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψ z) j) Ψ.source,
            (∀ j z i, (hv j).weakGrad z i = (g.restrictOpen U).inner (Ψ z)
              ((hu j).weakGrad (Ψ z))
                (mfderiv 𝓘(ℝ, E) I Ψ z (EuclideanSpace.single i 1))) ∧
            ∀ {r : ℝ}, 0 < r → 4 * r ≤ ρ → r ≤ a / 16 →
            ∀ {k : ℕ}, k < d → ∀ {ε δ R : ℝ}, 0 < ε → r ≤ R →
            DeGiorgi.IsQuantitativelySymmetric hv k δ 0 R →
            ¬ DeGiorgi.IsQuantitativelySymmetric hv (k + 1) ε 0 r →
            2 * (R / r) ^ d * δ ≤ ε / 4 →
            ∃ (P : Submodule ℝ E) (z : E), Module.finrank ℝ P = k ∧
              (∀ Q : Submodule ℝ E, Module.finrank ℝ Q = k →
                (∫ y in Metric.ball (0 : E) r,
                    DeGiorgi.weakTangentialEnergyDensity hv P y) ≤
                  ∫ y in Metric.ball (0 : E) r,
                    DeGiorgi.weakTangentialEnergyDensity hv Q y) ∧
              z ∈ Pᗮ ∧
              DeGiorgi.weakSymmetryEnergy hv P 0 r < 7 * (R / r) ^ d * δ ∧
              ‖z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (R / r) ^ d * δ * r ^ 2 / ε ∧
              Module.finrank ℝ ((AffineSubspace.mk' z P).map A).direction = k ∧
              ∀ (_ : IsIntrinsicDomainStationary hu) {Λ : ℝ},
              (∫ q in riemannianBallOf g p₀ 2,
                ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q
                  ∂riemannianVolumeMeasure I M g) ≤ Λ →
              let m := (d : ℝ)
              let M₀ := Real.exp ((m + 2) * K ^ 2 * ρ ^ 2 / 2) * ρ ^ (2 - m) * Λ
              let C := ε * volume.real (Metric.ball (0 : E) 1) / (6 * ((k : ℝ) + 1))
              let D := (2 / c) * (2 : ℝ) ^ m * (m / (4 * (1 - (2 : ℝ) ^ (-m))))
              let E₀ := (8 / (3 * c)) * (46 / 15 : ℝ) ^ 2 * (2 : ℝ) ^ (m - 2)
              ∀ (ν : Measure U) (S : Set U), MeasurableSet S →
                S ⊆ (Subtype.val : U → M) ⁻¹' riemannianBallOf g x.val r →
                (∫⁻ w, ENNReal.ofReal (Metric.infDist w
                    ((AffineSubspace.mk' z P).map A : Set E) ^ 2)
                    ∂((ν.restrict S).map φU)) ≤
                  ENNReal.ofReal (8 : ℝ) *
                    (ENNReal.ofReal ((C⁻¹ * D) * r ^ 2) *
                        (∫⁻ q in S, ENNReal.ofReal
                          (correctedIntrinsicDirichletEnergy hu q K (4 * r) -
                            correctedIntrinsicDirichletEnergy hu q K (2 * r)) ∂ν) +
                      ENNReal.ofReal ((C⁻¹ * E₀) * M₀ * K ^ 4 * r ^ 6) * ν S) +
                    ENNReal.ofReal (Hbound ^ 2 * r ^ 4 / 2) * ν S := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  let c := (159 / 160 : ℝ) ^ d
  change ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 → _
  intro p hp a ha haρ x hx hxroot
  let Φ := signedSquaredDistanceCoordinates g p a
  let φU := fun q : U => Φ q.val
  let B : E →L[ℝ] E :=
    (mvfderiv I Φ x.val).comp (normalFrame g x.val).toContinuousLinearMap
  let A : E →ᵃ[ℝ] E := AffineMap.const ℝ E (Φ x.val) + B.toLinearMap.toAffineMap
  let Hbound := (25 / 16 : ℝ) * Real.sqrt (Module.finrank ℝ E) * K ^ 2 * a
  change ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞, _
  have hcondition := signedSquaredDistanceCoordinates_linear_parts_conditioned
    g p₀ hK hι hinj hsec p hp a ha haρ x.val hxroot
  have hBbounds : ∀ v : E, ‖v‖ / 2 ≤ ‖B v‖ ∧ ‖B v‖ ≤ 2 * ‖v‖ := hcondition.1
  have hBbij : Bijective B := hcondition.2
  have hAlinear : A.linear = B.toLinearMap := by
    simp only [A, AffineMap.add_linear, AffineMap.const_linear,
      LinearMap.toAffineMap_linear, zero_add]
  have hlinear (v : E) : ‖A.linear v‖ ≤ 2 * ‖v‖ := by
    rw [hAlinear]
    exact (hBbounds v).2
  let dmax := max 1 (Real.sqrt (Module.finrank ℝ E))
  have hdmax : (1 : ℝ) ≤ dmax := le_max_left _ _
  have hdmaxpos : 0 < dmax := zero_lt_one.trans_le hdmax
  have hrootradius : a / (16 * dmax) ≤ a / 16 := by
    apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hdmaxpos)).mpr
    have h := mul_le_mul_of_nonneg_left hdmax ha.le
    nlinarith
  have hx8 : x.val ∈ riemannianBallOf g p (a / 8) :=
    hxroot.trans_le (ENNReal.ofReal_le_ofReal (hrootradius.trans (by linarith)))
  have hΦsmooth : ContMDiffOn I 𝓘(ℝ, E) ∞ Φ
      (riemannianBallOf g p (a / 4)) :=
    (signedSquaredDistanceCoordinates_on_uniform_ball
      g p₀ hK hι hinj hsec p hp a ha haρ).2.1
  obtain ⟨Ψ, hsrc, htgt, hval, hdiff, hmaps⟩ :=
    exists_uniform_open_normal_chart_gram_plane_subset_fit_of_symmetry
      g p₀ U hBU hK hι hinj hsec hd x hx
  refine ⟨Ψ, hsrc, htgt, hval, hdiff, ?_⟩
  intro n u hu
  obtain ⟨hv, hgrad, hplanes⟩ := hmaps hu
  refine ⟨hv, hgrad, ?_⟩
  intro r hr hrρ hra k hk ε δ R hε hrR houter hn hδ
  obtain ⟨P, z, hP, hmin, hz, hscore, hanchor, hfit⟩ :=
    hplanes hr hrρ hk hε hrR houter hn hδ
  have hrank : Module.finrank ℝ ((AffineSubspace.mk' z P).map A).direction = k := by
    rw [AffineSubspace.map_direction, AffineSubspace.direction_mk', hAlinear]
    let eB : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective B.toLinearMap hBbij
    exact (LinearEquiv.finrank_map_eq eB P).trans hP
  refine ⟨P, z, hP, hmin, hz, hscore, hanchor, hrank, ?_⟩
  intro hstationary Λ henergy
  let m := (d : ℝ)
  let M₀ := Real.exp ((m + 2) * K ^ 2 * ρ ^ 2 / 2) * ρ ^ (2 - m) * Λ
  let C := ε * volume.real (Metric.ball (0 : E) 1) / (6 * ((k : ℝ) + 1))
  let D := (2 / c) * (2 : ℝ) ^ m * (m / (4 * (1 - (2 : ℝ) ^ (-m))))
  let E₀ := (8 / (3 * c)) * (46 / 15 : ℝ) ^ 2 * (2 : ℝ) ^ (m - 2)
  change ∀ (ν : Measure U) (S : Set U), _
  intro ν S hS hSB
  have htarget : S ⊆ Ψ.target := by
    intro q hq
    rw [htgt]
    exact riemannianBallOf_mono g x.val (by linarith : r ≤ 2 * ρ) (hSB hq)
  have hradius (q : U) (hq : q ∈ S) : ‖Ψ.symm q‖ ≤ r := by
    rw [norm_symm_eq_riemannianEDist_of_open_normal_chart
      g x.val U Ψ hsrc hval (htarget hq)]
    exact (ENNReal.toReal_lt_of_lt_ofReal (hSB hq)).le
  have hmapsS : MapsTo (Subtype.val : U → M) S (riemannianBallOf g p (a / 4)) := by
    intro q hq
    have hqx : riemannianEDistOf g x.val q.val < ENNReal.ofReal r := hSB hq
    calc
      riemannianEDistOf g p q.val ≤
          riemannianEDistOf g p x.val + riemannianEDistOf g x.val q.val :=
        riemannianEDistOf_triangle g p x.val q.val
      _ ≤ ENNReal.ofReal (a / 8) + ENNReal.ofReal r := add_le_add hx8.le hqx.le
      _ = ENNReal.ofReal (a / 8 + r) :=
        (ENNReal.ofReal_add (by positivity) hr.le).symm
      _ < ENNReal.ofReal (a / 4) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < a / 4)).mpr (by linarith)
  have hφ : AEMeasurable φU (ν.restrict S) :=
    (hΦsmooth.continuousOn.comp continuous_subtype_val.continuousOn hmapsS).aemeasurable hS
  have htaylor (v : E) (hvsrc : v ∈ Ψ.source) (hvr : ‖v‖ ≤ r) :
      ‖φU (Ψ v) - A v‖ ≤ (Hbound / 2) * ‖v‖ ^ 2 := by
    have hvsmall : Real.sqrt (g.inner x.val (normalFrame g x.val v)
        (normalFrame g x.val v)) ≤ a / 16 := by
      rw [normalFrame_sqrt]
      exact hvr.trans hra
    have ht := (signedSquaredDistanceCoordinates_taylor_on_uniform_ball
      g p₀ hK hι hinj hsec p hp a ha haρ x.val hx8
        (normalFrame g x.val v) hvsmall).2.2
    have hnorm : g.inner x.val (normalFrame g x.val v) (normalFrame g x.val v) =
        ‖v‖ ^ 2 := by
      exact normalFrame_normSq g x.val v
    rw [hnorm] at ht
    have hcoef : (25 / 32 : ℝ) * Real.sqrt (Module.finrank ℝ E) * K ^ 2 * a =
        Hbound / 2 := by
      dsimp only [Hbound]
      ring
    rw [hcoef] at ht
    change ‖Φ ((Ψ v : U) : M) - (Φ x.val + B v)‖ ≤ _
    rw [hval v hvsrc]
    exact ht
  have hh := lintegral_affine_image_fit_le_of_retained_intrinsic_fit
    (g := g.restrictOpen U) (u := fun q j => u q j) hu Ψ φU ν S hS hφ
    (AffineSubspace.mk' z P) A (r := r) (Hbound := Hbound) (β := 2)
    (C := C⁻¹ * D) (D := C⁻¹ * E₀) (M₀ := M₀) (K := K)
    hr.le (by dsimp only [Hbound]; positivity) (by norm_num)
    hlinear htarget hradius htaylor (hfit hstationary henergy ν S hS hSB)
  have h8 : (2 : ℝ) * 2 ^ 2 = 8 := by norm_num
  rw [h8] at hh
  exact hh

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

end

open Set MeasureTheory Function Filter
open scoped ENNReal
noncomputable section

private theorem measurableEmbedding_into_subtype
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : MeasurableEmbedding f) {s : Set β} (hs : ∀ x, f x ∈ s) :
    MeasurableEmbedding (fun x => (⟨f x, hs x⟩ : s)) := by
  refine ⟨?_, hf.measurable.subtype_mk, ?_⟩
  · intro x y hxy
    exact hf.injective (congrArg Subtype.val hxy)
  · intro t ht
    apply MeasurableSet.of_subtype_image
    simpa only [Set.image_image] using hf.measurableSet_image' ht

/-- The inverse measure is constructed, not supplied together with a fit.
The final equality applies to every nonnegative integrand, measurable or not. -/
private theorem inverse_embedding_measure_identities
    {X E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    (μ : Measure E) (T : Set E) (hT : MeasurableSet T)
    (inv : T → X) (hinv : MeasurableEmbedding inv) (φ : X → E)
    (hright : ∀ y : T, φ (inv y) = y.val) :
    let ν := (μ.comap (Subtype.val : T → E)).map inv
    let S := Set.range inv
    MeasurableSet S ∧ ν.restrict S = ν ∧
      (ν.restrict S).map φ = μ.restrict T ∧ ν S = μ T ∧
      ∀ f : X → ℝ≥0∞, (∫⁻ q in S, f q ∂ν) =
        ∫⁻ y : T, f (inv y) ∂(μ.comap (Subtype.val : T → E)) := by
  let μT := μ.comap (Subtype.val : T → E)
  let ν := μT.map inv
  let S := Set.range inv
  have hS : MeasurableSet S := hinv.measurableSet_range
  have hrestrict : ν.restrict S = ν := by
    apply Measure.restrict_eq_self_of_ae_mem
    exact hinv.ae_map_iff.mpr (Eventually.of_forall fun y => Set.mem_range_self y)
  have hcomp : φ ∘ inv = (Subtype.val : T → E) := funext hright
  have hφ : AEMeasurable φ ν := hinv.aemeasurable_map_iff.mpr (by
    rw [hcomp]
    exact measurable_subtype_coe.aemeasurable)
  have hmap : (ν.restrict S).map φ = μ.restrict T := by
    rw [hrestrict]
    change (μT.map inv).map φ = _
    rw [AEMeasurable.map_map_of_aemeasurable hφ hinv.measurable.aemeasurable, hcomp]
    exact map_comap_subtype_coe hT μ
  have hμT : μT Set.univ = μ T := by
    change (μ.comap (Subtype.val : T → E)) Set.univ = _
    rw [comap_subtype_coe_apply hT, Set.image_univ, Subtype.range_coe]
  have hmass : ν S = μ T := by
    change (μT.map inv) (Set.range inv) = _
    rw [hinv.map_apply]
    simpa only [Set.preimage_range] using hμT
  refine ⟨hS, hrestrict, hmap, hmass, ?_⟩
  intro f
  change (∫⁻ q, f q ∂ν.restrict S) = _
  rw [hrestrict]
  exact hinv.lintegral_map f

open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology

private theorem measurableEmbedding_partialDiffeomorph_inverse_into_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [MeasurableSpace M] [BorelSpace M]
    (U : TopologicalSpace.Opens M) [mU : MeasurableSpace U] [BorelSpace U]
    (Θ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (hΘU : Θ.source ⊆ U)
    (T : Set E) (hT : MeasurableSet T) (hTtarget : T ⊆ Θ.target) :
    MeasurableEmbedding (fun y : T =>
      (⟨Θ.symm y, hΘU (Θ.map_target (hTtarget y.property))⟩ : U)) := by
  have hcanonical : @BorelSpace U _
      (MeasurableSpace.comap (Subtype.val : U → M) ‹MeasurableSpace M›) :=
    Subtype.borelSpace _
  have hmeasure : mU = MeasurableSpace.comap (Subtype.val : U → M)
      ‹MeasurableSpace M› :=
    (BorelSpace.measurable_eq (α := U)).trans hcanonical.measurable_eq.symm
  rw [hmeasure]
  let j : T → Θ.target := fun y => ⟨y.val, hTtarget y.property⟩
  have hj : MeasurableEmbedding j :=
    measurableEmbedding_into_subtype (MeasurableEmbedding.subtype_coe hT)
      (fun y : T => hTtarget y.property)
  have hraw := (MeasurableEmbedding.subtype_coe Θ.open_source.measurableSet).comp
    (Θ.toOpenPartialHomeomorph.toHomeomorphSourceTarget.symm.measurableEmbedding.comp hj)
  change MeasurableEmbedding (fun y : T => Θ.symm y) at hraw
  exact measurableEmbedding_into_subtype hraw
    (fun y : T => hΘU (Θ.map_target (hTtarget y.property)))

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
/-- The same native Gram choice fits every root measure restricted to a
measurable subset of the supplied genuine landmark target. The sampling set's
inverse must also lie in the actual native physical ball. That inclusion is
not inferred from the native Taylor radius.

The root chart is supplied once, before the native chart, witnesses and plane;
its source lies in the original open source and its forward map agrees there
with the literal landmark map. The native producer is called once. Its plane,
minimization, anchor, rank and weak witness are all retained before the root
measure is quantified. No fit conclusion is an input. Energy is evaluated on
the original U through the genuine subtype inverse; no extension is chosen. -/
theorem exists_uniform_open_normal_chart_landmark_plane_fit_for_root_measure_of_symmetry
    (g : SmoothRiemannianMetric I M) (p₀ : M)
    (U : TopologicalSpace.Opens M) (hBU : riemannianBallOf g p₀ 2 ⊆ U)
    {K ι : ℝ} (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ y ∈ riemannianBallOf g p₀ (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g y)
    (hsec : ∀ y ∈ riemannianBallOf g p₀ 2, ∀ v w : TangentSpace I y,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g y v w| ≤ K ^ 2)
    (hd : 0 < d) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    let c := (159 / 160 : ℝ) ^ d
    ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 →
    ∀ x : U, x.val ∈ riemannianBallOf g p₀ 1 →
      x.val ∈ riemannianBallOf g p
        (a / (16 * max 1 (Real.sqrt (Module.finrank ℝ E)))) →
      let Φ := signedSquaredDistanceCoordinates g p a
      let B : E →L[ℝ] E :=
        (mvfderiv I Φ x.val).comp (normalFrame g x.val).toContinuousLinearMap
      let A : E →ᵃ[ℝ] E := AffineMap.const ℝ E (Φ x.val) + B.toLinearMap.toAffineMap
      let Hbound := (25 / 16 : ℝ) * Real.sqrt (Module.finrank ℝ E) * K ^ 2 * a
      ∀ (Θ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (hΘU : Θ.source ⊆ U),
      EqOn Θ Φ Θ.source →
      ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞,
        Ψ.source = Metric.ball (0 : E) (2 * ρ) ∧
        Ψ.target = Subtype.val ⁻¹' riemannianBallOf g x.val (2 * ρ) ∧
        (∀ z ∈ Ψ.source, (Ψ z : M) = framedExpMap g x.val z) ∧
        (∀ z ∈ Ψ.source, mfderiv 𝓘(ℝ, E) I Ψ z =
          mfderiv 𝓘(ℝ, E) I (framedExpMap g x.val) z) ∧
        ∀ {n : ℕ} {u : U → EuclideanSpace ℝ (Fin n)}
          (hu : ∀ j, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun q => u q j)),
          ∃ hv : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψ z) j) Ψ.source,
            (∀ j z i, (hv j).weakGrad z i = (g.restrictOpen U).inner (Ψ z)
              ((hu j).weakGrad (Ψ z))
                (mfderiv 𝓘(ℝ, E) I Ψ z (EuclideanSpace.single i 1))) ∧
            ∀ {r : ℝ}, 0 < r → 4 * r ≤ ρ → r ≤ a / 16 →
            ∀ {k : ℕ}, k < d → ∀ {ε δ R : ℝ}, 0 < ε → r ≤ R →
            DeGiorgi.IsQuantitativelySymmetric hv k δ 0 R →
            ¬ DeGiorgi.IsQuantitativelySymmetric hv (k + 1) ε 0 r →
            2 * (R / r) ^ d * δ ≤ ε / 4 →
            ∃ (P : Submodule ℝ E) (z : E), Module.finrank ℝ P = k ∧
              (∀ Q : Submodule ℝ E, Module.finrank ℝ Q = k →
                (∫ y in Metric.ball (0 : E) r,
                    DeGiorgi.weakTangentialEnergyDensity hv P y) ≤
                  ∫ y in Metric.ball (0 : E) r,
                    DeGiorgi.weakTangentialEnergyDensity hv Q y) ∧
              z ∈ Pᗮ ∧
              DeGiorgi.weakSymmetryEnergy hv P 0 r < 7 * (R / r) ^ d * δ ∧
              ‖z‖ ^ 2 ≤ 12 * ((k : ℝ) + 1) * (R / r) ^ d * δ * r ^ 2 / ε ∧
              Module.finrank ℝ ((AffineSubspace.mk' z P).map A).direction = k ∧
              ∀ (_ : IsIntrinsicDomainStationary hu) {Λ : ℝ},
              (∫ q in riemannianBallOf g p₀ 2,
                ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q
                  ∂riemannianVolumeMeasure I M g) ≤ Λ →
              let m := (d : ℝ)
              let M₀ := Real.exp ((m + 2) * K ^ 2 * ρ ^ 2 / 2) * ρ ^ (2 - m) * Λ
              let C := ε * volume.real (Metric.ball (0 : E) 1) / (6 * ((k : ℝ) + 1))
              let D := (2 / c) * (2 : ℝ) ^ m * (m / (4 * (1 - (2 : ℝ) ^ (-m))))
              let E₀ := (8 / (3 * c)) * (46 / 15 : ℝ) ^ 2 * (2 : ℝ) ^ (m - 2)
              ∀ (μ : Measure E) (T : Set E) (_ : MeasurableSet T)
                (hTtarget : T ⊆ Θ.target),
                Θ.symm '' T ⊆ riemannianBallOf g x.val r →
                let invT : T → U := fun y =>
                  ⟨Θ.symm y, hΘU (Θ.map_target (hTtarget y.property))⟩
                (∫⁻ w, ENNReal.ofReal (Metric.infDist w
                    ((AffineSubspace.mk' z P).map A : Set E) ^ 2) ∂(μ.restrict T)) ≤
                  ENNReal.ofReal (8 : ℝ) *
                    (ENNReal.ofReal ((C⁻¹ * D) * r ^ 2) *
                        (∫⁻ y : T, ENNReal.ofReal
                          (correctedIntrinsicDirichletEnergy hu (invT y) K (4 * r) -
                            correctedIntrinsicDirichletEnergy hu (invT y) K (2 * r))
                            ∂(μ.comap (Subtype.val : T → E))) +
                      ENNReal.ofReal ((C⁻¹ * E₀) * M₀ * K ^ 4 * r ^ 6) * μ T) +
                    ENNReal.ofReal (Hbound ^ 2 * r ^ 4 / 2) * μ T := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  let c := (159 / 160 : ℝ) ^ d
  change ∀ p ∈ riemannianBallOf g p₀ 1, ∀ a : ℝ, 0 < a → a ≤ ρ / 2 → _
  intro p hp a ha haρ x hx hxroot
  let Φ := signedSquaredDistanceCoordinates g p a
  let φU := fun q : U => Φ q.val
  let B : E →L[ℝ] E :=
    (mvfderiv I Φ x.val).comp (normalFrame g x.val).toContinuousLinearMap
  let A : E →ᵃ[ℝ] E := AffineMap.const ℝ E (Φ x.val) + B.toLinearMap.toAffineMap
  let Hbound := (25 / 16 : ℝ) * Real.sqrt (Module.finrank ℝ E) * K ^ 2 * a
  change ∀ (Θ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞) (hΘU : Θ.source ⊆ U),
    EqOn Θ Φ Θ.source → _
  intro Θ hΘU hΘΦ
  obtain ⟨Ψ, hsrc, htgt, hval, hdiff, hmaps⟩ :=
    exists_uniform_open_normal_chart_landmark_plane_fit_of_symmetry
      g p₀ U hBU hK hι hinj hsec hd p hp a ha haρ x hx hxroot
  refine ⟨Ψ, hsrc, htgt, hval, hdiff, ?_⟩
  intro n u hu
  obtain ⟨hv, hgrad, hplanes⟩ := hmaps hu
  refine ⟨hv, hgrad, ?_⟩
  intro r hr hrρ hra k hk ε δ R hε hrR houter hn hδ
  obtain ⟨P, z, hP, hmin, hz, hscore, hanchor, hrank, hfit⟩ :=
    hplanes hr hrρ hra hk hε hrR houter hn hδ
  refine ⟨P, z, hP, hmin, hz, hscore, hanchor, hrank, ?_⟩
  intro hstationary Λ henergy
  let m := (d : ℝ)
  let M₀ := Real.exp ((m + 2) * K ^ 2 * ρ ^ 2 / 2) * ρ ^ (2 - m) * Λ
  let C := ε * volume.real (Metric.ball (0 : E) 1) / (6 * ((k : ℝ) + 1))
  let D := (2 / c) * (2 : ℝ) ^ m * (m / (4 * (1 - (2 : ℝ) ^ (-m))))
  let E₀ := (8 / (3 * c)) * (46 / 15 : ℝ) ^ 2 * (2 : ℝ) ^ (m - 2)
  change ∀ (μ : Measure E) (T : Set E) (_ : MeasurableSet T)
    (hTtarget : T ⊆ Θ.target), _
  intro μ T hT hTtarget hTnative
  let invT : T → U := fun y =>
    ⟨Θ.symm y, hΘU (Θ.map_target (hTtarget y.property))⟩
  have hinv : MeasurableEmbedding invT :=
    measurableEmbedding_partialDiffeomorph_inverse_into_open U Θ hΘU T hT hTtarget
  have hright (y : T) : φU (invT y) = y.val := by
    change Φ (Θ.symm y.val) = y.val
    exact (hΘΦ (Θ.map_target (hTtarget y.property))).symm.trans
      (Θ.right_inv (hTtarget y.property))
  let ν := (μ.comap (Subtype.val : T → E)).map invT
  let S := Set.range invT
  obtain ⟨hS, _, hreturn, hmass, hintegral⟩ :=
    inverse_embedding_measure_identities μ T hT invT hinv φU hright
  have hSB : S ⊆ (Subtype.val : U → M) ⁻¹' riemannianBallOf g x.val r := by
    rintro q ⟨y, rfl⟩
    exact hTnative ⟨y.val, y.property, rfl⟩
  have hh := hfit hstationary henergy ν S hS hSB
  change (ν.restrict S).map φU = μ.restrict T at hreturn
  change ν S = μ T at hmass
  change ∀ f : U → ℝ≥0∞, (∫⁻ q in S, f q ∂ν) =
    ∫⁻ y : T, f (invT y) ∂(μ.comap (Subtype.val : T → E)) at hintegral
  dsimp only [φU, Φ] at hreturn
  rw [hreturn, hmass, hintegral] at hh
  exact hh

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

end
