/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.UniformOpenNormalDisplacementDrop
import HarmonicMaps.QuantitativeStratification.SymmetryScaling
import HarmonicMaps.QuantitativeStratification.ConeSplitting

import HarmonicMaps.Geometry.Riemannian.OpenNormalChartBounds
import HarmonicMaps.Geometry.Riemannian.OpenNormalChartRadius

/-!
# Native cone splitting and original-energy localization

One geometry-chosen chart and one original-map weak witness retain all radial
estimates. Common-ball cone splitting gives positive symmetry from separated
pinched centers. Greedy selection then gives a lower-rank tube or those actual
centers. The same chart transports the tube to the original metric.

High energy relative to one unchanged original baseline supplies the pinching.
The base-energy reduction branch is retained explicitly; no new local supremum
or flat stationarity is assumed. Recursive covering and mass remain separate.
Source: Chow--Jiang--Naber, Chapter4, native corrected-drop localization,
revision V206; Chapter5, `e:quant_strat:local_query_enlargement`.
-/
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators

noncomputable section

namespace DeGiorgi

private theorem native_average_ball_eq_scaled_integral {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) {s : ℝ} (hs : 0 < s) :
    (⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s, f z) =
      (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
        (s ^ (-(d : ℝ)) * ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s, f z) := by
  have hvol : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s) =
      s ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    simp only [measureReal_def,
      Measure.addHaar_ball_of_pos volume (0 : EuclideanSpace ℝ (Fin d)) hs,
      ENNReal.toReal_mul, finrank_euclideanSpace_fin,
      ENNReal.toReal_ofReal (pow_nonneg hs.le d)]
  rw [setAverage_eq, hvol, Real.rpow_neg hs.le, Real.rpow_natCast]
  simp only [smul_eq_mul, mul_inv_rev]
  ring

private theorem native_radial_average_compAddSmul_eq {d n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hv : ∀ a, MemW1pWitness 2 (fun z => u z a) Ω)
    {s : ℝ} (hs : 0 < s) (ξ : EuclideanSpace ℝ (Fin d)) :
    (⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
      ‖weakDifferential (fun a => (hv a).compAddSmul 0 hs.ne') z
        (z - s⁻¹ • ξ)‖ ^ 2) =
      (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
        (s ^ (-(d : ℝ)) * ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s,
          ‖weakDifferential hv z (ξ - z)‖ ^ 2) := by
  let f := fun z => ‖weakDifferential hv z (ξ - z)‖ ^ 2
  have hpair (z : EuclideanSpace ℝ (Fin d)) :
      ‖weakDifferential (fun a => (hv a).compAddSmul 0 hs.ne') z
        (z - s⁻¹ • ξ)‖ ^ 2 = f (0 + s • z) := by
    simp only [f, weakDifferential_compAddSmul, zero_add, smul_apply]
    rw [← map_smul, smul_sub, smul_smul, mul_inv_cancel₀ hs.ne', one_smul,
      ← neg_sub ξ (s • z), map_neg, norm_neg]
  have hpre : (fun z : EuclideanSpace ℝ (Fin d) => 0 + s • z) ⁻¹'
      Metric.ball 0 s = Metric.ball 0 1 := by
    simpa only [smul_zero, zero_add, mul_one] using
      Metric.preimage_add_smul_ball (0 : EuclideanSpace ℝ (Fin d)) 0 hs 1
  simp_rw [hpair]
  calc
    _ = ⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s, f z := by
      rw [← hpre]
      exact setAverage_comp_add_smul volume f 0 hs.ne' _
    _ = _ := native_average_ball_eq_scaled_integral f hs

private theorem native_symmetry_of_scaled_displacement_bounds {d n k : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hv : ∀ a, MemW1pWitness 2 (fun z => u z a) Ω)
    {s τ ε : ℝ} (hs : 0 < s) (hτ : 0 < τ) (hε : 0 < ε)
    (hball : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s ⊆ Ω)
    (ξ : Fin k → EuclideanSpace ℝ (Fin d)) (hξ : ∀ i, ‖ξ i‖ ≤ s)
    (hsep : ∀ i, τ ≤ Metric.infDist (s⁻¹ • ξ i)
      (Submodule.span ℝ ((fun j => s⁻¹ • ξ j) '' Set.Iio i) :
        Set (EuclideanSpace ℝ (Fin d))))
    (hbase : s ^ (-(d : ℝ)) *
      (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s,
        ‖weakDifferential hv z (0 - z)‖ ^ 2) ≤
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        (ε / coneSplittingConstant d τ 1 1))
    (hcenters : ∀ i, s ^ (-(d : ℝ)) *
      (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s,
        ‖weakDifferential hv z (ξ i - z)‖ ^ 2) ≤
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
        (ε / coneSplittingConstant d τ 1 1)) :
    let L := Submodule.span ℝ (Set.range (fun i => s⁻¹ • ξ i))
    Module.finrank ℝ L = k ∧ weakSymmetryEnergy hv L 0 s < ε ∧
      IsQuantitativelySymmetric hv k ε 0 s := by
  let C := coneSplittingConstant d τ 1 1
  have hC : 0 < C := coneSplittingConstant_pos d τ 1 (by norm_num : (0 : ℝ) < 1)
  let V := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hV : 0 < V := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d))
      (by norm_num : (0 : ℝ) < 1)).ne'
    (measure_ball_lt_top (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (x := (0 : EuclideanSpace ℝ (Fin d))) (r := (1 : ℝ))).ne
  have hpre : (fun z : EuclideanSpace ℝ (Fin d) => 0 + s • z) ⁻¹'
      Metric.ball 0 s = Metric.ball 0 1 := by
    simpa only [smul_zero, zero_add, mul_one] using
      Metric.preimage_add_smul_ball (0 : EuclideanSpace ℝ (Fin d)) 0 hs 1
  have hball' : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ⊆
      (fun z => 0 + s • z) ⁻¹' Ω := by
    rw [← hpre]
    exact preimage_mono hball
  have hnorm (i : Fin k) : ‖s⁻¹ • ξ i - 0‖ ≤ (1 : ℝ) := by
    rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
    exact (mul_le_mul_of_nonneg_left (hξ i) (inv_nonneg.mpr hs.le)).trans_eq
      (inv_mul_cancel₀ hs.ne')
  have hrad (v : EuclideanSpace ℝ (Fin d))
      (hvbound : s ^ (-(d : ℝ)) *
        (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) s,
          ‖weakDifferential hv z (v - z)‖ ^ 2) ≤ V * (ε / C)) :
      (⨍ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖weakDifferential (fun a => (hv a).compAddSmul 0 hs.ne') z
          (z - s⁻¹ • v)‖ ^ 2) ≤ ε / C := by
    rw [native_radial_average_compAddSmul_eq hv hs v]
    calc
      _ ≤ V⁻¹ * (V * (ε / C)) :=
        mul_le_mul_of_nonneg_left hvbound (inv_nonneg.mpr hV.le)
      _ = ε / C := by rw [← mul_assoc, inv_mul_cancel₀ hV.ne', one_mul]
  have hbase' := hrad 0 hbase
  have hscore := weakSymmetryEnergy_span_lt_of_common_ball_radial_bounds
    (hu := fun a => (hv a).compAddSmul 0 hs.ne') 0 (fun i => s⁻¹ • ξ i)
    hτ (div_pos hε hC) hball' hnorm
    (by simpa only [sub_zero] using hsep)
    (by simpa only [smul_zero] using hbase') (fun i => hrad (ξ i) (hcenters i))
  let L := Submodule.span ℝ (Set.range (fun i => s⁻¹ • ξ i))
  have hdim : Module.finrank ℝ L = k :=
    finrank_span_eq_of_separation (fun i => s⁻¹ • ξ i) hτ hsep
  have hscore' : weakSymmetryEnergy hv L 0 s < C * (ε / C) := by
    simpa only [sub_zero, weakSymmetryEnergy_compAddSmul hv _ 0 0 hs 1,
      smul_zero, zero_add, mul_one] using hscore
  have hcancel : C * (ε / C) = ε := mul_div_cancel₀ ε hC.ne'
  rw [hcancel] at hscore'
  exact ⟨hdim, hscore', hs, hball, L, hdim, hscore'⟩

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

private theorem native_drop_coefficient_nonneg (hd : 0 < d) :
    0 ≤ (2 / (159 / 160 : ℝ) ^ d) * (2 : ℝ) ^ (d : ℝ) *
      ((d : ℝ) / (4 * (1 - (2 : ℝ) ^ (-(d : ℝ))))) := by
  have hm : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have htwo : (2 : ℝ) ^ (-(d : ℝ)) < 1 := by
    simpa only [Real.rpow_zero] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (neg_neg_of_pos hm)
  have hden : 0 < 1 - (2 : ℝ) ^ (-(d : ℝ)) := sub_pos.mpr htwo
  positivity

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- One original-source chart and H1 witness retain the full displacement-drop
estimate and give positive symmetry from separated centers with small physical
drops. The explicit span uses the normalized coordinates ξᵢ/s, and the only
stationarity assumption is that of the original metric and map. -/
theorem exists_uniform_open_normal_chart_positive_symmetry_of_drop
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
          ∀ (_ : IsIntrinsicDomainStationary hu) {Λ : ℝ},
          (∫ q in riemannianBallOf g p 2,
            ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q
              ∂riemannianVolumeMeasure I M g) ≤ Λ →
          let m := (d : ℝ)
          let M₀ := Real.exp ((m + 2) * K ^ 2 * ρ ^ 2 / 2) * ρ ^ (2 - m) * Λ
          let A := (2 / c) * (2 : ℝ) ^ m * (m / (4 * (1 - (2 : ℝ) ^ (-m))))
          let B := (8 / (3 * c)) * (46 / 15 : ℝ) ^ 2 * (2 : ℝ) ^ (m - 2)
          (∀ {r : ℝ}, 0 < r → 4 * r ≤ ρ → ∀ ξ : E, ‖ξ‖ ≤ r →
            IntegrableOn (fun z => ‖DeGiorgi.weakDifferential hv z (ξ - z)‖ ^ 2)
              (Metric.ball (0 : E) r) volume ∧
            r ^ (-m) * (∫ z in Metric.ball (0 : E) r,
              ‖DeGiorgi.weakDifferential hv z (ξ - z)‖ ^ 2) ≤
              A * (correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (4 * r) -
                correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (2 * r)) +
              B * M₀ * K ^ 4 * r ^ 4) ∧
          ∀ {s : ℝ}, 0 < s → 4 * s ≤ ρ → ∀ {k : ℕ} (ξ : Fin k → E)
            {τ ε χ : ℝ}, 0 < τ → 0 < ε → (∀ i, ‖ξ i‖ ≤ s) →
            (∀ i, τ ≤ Metric.infDist (s⁻¹ • ξ i)
              (Submodule.span ℝ ((fun j => s⁻¹ • ξ j) '' Set.Iio i) : Set E)) →
            correctedIntrinsicDirichletEnergy hu (Ψ 0) K (4 * s) -
              correctedIntrinsicDirichletEnergy hu (Ψ 0) K (2 * s) ≤ χ →
            (∀ i, correctedIntrinsicDirichletEnergy hu (Ψ (ξ i)) K (4 * s) -
              correctedIntrinsicDirichletEnergy hu (Ψ (ξ i)) K (2 * s) ≤ χ) →
            A * χ + B * M₀ * K ^ 4 * s ^ 4 ≤
              volume.real (Metric.ball (0 : E) 1) *
                (ε / DeGiorgi.coneSplittingConstant d τ 1 1) →
            let L := Submodule.span ℝ (Set.range (fun i => s⁻¹ • ξ i))
            Module.finrank ℝ L = k ∧ DeGiorgi.weakSymmetryEnergy hv L 0 s < ε ∧
              DeGiorgi.IsQuantitativelySymmetric hv k ε 0 s := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  let c := (159 / 160 : ℝ) ^ d
  obtain ⟨Ψ, hsrc, htgt, hval, hdiff, hmaps⟩ :=
    exists_uniform_open_normal_chart_displacement_drop g p U hBU hK hι hinj hsec hd x hx
  refine ⟨Ψ, hsrc, htgt, hval, hdiff, ?_⟩
  intro n u hu
  obtain ⟨hv, hgrad, hdrop⟩ := hmaps hu
  refine ⟨hv, hgrad, ?_⟩
  intro h Λ henergy
  refine ⟨hdrop h henergy, ?_⟩
  intro s hs hsρ k ξ τ ε χ hτ hε hξ hsep hbase hcenters hbudget
  let m := (d : ℝ)
  let A := (2 / c) * (2 : ℝ) ^ m * (m / (4 * (1 - (2 : ℝ) ^ (-m))))
  let B := (8 / (3 * c)) * (46 / 15 : ℝ) ^ 2 * (2 : ℝ) ^ (m - 2)
  let M₀ := Real.exp ((m + 2) * K ^ 2 * ρ ^ 2 / 2) * ρ ^ (2 - m) * Λ
  have hA : 0 ≤ A := native_drop_coefficient_nonneg hd
  have hball : Metric.ball (0 : E) s ⊆ Ψ.source := by
    rw [hsrc]
    exact Metric.ball_subset_ball (by linarith : s ≤ 2 * ρ)
  have hbound (v : E) (hvnorm : ‖v‖ ≤ s)
      (hvdrop : correctedIntrinsicDirichletEnergy hu (Ψ v) K (4 * s) -
        correctedIntrinsicDirichletEnergy hu (Ψ v) K (2 * s) ≤ χ) :
      s ^ (-(d : ℝ)) * (∫ z in Metric.ball (0 : E) s,
        ‖DeGiorgi.weakDifferential hv z (v - z)‖ ^ 2) ≤
        volume.real (Metric.ball (0 : E) 1) *
          (ε / DeGiorgi.coneSplittingConstant d τ 1 1) := by
    have hraw := (hdrop h henergy hs hsρ v hvnorm).2
    change s ^ (-(d : ℝ)) * _ ≤
      A * (correctedIntrinsicDirichletEnergy hu (Ψ v) K (4 * s) -
        correctedIntrinsicDirichletEnergy hu (Ψ v) K (2 * s)) +
      B * M₀ * K ^ 4 * s ^ 4 at hraw
    apply (hraw.trans ?_).trans hbudget
    exact add_le_add (mul_le_mul_of_nonneg_left hvdrop hA) le_rfl
  exact DeGiorgi.native_symmetry_of_scaled_displacement_bounds hv hs hτ hε hball ξ hξ hsep
    (hbound 0 (by simpa only [norm_zero] using hs.le) hbase)
    (fun i => hbound (ξ i) (hξ i) (hcenters i))

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end

open Set MeasureTheory
noncomputable section
namespace DeGiorgi
variable {d n k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "T" => EuclideanSpace ℝ (Fin n)

private theorem native_tube_or_separated_symmetry_of_displacement_bounds
    {u : E → T} (hv : ∀ j, MemW1pWitness 2 (fun z => u z j) Ω)
    (S : Set E) {s τ ε : ℝ} (hs : 0 < s) (hτ : 0 < τ) (hε : 0 < ε)
    (hball : Metric.ball (0 : E) s ⊆ Ω)
    (hS : ∀ ξ ∈ S, ‖ξ‖ ≤ s)
    (hbase : s ^ (-(d : ℝ)) *
      (∫ z in Metric.ball (0 : E) s, ‖weakDifferential hv z (0 - z)‖ ^ 2) ≤
      volume.real (Metric.ball (0 : E) 1) * (ε / coneSplittingConstant d τ 1 1))
    (hcenters : ∀ ξ ∈ S, s ^ (-(d : ℝ)) *
      (∫ z in Metric.ball (0 : E) s, ‖weakDifferential hv z (ξ - z)‖ ^ 2) ≤
      volume.real (Metric.ball (0 : E) 1) * (ε / coneSplittingConstant d τ 1 1)) :
    (∃ L : Submodule ℝ E, Module.finrank ℝ L < k ∧
      ∀ ξ ∈ S, Metric.infDist (s⁻¹ • ξ) (L : Set E) < τ) ∨
    ∃ ξ : Fin k → E, (∀ i, ξ i ∈ S) ∧
      (∀ i, τ ≤ Metric.infDist (s⁻¹ • ξ i)
        (Submodule.span ℝ ((fun j => s⁻¹ • ξ j) '' Set.Iio i) : Set E)) ∧
      let L := Submodule.span ℝ (Set.range (fun i => s⁻¹ • ξ i))
      Module.finrank ℝ L = k ∧ weakSymmetryEnergy hv L 0 s < ε ∧
        IsQuantitativelySymmetric hv k ε 0 s := by
  classical
  rcases Submodule.exists_low_rank_tube_or_separated_vectors
      ((fun ξ : E => s⁻¹ • ξ) '' S) hτ k with ⟨L, _, hL, hnear⟩ | ⟨v, hvS, hsep⟩
  · exact Or.inl ⟨L, hL, fun ξ hξ => hnear _ ⟨ξ, hξ, rfl⟩⟩
  · choose ξ hξ heq using hvS
    have heqv : (fun i => s⁻¹ • ξ i) = v := funext heq
    have hsep' : ∀ i, τ ≤ Metric.infDist (s⁻¹ • ξ i)
        (Submodule.span ℝ ((fun j => s⁻¹ • ξ j) '' Set.Iio i) : Set E) := by
      simpa only [← heqv] using hsep
    exact Or.inr ⟨ξ, hξ, hsep',
      native_symmetry_of_scaled_displacement_bounds hv hs hτ hε hball ξ
        (fun i => hS _ (hξ i)) hsep' hbase (fun i => hcenters _ (hξ i))⟩


end DeGiorgi
end

open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators

noncomputable section
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

variable {d : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
local notation "E" => EuclideanSpace ℝ (Fin d)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem native_physical_tube_of_coordinate_tube
    (g : SmoothRiemannianMetric I M) (x : M) (U : TopologicalSpace.Opens M)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞) {R K s τ : ℝ}
    (hsrc : Ψ.source = Metric.ball (0 : E) R)
    (hval : ∀ z ∈ Ψ.source, (Ψ z : M) = framedExpMap g x z)
    (hsmall : K ^ 2 * R ^ 2 ≤ 1 / 64)
    (hsec : ∀ q ∈ riemannianBallOf g x R, ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2)
    (hs : 0 < s) (hsR : s < R) (hτ : 0 < τ)
    (S : Set E) (hS : ∀ ξ ∈ S, ‖ξ‖ ≤ s)
    (L : Submodule ℝ E)
    (hnear : ∀ ξ ∈ S, Metric.infDist (s⁻¹ • ξ) (L : Set E) < τ) :
    ∀ q ∈ Ψ '' S, ∃ q' ∈ Ψ '' ((L : Set E) ∩ Metric.closedBall (0 : E) s),
      riemannianEDistOf g (q : M) (q' : M) < ENNReal.ofReal ((161 / 160 : ℝ) * τ * s) := by
  intro q hq
  obtain ⟨ξ, hξ, rfl⟩ := hq
  have hproj : ‖L.starProjection ξ‖ ≤ s :=
    (L.norm_starProjection_apply_le ξ).trans (hS ξ hξ)
  have hξsrc : ξ ∈ Ψ.source := by
    rw [hsrc, Metric.mem_ball, dist_zero_right]
    exact (hS ξ hξ).trans_lt hsR
  have hprojsrc : L.starProjection ξ ∈ Ψ.source := by
    rw [hsrc, Metric.mem_ball, dist_zero_right]
    exact hproj.trans_lt hsR
  have hrepr : ξ - L.starProjection ξ =
      s • (s⁻¹ • ξ - L.starProjection (s⁻¹ • ξ)) := by
    simp only [map_smul, smul_sub, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have hdist : dist ξ (L.starProjection ξ) < τ * s := by
    rw [dist_eq_norm, hrepr, norm_smul, Real.norm_of_nonneg hs.le,
      ← dist_eq_norm, L.dist_starProjection_eq_infDist]
    simpa only [mul_comm] using mul_lt_mul_of_pos_left (hnear ξ hξ) hs
  refine ⟨Ψ (L.starProjection ξ), ?_, ?_⟩
  · exact ⟨L.starProjection ξ,
      ⟨L.starProjection_apply_mem ξ,
        by simpa only [Metric.mem_closedBall, dist_zero_right] using hproj⟩, rfl⟩
  · have hchart := riemannianEDistOf_le_of_open_normal_chart
      g x U Ψ hsrc hval hsmall hsec hξsrc hprojsrc
    apply ((DifferentialGeometry.riemannianEDistOf_le_restrictOpen
      g U (Ψ ξ) (Ψ (L.starProjection ξ))).trans hchart).trans_lt
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity :
      0 < (161 / 160 : ℝ) * τ * s)).mpr
    nlinarith

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem native_physical_pinched_set_of_displacement_drop
    (g : SmoothRiemannianMetric I M) (x : M) (U : TopologicalSpace.Opens M)
    [SigmaCompactSpace U]
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞) {R K s τ ε χ A err : ℝ}
    (hsrc : Ψ.source = Metric.ball (0 : E) R)
    (hval : ∀ z ∈ Ψ.source, (Ψ z : M) = framedExpMap g x z)
    (hsmall : K ^ 2 * R ^ 2 ≤ 1 / 64)
    (hsec : ∀ q ∈ riemannianBallOf g x R, ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2)
    {n : ℕ} {u : U → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun q => u q a))
    (hv : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψ z) a) Ψ.source)
    (hs : 0 < s) (hsR : s < R) (W : Set U) (k : ℕ)
    (hτ : 0 < τ) (hε : 0 < ε) (hA : 0 ≤ A)
    (hraw : ∀ ξ : E, ‖ξ‖ ≤ s →
      s ^ (-(d : ℝ)) * (∫ z in Metric.ball (0 : E) s,
        ‖DeGiorgi.weakDifferential hv z (ξ - z)‖ ^ 2) ≤
        A * (correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (4 * s) -
          correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (2 * s)) + err)
    (hbase : correctedIntrinsicDirichletEnergy hu (Ψ 0) K (4 * s) -
      correctedIntrinsicDirichletEnergy hu (Ψ 0) K (2 * s) ≤ χ)
    (hbudget : A * χ + err ≤ volume.real (Metric.ball (0 : E) 1) *
      (ε / DeGiorgi.coneSplittingConstant d τ 1 1)) :
    let S := {ξ : E | ‖ξ‖ ≤ s ∧ Ψ ξ ∈ W ∧
      correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (4 * s) -
        correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (2 * s) ≤ χ}
    ((∃ L : Submodule ℝ E, Module.finrank ℝ L < k ∧
      (∀ ξ ∈ S, Metric.infDist (s⁻¹ • ξ) (L : Set E) < τ) ∧
      ∀ q ∈ Ψ '' S,
        ∃ q' ∈ Ψ '' ((L : Set E) ∩ Metric.closedBall (0 : E) s),
          riemannianEDistOf g (q : M) (q' : M) <
            ENNReal.ofReal ((161 / 160 : ℝ) * τ * s)) ∨
      ∃ ξ : Fin k → E, (∀ i, ξ i ∈ S) ∧
        (∀ i, τ ≤ Metric.infDist (s⁻¹ • ξ i)
          (Submodule.span ℝ ((fun j => s⁻¹ • ξ j) '' Set.Iio i) : Set E)) ∧
        let L := Submodule.span ℝ (Set.range (fun i => s⁻¹ • ξ i))
        Module.finrank ℝ L = k ∧ DeGiorgi.weakSymmetryEnergy hv L 0 s < ε ∧
          DeGiorgi.IsQuantitativelySymmetric hv k ε 0 s) ∧
    (¬ DeGiorgi.IsQuantitativelySymmetric hv k ε 0 s →
      ∃ L : Submodule ℝ E, Module.finrank ℝ L < k ∧
        (∀ ξ ∈ S, Metric.infDist (s⁻¹ • ξ) (L : Set E) < τ) ∧
        ∀ q ∈ Ψ '' S,
          ∃ q' ∈ Ψ '' ((L : Set E) ∩ Metric.closedBall (0 : E) s),
            riemannianEDistOf g (q : M) (q' : M) <
              ENNReal.ofReal ((161 / 160 : ℝ) * τ * s)) := by
  dsimp only
  let S := {ξ : E | ‖ξ‖ ≤ s ∧ Ψ ξ ∈ W ∧
    correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (4 * s) -
      correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (2 * s) ≤ χ}
  have hball : Metric.ball (0 : E) s ⊆ Ψ.source := by
    rw [hsrc]
    exact Metric.ball_subset_ball hsR.le
  have hS : ∀ ξ ∈ S, ‖ξ‖ ≤ s := fun _ hξ => hξ.1
  have hbound (ξ : E) (hξ : ‖ξ‖ ≤ s)
      (hpinch : correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (4 * s) -
        correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (2 * s) ≤ χ) :
      s ^ (-(d : ℝ)) * (∫ z in Metric.ball (0 : E) s,
        ‖DeGiorgi.weakDifferential hv z (ξ - z)‖ ^ 2) ≤
        volume.real (Metric.ball (0 : E) 1) *
          (ε / DeGiorgi.coneSplittingConstant d τ 1 1) := by
    apply ((hraw ξ hξ).trans ?_).trans hbudget
    exact add_le_add (mul_le_mul_of_nonneg_left hpinch hA) le_rfl
  have hselected := DeGiorgi.native_tube_or_separated_symmetry_of_displacement_bounds
    (k := k) hv S hs hτ hε hball hS
    (hbound 0 (by simpa only [norm_zero] using hs.le) hbase)
    (fun ξ hξ => hbound ξ hξ.1 hξ.2.2)
  have htransport (L : Submodule ℝ E)
      (hnear : ∀ ξ ∈ S, Metric.infDist (s⁻¹ • ξ) (L : Set E) < τ) :
      ∀ q ∈ Ψ '' S,
        ∃ q' ∈ Ψ '' ((L : Set E) ∩ Metric.closedBall (0 : E) s),
          riemannianEDistOf g (q : M) (q' : M) <
            ENNReal.ofReal ((161 / 160 : ℝ) * τ * s) :=
    native_physical_tube_of_coordinate_tube g x U Ψ hsrc hval hsmall hsec
      hs hsR hτ S hS L hnear
  rcases hselected with ⟨L, hdim, hnear⟩ | ⟨ξ, hξ, hsep, hdim, hscore, hsym⟩
  · have htube := htransport L hnear
    exact ⟨Or.inl ⟨L, hdim, hnear, htube⟩, fun _ => ⟨L, hdim, hnear, htube⟩⟩
  · exact ⟨Or.inr ⟨ξ, hξ, hsep, hdim, hscore, hsym⟩,
      fun hnot => False.elim (hnot hsym)⟩

variable [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Actual original-drop centers lie in a lower-rank physical tube or supply
separated centers giving positive native symmetry in the same chart. -/
theorem exists_uniform_open_normal_chart_physical_pinched_set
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
          ∀ (_ : IsIntrinsicDomainStationary hu) {Λ : ℝ},
          (∫ q in riemannianBallOf g p 2,
            ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q
              ∂riemannianVolumeMeasure I M g) ≤ Λ →
          let m := (d : ℝ)
          let M₀ := Real.exp ((m + 2) * K ^ 2 * ρ ^ 2 / 2) * ρ ^ (2 - m) * Λ
          let A := (2 / c) * (2 : ℝ) ^ m * (m / (4 * (1 - (2 : ℝ) ^ (-m))))
          let B := (8 / (3 * c)) * (46 / 15 : ℝ) ^ 2 * (2 : ℝ) ^ (m - 2)
          (∀ {r : ℝ}, 0 < r → 4 * r ≤ ρ → ∀ ξ : E, ‖ξ‖ ≤ r →
            IntegrableOn (fun z => ‖DeGiorgi.weakDifferential hv z (ξ - z)‖ ^ 2)
              (Metric.ball (0 : E) r) volume ∧
            r ^ (-m) * (∫ z in Metric.ball (0 : E) r,
              ‖DeGiorgi.weakDifferential hv z (ξ - z)‖ ^ 2) ≤
              A * (correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (4 * r) -
                correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (2 * r)) +
              B * M₀ * K ^ 4 * r ^ 4) ∧
          ∀ {s : ℝ}, 0 < s → 4 * s ≤ ρ → ∀ (W : Set U) (k : ℕ)
            {τ ε χ : ℝ}, 0 < τ → 0 < ε →
            correctedIntrinsicDirichletEnergy hu (Ψ 0) K (4 * s) -
              correctedIntrinsicDirichletEnergy hu (Ψ 0) K (2 * s) ≤ χ →
            A * χ + B * M₀ * K ^ 4 * s ^ 4 ≤
              volume.real (Metric.ball (0 : E) 1) *
                (ε / DeGiorgi.coneSplittingConstant d τ 1 1) →
            let S := {ξ : E | ‖ξ‖ ≤ s ∧ Ψ ξ ∈ W ∧
              correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (4 * s) -
                correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (2 * s) ≤ χ}
            ((∃ L : Submodule ℝ E, Module.finrank ℝ L < k ∧
              (∀ ξ ∈ S, Metric.infDist (s⁻¹ • ξ) (L : Set E) < τ) ∧
              ∀ q ∈ Ψ '' S,
                ∃ q' ∈ Ψ '' ((L : Set E) ∩ Metric.closedBall (0 : E) s),
                  riemannianEDistOf g (q : M) (q' : M) <
                    ENNReal.ofReal ((161 / 160 : ℝ) * τ * s)) ∨
              ∃ ξ : Fin k → E, (∀ i, ξ i ∈ S) ∧
                (∀ i, τ ≤ Metric.infDist (s⁻¹ • ξ i)
                  (Submodule.span ℝ ((fun j => s⁻¹ • ξ j) '' Set.Iio i) : Set E)) ∧
                let L := Submodule.span ℝ (Set.range (fun i => s⁻¹ • ξ i))
                Module.finrank ℝ L = k ∧ DeGiorgi.weakSymmetryEnergy hv L 0 s < ε ∧
                  DeGiorgi.IsQuantitativelySymmetric hv k ε 0 s) ∧
            (¬ DeGiorgi.IsQuantitativelySymmetric hv k ε 0 s →
              ∃ L : Submodule ℝ E, Module.finrank ℝ L < k ∧
                (∀ ξ ∈ S, Metric.infDist (s⁻¹ • ξ) (L : Set E) < τ) ∧
                ∀ q ∈ Ψ '' S,
                  ∃ q' ∈ Ψ '' ((L : Set E) ∩ Metric.closedBall (0 : E) s),
                    riemannianEDistOf g (q : M) (q' : M) <
                      ENNReal.ofReal ((161 / 160 : ℝ) * τ * s)) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  let c := (159 / 160 : ℝ) ^ d
  obtain ⟨Ψ, hsrc, htgt, hval, hdiff, hmaps⟩ :=
    exists_uniform_open_normal_chart_positive_symmetry_of_drop
      g p U hBU hK hι hinj hsec hd x hx
  obtain ⟨hρ, _, hgeo⟩ := squaredDistance_potential_on_uniform_ball
    g p hK hι hinj hsec
  change 0 < ρ at hρ
  have hx' : x.val ∈ riemannianBallOf g p (3 / 2) :=
    riemannianBallOf_mono g p (by norm_num : (1 : ℝ) ≤ 3 / 2) hx
  have hsecx : ∀ q ∈ riemannianBallOf g x.val (2 * ρ),
      ∀ v w : TangentSpace I q,
        LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2 := by
    intro q hq
    apply hsec q ((hgeo x.val hx').1 ?_)
    exact hq.trans_le (ENNReal.ofReal_le_ofReal (by linarith : 2 * ρ ≤ 4 * ρ))
  have hρK : ρ ≤ 1 / (16 * max 1 K) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hmax : 0 < max (1 : ℝ) K := lt_max_of_lt_left zero_lt_one
  have h2K : K * (2 * ρ) ≤ 1 / 8 := by
    have hm := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hmax)).mp hρK
    have hc := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) K) hρ.le
    nlinarith
  have hsmall : K ^ 2 * (2 * ρ) ^ 2 ≤ 1 / 64 := by
    have hs := (sq_le_sq₀ (mul_nonneg hK (by positivity : 0 ≤ 2 * ρ))
      (by norm_num : (0 : ℝ) ≤ 1 / 8)).mpr h2K
    nlinarith
  refine ⟨Ψ, hsrc, htgt, hval, hdiff, ?_⟩
  intro n u hu
  obtain ⟨hv, hgrad, hest⟩ := hmaps hu
  refine ⟨hv, hgrad, ?_⟩
  intro h Λ henergy
  obtain ⟨hdrop, _⟩ := hest h henergy
  refine ⟨hdrop, ?_⟩
  intro s hs hsρ W k τ ε χ hτ hε hbase hbudget
  let m := (d : ℝ)
  let A := (2 / c) * (2 : ℝ) ^ m * (m / (4 * (1 - (2 : ℝ) ^ (-m))))
  have hA : 0 ≤ A := native_drop_coefficient_nonneg hd
  exact native_physical_pinched_set_of_displacement_drop
    g x.val U Ψ hsrc hval hsmall hsecx hu hv hs (by linarith : s < 2 * ρ)
    W k hτ hε hA (fun ξ hξ => (hdrop hs hsρ ξ hξ).2) hbase hbudget

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end

open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators

noncomputable section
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
private theorem native_high_energy_drop_on_uniform_chart
    (g : SmoothRiemannianMetric I M) (p : M)
    (U : TopologicalSpace.Opens M) (hBU : riemannianBallOf g p 2 ⊆ U)
    {K ι : ℝ} (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ z ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g z)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2)
    (x : U) (hx : x.val ∈ riemannianBallOf g p 1) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    ∀ (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞),
      Ψ.source = Metric.ball (0 : E) (2 * ρ) →
      Ψ.target = Subtype.val ⁻¹' riemannianBallOf g x (2 * ρ) →
      ∀ {n : ℕ} {u : U → EuclideanSpace ℝ (Fin n)}
        {hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun q => u q a)},
        IsIntrinsicDomainStationary hu →
        ∀ (W : Set U) {s Rstar Mbase χ : ℝ},
          0 < s → 4 * s ≤ Rstar → Rstar ≤ ρ →
          (∀ q ∈ W, correctedIntrinsicDirichletEnergy hu q K Rstar ≤ Mbase) →
          ∀ ξ : E, ‖ξ‖ ≤ s → Ψ ξ ∈ W →
            Mbase - χ < correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (2 * s) →
            correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (4 * s) -
              correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (2 * s) < χ := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  intro Ψ hsrc htgt n u hu hstat W s Rstar Mbase χ hs hsR hRρ hupper ξ hξ hW hhigh
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  have hρ : 0 < ρ := lt_of_lt_of_le (by positivity : 0 < 4 * s) (hsR.trans hRρ)
  have hρ1 : ρ ≤ 1 / 16 := min_le_left _ _
  have hξΨ : ξ ∈ Ψ.source := by
    rw [hsrc, Metric.mem_ball, dist_zero_right]
    exact hξ.trans_lt (by linarith : s < 2 * ρ)
  have hxy : (Ψ ξ : M) ∈ riemannianBallOf g x.val (2 * ρ) := by
    change Ψ ξ ∈ Subtype.val ⁻¹' riemannianBallOf g x.val (2 * ρ)
    exact htgt ▸ Ψ.map_source hξΨ
  have hy : (Ψ ξ : M) ∈ riemannianBallOf g p (3 / 2) := by
    calc riemannianEDistOf g p (Ψ ξ : M)
        ≤ riemannianEDistOf g p x.val + riemannianEDistOf g x.val (Ψ ξ : M) :=
          riemannianEDistOf_triangle g p x.val (Ψ ξ : M)
      _ < ENNReal.ofReal (1 : ℝ) + ENNReal.ofReal (2 * ρ) := ENNReal.add_lt_add hx hxy
      _ = ENNReal.ofReal (1 + 2 * ρ) :=
          (ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (by positivity)).symm
      _ ≤ ENNReal.ofReal (3 / 2 : ℝ) := ENNReal.ofReal_le_ofReal (by linarith)
  have hmono := monotoneOn_correctedIntrinsicDirichletEnergy_restrictOpen_on_uniform_ball
    g p U hBU hK hι hinj hsec hstat (Ψ ξ) hy
  have h4 := hmono ⟨by positivity, hsR.trans hRρ⟩
    ⟨by linarith, hRρ⟩ hsR
  have hb := h4.trans (hupper _ hW)
  linarith only [hb, hhigh]

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end

open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators

noncomputable section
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
/-- Original-baseline high-energy centers lie in a lower-rank physical tube
unless the base itself has reduced energy. The same chart and witness are kept. -/
theorem exists_uniform_open_normal_chart_high_energy_localization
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
          ∀ (_ : IsIntrinsicDomainStationary hu) {Λ : ℝ},
          (∫ q in riemannianBallOf g p 2,
            ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q
              ∂riemannianVolumeMeasure I M g) ≤ Λ →
          let m := (d : ℝ)
          let M₀ := Real.exp ((m + 2) * K ^ 2 * ρ ^ 2 / 2) * ρ ^ (2 - m) * Λ
          let A := (2 / c) * (2 : ℝ) ^ m * (m / (4 * (1 - (2 : ℝ) ^ (-m))))
          let B := (8 / (3 * c)) * (46 / 15 : ℝ) ^ 2 * (2 : ℝ) ^ (m - 2)
          (∀ {r : ℝ}, 0 < r → 4 * r ≤ ρ → ∀ ξ : E, ‖ξ‖ ≤ r →
            IntegrableOn (fun z => ‖DeGiorgi.weakDifferential hv z (ξ - z)‖ ^ 2)
              (Metric.ball (0 : E) r) volume ∧
            r ^ (-m) * (∫ z in Metric.ball (0 : E) r,
              ‖DeGiorgi.weakDifferential hv z (ξ - z)‖ ^ 2) ≤
              A * (correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (4 * r) -
                correctedIntrinsicDirichletEnergy hu (Ψ ξ) K (2 * r)) +
              B * M₀ * K ^ 4 * r ^ 4) ∧
          ∀ {s Rstar : ℝ}, 0 < s → 4 * s ≤ Rstar → Rstar ≤ ρ →
            ∀ (W : Set U) (k : ℕ) {τ ε χ Mbase : ℝ}, 0 < τ → 0 < ε →
            correctedIntrinsicDirichletEnergy hu (Ψ 0) K Rstar ≤ Mbase →
            (∀ q ∈ W, correctedIntrinsicDirichletEnergy hu q K Rstar ≤ Mbase) →
            A * χ + B * M₀ * K ^ 4 * s ^ 4 ≤
              volume.real (Metric.ball (0 : E) 1) *
                (ε / DeGiorgi.coneSplittingConstant d τ 1 1) →
            ¬ DeGiorgi.IsQuantitativelySymmetric hv k ε 0 s →
            correctedIntrinsicDirichletEnergy hu (Ψ 0) K (2 * s) ≤ Mbase - χ ∨
            ∃ L : Submodule ℝ E, Module.finrank ℝ L < k ∧
              ∀ q ∈ W, riemannianEDistOf g x.val q.val ≤ ENNReal.ofReal s →
                Mbase - χ < correctedIntrinsicDirichletEnergy hu q K (2 * s) →
                ∃ q' ∈ Ψ '' ((L : Set E) ∩ Metric.closedBall (0 : E) s),
                  riemannianEDistOf g (q : M) (q' : M) <
                    ENNReal.ofReal ((161 / 160 : ℝ) * τ * s) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  obtain ⟨Ψ, hsrc, htgt, hval, hdiff, hmaps⟩ :=
    exists_uniform_open_normal_chart_physical_pinched_set
      g p U hBU hK hι hinj hsec hd x hx
  refine ⟨Ψ, hsrc, htgt, hval, hdiff, ?_⟩
  intro n u hu
  obtain ⟨hv, hgrad, hest⟩ := hmaps hu
  refine ⟨hv, hgrad, ?_⟩
  intro hstat Λ henergy
  obtain ⟨hdrop, hpinched⟩ := hest hstat henergy
  refine ⟨hdrop, ?_⟩
  intro s Rstar hs hsR hRρ W k τ ε χ Mbase hτ hε hupper0 hupper hbudget hnot
  by_cases hlow : correctedIntrinsicDirichletEnergy hu (Ψ 0) K (2 * s) ≤ Mbase - χ
  · exact Or.inl hlow
  have hhigh0 : Mbase - χ < correctedIntrinsicDirichletEnergy hu (Ψ 0) K (2 * s) :=
    lt_of_not_ge hlow
  have hbase : correctedIntrinsicDirichletEnergy hu (Ψ 0) K (4 * s) -
      correctedIntrinsicDirichletEnergy hu (Ψ 0) K (2 * s) ≤ χ := by
    apply (native_high_energy_drop_on_uniform_chart
      g p U hBU hK hι hinj hsec x hx Ψ hsrc htgt hstat {Ψ 0}
      hs hsR hRρ (fun q hq => by simpa only [Set.mem_singleton_iff.mp hq] using hupper0)
      0 (by simpa only [norm_zero] using hs.le) (Set.mem_singleton _) hhigh0).le
  let Whigh := {q ∈ W | Mbase - χ < correctedIntrinsicDirichletEnergy hu q K (2 * s)}
  obtain ⟨L, hdim, _, hphysical⟩ :=
    (hpinched hs (hsR.trans hRρ) Whigh k hτ hε hbase hbudget).2 hnot
  refine Or.inr ⟨L, hdim, ?_⟩
  intro q hq hdist hhigh
  have hsρ : s < 2 * ρ := by linarith
  have hqtgt : q ∈ Ψ.target := by
    rw [htgt]
    exact hdist.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith : 0 < 2 * ρ)).mpr hsρ)
  have hnorm : ‖Ψ.symm q‖ ≤ s := by
    rw [norm_symm_eq_riemannianEDist_of_open_normal_chart g x.val U Ψ hsrc hval hqtgt]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist).trans_eq
      (ENNReal.toReal_ofReal hs.le)
  have hqeq : Ψ (Ψ.symm q) = q := Ψ.right_inv hqtgt
  have hqpinch : correctedIntrinsicDirichletEnergy hu q K (4 * s) -
      correctedIntrinsicDirichletEnergy hu q K (2 * s) ≤ χ := by
    have hp := native_high_energy_drop_on_uniform_chart
      g p U hBU hK hι hinj hsec x hx Ψ hsrc htgt hstat W
      hs hsR hRρ hupper (Ψ.symm q) hnorm
      (by simpa only [hqeq] using hq) (by simpa only [hqeq] using hhigh)
    simpa only [hqeq] using hp.le
  exact hphysical q ⟨Ψ.symm q, ⟨hnorm, by simpa only [hqeq] using
    (show q ∈ Whigh from ⟨hq, hhigh⟩), by simpa only [hqeq] using hqpinch⟩, hqeq⟩

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
