/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.QuantitativeStratification.SymmetryIsometry
import HarmonicMaps.Analysis.Sobolev.ParametricWeakTransition
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import HarmonicMaps.QuantitativeStratification.Symmetry
import HarmonicMaps.Analysis.Sobolev.ParametricWeakDifferential
import HarmonicMaps.Analysis.Integration.ParametricL2Bounds
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph.Basic
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean
import Mathlib.Tactic.FieldSimp
import HarmonicMaps.Analysis.HilbertSchmidt.Composition
import HarmonicMaps.Analysis.FiniteDimensional.NormDetBounds
import HarmonicMaps.Analysis.Integration.EuclideanParametricVolume
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorphTrans
import HarmonicMaps.Topology.Manifold.PartialDiffeomorphInverseBounds

/-! # Full weak symmetry scores under retained chart transitions

Both tangential and perpendicular radial terms use the same original weak
gradient and supplied coordinate witnesses. Actual Jacobian and image bounds
give the enlarged-ball integral comparison with exact volume coefficients.
-/
noncomputable section
open Manifold Set
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace ContinuousLinearMap
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem transition_norm_add_sq_le_two_mul (v w : F) :
    ‖v + w‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  nlinarith only [norm_add_sq_real v w, norm_sub_sq_real v w, sq_nonneg ‖v - w‖]

private theorem transition_score_integrand_le
    (Lx Ly : E →L[ℝ] F) (D : E →L[ℝ] E) (A : E ≃ₗᵢ[ℝ] E)
    (P : Submodule ℝ E) (s t : E) {η R : ℝ}
    (hchain : Lx = Ly.comp D)
    (hD : ‖D - A.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ η)
    (haffine : ‖t - A s‖ ≤ η * ‖s‖) (hs : ‖s‖ ≤ R) :
    R ^ 2 * (Lx.comp P.subtypeL).hilbertSchmidtInner (Lx.comp P.subtypeL) +
        ‖Lx (Pᗮ.starProjection s)‖ ^ 2 ≤
      2 * (R ^ 2 *
          (Ly.comp (P.map A.toLinearEquiv.toLinearMap).subtypeL).hilbertSchmidtInner
            (Ly.comp (P.map A.toLinearEquiv.toLinearMap).subtypeL) +
        ‖Ly ((P.map A.toLinearEquiv.toLinearMap)ᗮ.starProjection t)‖ ^ 2) +
      10 * η ^ 2 * R ^ 2 * Ly.hilbertSchmidtInner Ly := by
  classical
  let Ac : E →L[ℝ] E := A.toContinuousLinearEquiv.toContinuousLinearMap
  let Q := P.map A.toLinearEquiv.toLinearMap
  let b := stdOrthonormalBasis ℝ P
  let bQ : OrthonormalBasis (Fin (Module.finrank ℝ P)) ℝ Q :=
    b.map (A.submoduleMap P)
  have hη : 0 ≤ η := (norm_nonneg (D - Ac)).trans hD
  have hsplit (v : P) : Lx v = Ly (A v) + Ly ((D - Ac) v) := by
    rw [hchain]
    change Ly (D v) = Ly (A v) + Ly (D v - A v)
    rw [map_sub]
    abel
  have hplane :
      ((Ly.comp Ac).comp P.subtypeL).hilbertSchmidtInner
          ((Ly.comp Ac).comp P.subtypeL) =
        (Ly.comp Q.subtypeL).hilbertSchmidtInner (Ly.comp Q.subtypeL) := by
    rw [hilbertSchmidtInner_eq_sum b, hilbertSchmidtInner_eq_sum bQ]
    rfl
  have hsum :
      (Lx.comp P.subtypeL).hilbertSchmidtInner (Lx.comp P.subtypeL) ≤
        2 * ((Ly.comp Ac).comp P.subtypeL).hilbertSchmidtInner
          ((Ly.comp Ac).comp P.subtypeL) +
        2 * ((Ly.comp (D - Ac)).comp P.subtypeL).hilbertSchmidtInner
          ((Ly.comp (D - Ac)).comp P.subtypeL) := by
    calc
      (Lx.comp P.subtypeL).hilbertSchmidtInner (Lx.comp P.subtypeL) =
          ∑ i, ‖Lx (b i)‖ ^ 2 := by
        rw [hilbertSchmidtInner_eq_sum b]
        simp only [comp_apply, Submodule.subtypeL_apply, real_inner_self_eq_norm_sq]
      _ ≤ ∑ i, (2 * ‖Ly (A (b i))‖ ^ 2 + 2 * ‖Ly ((D - Ac) (b i))‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        rw [hsplit]
        exact transition_norm_add_sq_le_two_mul _ _
      _ = _ := by
        rw [hilbertSchmidtInner_eq_sum b, hilbertSchmidtInner_eq_sum b]
        simp only [comp_apply, Submodule.subtypeL_apply, real_inner_self_eq_norm_sq,
          Finset.sum_add_distrib, Finset.mul_sum]
        rfl
  have herror := hilbertSchmidtInner_comp_sub_restrict_le Ly D Ac P hD
  have htangent :
      (Lx.comp P.subtypeL).hilbertSchmidtInner (Lx.comp P.subtypeL) ≤
        2 * (Ly.comp Q.subtypeL).hilbertSchmidtInner (Ly.comp Q.subtypeL) +
        2 * η ^ 2 * Ly.hilbertSchmidtInner Ly := by
    rw [hplane] at hsum
    linarith
  have hproj : A (Pᗮ.starProjection s) = Qᗮ.starProjection (A s) := by
    have h := A.toLinearIsometry.map_starProjection Pᗮ s
    change A (Pᗮ.starProjection s) =
      (Pᗮ.map A.toLinearEquiv.toLinearMap).starProjection (A s) at h
    simpa only [Submodule.map_orthogonal_equiv] using h
  let v : E := D (Pᗮ.starProjection s) - Qᗮ.starProjection t
  have hvdecomp : v = (D - Ac) (Pᗮ.starProjection s) +
      Qᗮ.starProjection (A s - t) := by
    change D (Pᗮ.starProjection s) - Qᗮ.starProjection t =
      (D (Pᗮ.starProjection s) - A (Pᗮ.starProjection s)) +
        Qᗮ.starProjection (A s - t)
    rw [map_sub, ← hproj]
    abel
  have hv : ‖v‖ ≤ 2 * η * R := by
    calc
      ‖v‖ = ‖(D - Ac) (Pᗮ.starProjection s) +
          Qᗮ.starProjection (A s - t)‖ := congrArg norm hvdecomp
      _ ≤ ‖(D - Ac) (Pᗮ.starProjection s)‖ +
          ‖Qᗮ.starProjection (A s - t)‖ := norm_add_le _ _
      _ ≤ ‖D - Ac‖ * ‖Pᗮ.starProjection s‖ + ‖A s - t‖ :=
        add_le_add ((D - Ac).le_opNorm _) (Qᗮ.norm_starProjection_apply_le _)
      _ ≤ η * ‖Pᗮ.starProjection s‖ + η * ‖s‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
          (by simpa only [norm_sub_rev] using haffine)
      _ ≤ η * ‖s‖ + η * ‖s‖ :=
        add_le_add (mul_le_mul_of_nonneg_left
          (Pᗮ.norm_starProjection_apply_le s) hη) le_rfl
      _ ≤ 2 * η * R := by
        nlinarith only [mul_le_mul_of_nonneg_left hs hη]
  have hvsq : ‖v‖ ^ 2 ≤ 4 * η ^ 2 * R ^ 2 := by
    calc
      ‖v‖ ^ 2 ≤ (2 * η * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv 2
      _ = 4 * η ^ 2 * R ^ 2 := by ring
  have hLv : ‖Ly v‖ ^ 2 ≤ 4 * η ^ 2 * R ^ 2 * Ly.hilbertSchmidtInner Ly := by
    calc
      ‖Ly v‖ ^ 2 ≤ Ly.hilbertSchmidtInner Ly * ‖v‖ ^ 2 :=
        Ly.norm_apply_sq_le_hilbertSchmidtInner_mul v
      _ ≤ Ly.hilbertSchmidtInner Ly * (4 * η ^ 2 * R ^ 2) :=
        mul_le_mul_of_nonneg_left hvsq (hilbertSchmidtInner_self_nonneg Ly)
      _ = 4 * η ^ 2 * R ^ 2 * Ly.hilbertSchmidtInner Ly := by ring
  have hradial : ‖Lx (Pᗮ.starProjection s)‖ ^ 2 ≤
      2 * ‖Ly (Qᗮ.starProjection t)‖ ^ 2 +
        8 * η ^ 2 * R ^ 2 * Ly.hilbertSchmidtInner Ly := by
    have hsplitRadial : Lx (Pᗮ.starProjection s) =
        Ly (Qᗮ.starProjection t) + Ly v := by
      rw [hchain]
      change Ly (D (Pᗮ.starProjection s)) =
        Ly (Qᗮ.starProjection t) + Ly (D (Pᗮ.starProjection s) - Qᗮ.starProjection t)
      rw [map_sub]
      abel
    rw [hsplitRadial]
    have htwo := transition_norm_add_sq_le_two_mul (Ly (Qᗮ.starProjection t)) (Ly v)
    linarith
  have hscaled := mul_le_mul_of_nonneg_left htangent (sq_nonneg R)
  change R ^ 2 * (Lx.comp P.subtypeL).hilbertSchmidtInner (Lx.comp P.subtypeL) +
      ‖Lx (Pᗮ.starProjection s)‖ ^ 2 ≤
    2 * (R ^ 2 * (Ly.comp Q.subtypeL).hilbertSchmidtInner (Ly.comp Q.subtypeL) +
      ‖Ly (Qᗮ.starProjection t)‖ ^ 2) + 10 * η ^ 2 * R ^ 2 * Ly.hilbertSchmidtInner Ly
  nlinarith only [hscaled, hradial]

end ContinuousLinearMap

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {d n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- The actual symmetry integrand in the source chart, centered at `a`, is
controlled by the target integrand centered at `b` and the full target energy.
Both witnesses retain their pairings against the same original weak gradient. -/
theorem symmetry_integrand_le_of_chart_transition
    {g : SmoothRiemannianMetric I M} {u : M → EuclideanSpace ℝ (Fin n)}
    {G : Fin n → (q : M) → TangentSpace I q}
    (Ψx Ψy : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hx : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψx z) j) Ψx.source)
    (hy : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψy z) j) Ψy.source)
    (hpairx : ∀ z ∈ Ψx.source, ∀ w j,
      (DeGiorgi.weakDifferential hx z w) j =
        g.inner (Ψx z) (G j (Ψx z)) (mfderiv 𝓘(ℝ, E) I Ψx z w))
    (hpairy : ∀ z ∈ Ψy.source, ∀ w j,
      (DeGiorgi.weakDifferential hy z w) j =
        g.inner (Ψy z) (G j (Ψy z)) (mfderiv 𝓘(ℝ, E) I Ψy z w))
    (A : E ≃ₗᵢ[ℝ] E) (P : Submodule ℝ E) (a b : E)
    {z : E} (hz : z ∈ (Ψx.trans Ψy.symm).source) {η R : ℝ}
    (hD : ‖fderiv ℝ (Ψx.trans Ψy.symm) z -
      A.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ η)
    (haffine : ‖(Ψx.trans Ψy.symm) z - b - A (z - a)‖ ≤ η * ‖z - a‖)
    (hzR : ‖z - a‖ ≤ R) :
    R ^ 2 * DeGiorgi.weakTangentialEnergyDensity hx P z +
        ‖DeGiorgi.weakDifferential hx z (Pᗮ.starProjection (z - a))‖ ^ 2 ≤
      2 * (R ^ 2 * DeGiorgi.weakTangentialEnergyDensity hy
          (P.map A.toLinearEquiv.toLinearMap) ((Ψx.trans Ψy.symm) z) +
        ‖DeGiorgi.weakDifferential hy ((Ψx.trans Ψy.symm) z)
          ((P.map A.toLinearEquiv.toLinearMap)ᗮ.starProjection
            ((Ψx.trans Ψy.symm) z - b))‖ ^ 2) +
      10 * η ^ 2 * R ^ 2 * DeGiorgi.weakEnergyDensity hy ((Ψx.trans Ψy.symm) z) := by
  have hchain := weakDifferential_eq_comp_chart_transition
    Ψx Ψy hx hy hpairx hpairy hz
  have h := ContinuousLinearMap.transition_score_integrand_le
    (DeGiorgi.weakDifferential hx z)
    (DeGiorgi.weakDifferential hy ((Ψx.trans Ψy.symm) z))
    (fderiv ℝ (Ψx.trans Ψy.symm) z) A P (z - a) ((Ψx.trans Ψy.symm) z - b)
    hchain hD haffine hzR
  simpa only [DeGiorgi.weakTangentialEnergyDensity,
    DeGiorgi.weakDifferential_hilbertSchmidtInner_self] using h

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end

noncomputable section
open Manifold Set MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

private theorem integrableOn_euclidean_metric_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ) (S : Set E) :
    IntegrableOn f S (riemannianVolumeMeasure 𝓘(ℝ, E) E euclideanMetric) ↔
      IntegrableOn f S volume := by
  borelize E
  rw [riemannianVolumeMeasure_euclideanMetric]

private theorem setIntegral_euclidean_metric_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (f : E → ℝ) (S : Set E) :
    (∫ z in S, f z ∂riemannianVolumeMeasure 𝓘(ℝ, E) E euclideanMetric) =
      ∫ z in S, f z ∂volume := by
  borelize E
  rw [riemannianVolumeMeasure_euclideanMetric]

variable {d n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- An actual retained transition transports the complete weak symmetry score
to its enlarged target ball. Its lower Jacobian and the exact ball-volume ratio
are explicit, and the error uses the full target weak energy, with no factor
one half or extra dimension factor. No integration or weak chain rule is assumed. -/
theorem weakSymmetryEnergy_le_of_chart_transition
    {g : SmoothRiemannianMetric I M} {u : M → EuclideanSpace ℝ (Fin n)}
    {G : Fin n → (q : M) → TangentSpace I q}
    (Ψx Ψy : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hx : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψx z) j) Ψx.source)
    (hy : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψy z) j) Ψy.source)
    (hpairx : ∀ z ∈ Ψx.source, ∀ w j,
      (DeGiorgi.weakDifferential hx z w) j =
        g.inner (Ψx z) (G j (Ψx z)) (mfderiv 𝓘(ℝ, E) I Ψx z w))
    (hpairy : ∀ z ∈ Ψy.source, ∀ w j,
      (DeGiorgi.weakDifferential hy z w) j =
        g.inner (Ψy z) (G j (Ψy z)) (mfderiv 𝓘(ℝ, E) I Ψy z w))
    (A : E ≃ₗᵢ[ℝ] E) (P : Submodule ℝ E) (a b : E)
    {η R : ℝ} (hη : 0 ≤ η) (hηsmall : η < 1) (hR : 0 < R)
    (hsource : Metric.ball a R ⊆ (Ψx.trans Ψy.symm).source)
    (htarget : Metric.ball b ((1 + η) * R) ⊆ Ψy.source)
    (hD : ∀ z ∈ Metric.ball a R,
      ‖fderiv ℝ (Ψx.trans Ψy.symm) z -
        A.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ η)
    (haffine : ∀ z ∈ Metric.ball a R,
      ‖(Ψx.trans Ψy.symm) z - b - A (z - a)‖ ≤ η * ‖z - a‖) :
    DeGiorgi.weakSymmetryEnergy hx P a R ≤
      (2 * volume.real (Metric.ball b ((1 + η) * R)) /
          ((1 - η) ^ d * volume.real (Metric.ball a R))) *
        DeGiorgi.weakSymmetryEnergy hy (P.map A.toLinearEquiv.toLinearMap)
          b ((1 + η) * R) +
      (10 * η ^ 2 * R ^ 2 / ((1 - η) ^ d * volume.real (Metric.ball a R))) *
        ∫ y in Metric.ball b ((1 + η) * R), DeGiorgi.weakEnergyDensity hy y := by
  classical
  let T := Ψx.trans Ψy.symm
  let T₁ := DifferentialGeometry.PartialDiffeomorph.ofLE T
    (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  let Q := P.map A.toLinearEquiv.toLinearMap
  let Rplus := (1 + η) * R
  let S := Metric.ball a R
  let B := Metric.ball b Rplus
  let c := (1 - η) ^ d
  let C := 10 * η ^ 2 * R ^ 2
  let fx : E → ℝ := fun z => R ^ 2 * DeGiorgi.weakTangentialEnergyDensity hx P z +
    ‖DeGiorgi.weakDifferential hx z (Pᗮ.starProjection (z - a))‖ ^ 2
  let fy : E → ℝ := fun y => Rplus ^ 2 * DeGiorgi.weakTangentialEnergyDensity hy Q y +
    ‖DeGiorgi.weakDifferential hy y (Qᗮ.starProjection (y - b))‖ ^ 2
  let f : E → ℝ := fun y => 2 * fy y + C * DeGiorgi.weakEnergyDensity hy y
  have hS : MeasurableSet S := measurableSet_ball
  have hc : 0 < c := pow_pos (sub_pos.mpr hηsmall) _
  have hC : 0 ≤ C := by positivity
  have hfactor : 0 < 1 + η := by linarith
  have hRplus : 0 < Rplus := mul_pos hfactor hR
  have hRRplus : R ≤ Rplus := by
    dsimp [Rplus]
    nlinarith only [mul_nonneg hη hR.le]
  have hRsq : R ^ 2 ≤ Rplus ^ 2 := pow_le_pow_left₀ hR.le hRRplus 2
  have hsourceX : S ⊆ Ψx.source := fun z hz => (hsource hz).1
  have himage : T '' S ⊆ B := by
    rintro y ⟨z, hz, rfl⟩
    have hzR : ‖z - a‖ < R := by simpa only [S, Metric.mem_ball, dist_eq_norm] using hz
    have hnorm : ‖T z - b‖ ≤ (1 + η) * ‖z - a‖ := by
      calc
        ‖T z - b‖ = ‖(T z - b - A (z - a)) + A (z - a)‖ := by
          rw [sub_add_cancel]
        _ ≤ ‖T z - b - A (z - a)‖ + ‖A (z - a)‖ := norm_add_le _ _
        _ ≤ η * ‖z - a‖ + ‖z - a‖ := by
          rw [A.norm_map]
          exact add_le_add (haffine z hz) le_rfl
        _ = (1 + η) * ‖z - a‖ := by ring
    have hlt := hnorm.trans_lt (mul_lt_mul_of_pos_left hzR hfactor)
    simpa only [B, Rplus, Metric.mem_ball, dist_eq_norm] using hlt
  let basis := stdOrthonormalBasis ℝ E
  have hJ : ∀ z ∈ S,
      c ≤ orthonormalParamDensity
        (euclideanMetric : SmoothRiemannianMetric 𝓘(ℝ, E) E) T₁ basis z := by
    intro z hz
    rw [orthonormalParamDensity_euclideanMetric_eq_abs_det]
    have h := (ContinuousLinearMap.abs_det_bounds_of_norm_sub_linearIsometryEquiv_le
      (fderiv ℝ T z) A hηsmall.le (hD z hz)).1
    simpa only [c, T₁, DifferentialGeometry.PartialDiffeomorph.ofLE_toPartialEquiv,
      finrank_euclideanSpace_fin] using h
  have hfx : IntegrableOn fx S :=
    (((DeGiorgi.integrable_weakTangentialEnergyDensity hx P).mono_set hsourceX).const_mul
      (R ^ 2)).add
      (DeGiorgi.memLp_weakDifferential_apply_linear_sub_on_ball
        hx a hsourceX Pᗮ.starProjection).norm.integrable_sq
  have hfy : IntegrableOn fy B :=
    (((DeGiorgi.integrable_weakTangentialEnergyDensity hy Q).mono_set htarget).const_mul
      (Rplus ^ 2)).add
      (DeGiorgi.memLp_weakDifferential_apply_linear_sub_on_ball
        hy b htarget Qᗮ.starProjection).norm.integrable_sq
  have he : IntegrableOn (DeGiorgi.weakEnergyDensity hy) B :=
    (DeGiorgi.integrable_weakEnergyDensity hy).mono_set htarget
  have hf : IntegrableOn f B := (hfy.const_mul 2).add (he.const_mul C)
  have hfy0 (y : E) : 0 ≤ fy y :=
    add_nonneg (mul_nonneg (sq_nonneg _) (DeGiorgi.weakTangentialEnergyDensity_nonneg
      hy Q y)) (sq_nonneg _)
  have hf0 (y : E) : 0 ≤ f y :=
    add_nonneg (mul_nonneg (by norm_num) (hfy0 y))
      (mul_nonneg hC (DeGiorgi.weakEnergyDensity_nonneg hy y))
  have hfimage : IntegrableOn f (T₁ '' S)
      (riemannianVolumeMeasure 𝓘(ℝ, E) E (euclideanMetric : SmoothRiemannianMetric 𝓘(ℝ, E) E)) := by
    exact (integrableOn_euclidean_metric_iff f _).mpr (hf.mono_set himage)
  have hfcomp : IntegrableOn (fun z => f (T z)) S :=
    integrableOn_comp_parametrization_of_density_lower_bound
      (euclideanMetric : SmoothRiemannianMetric 𝓘(ℝ, E) E) T₁ basis hS hsource hc hJ hfimage
  have htransfer : (∫ z in S, f (T z)) ≤ (∫ y in T '' S, f y) / c := by
    have h := integral_comp_parametrization_le_of_density_lower_bound
      (euclideanMetric : SmoothRiemannianMetric 𝓘(ℝ, E) E) T₁ basis hS hsource hc hJ hfimage
      (fun y _ => hf0 y)
    simpa only [setIntegral_euclidean_metric_eq, T₁,
      DifferentialGeometry.PartialDiffeomorph.ofLE_toPartialEquiv] using h
  have hpoint (z : E) (hz : z ∈ S) : fx z ≤ f (T z) := by
    have hzR : ‖z - a‖ ≤ R := by
      exact (show ‖z - a‖ < R by
        simpa only [S, Metric.mem_ball, dist_eq_norm] using hz).le
    have h := symmetry_integrand_le_of_chart_transition Ψx Ψy hx hy hpairx hpairy
      A P a b (hsource hz) (hD z hz) (haffine z hz) hzR
    have hs := mul_le_mul_of_nonneg_right hRsq
      (DeGiorgi.weakTangentialEnergyDensity_nonneg hy Q (T z))
    dsimp only [fx, fy, f, C]
    change R ^ 2 * DeGiorgi.weakTangentialEnergyDensity hx P z +
        ‖DeGiorgi.weakDifferential hx z (Pᗮ.starProjection (z - a))‖ ^ 2 ≤
      2 * (Rplus ^ 2 * DeGiorgi.weakTangentialEnergyDensity hy Q (T z) +
        ‖DeGiorgi.weakDifferential hy (T z)
          (Qᗮ.starProjection (T z - b))‖ ^ 2) +
      10 * η ^ 2 * R ^ 2 * DeGiorgi.weakEnergyDensity hy (T z)
    linarith only [h, hs]
  have hmain : (∫ z in S, fx z) ≤ (∫ y in B, f y) / c := by
    calc
      (∫ z in S, fx z) ≤ ∫ z in S, f (T z) :=
        integral_mono_ae hfx hfcomp (ae_restrict_of_forall_mem hS hpoint)
      _ ≤ (∫ y in T '' S, f y) / c := htransfer
      _ ≤ (∫ y in B, f y) / c := by
        apply div_le_div_of_nonneg_right _ hc.le
        exact setIntegral_mono_set hf (Eventually.of_forall hf0)
          (Eventually.of_forall fun y hy => himage hy)
  have hVS : 0 < volume.real S := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume a hR).ne'
    (measure_ball_lt_top (μ := (volume : Measure E))).ne
  have hVB : 0 < volume.real B := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume b hRplus).ne'
    (measure_ball_lt_top (μ := (volume : Measure E))).ne
  have hscoreX : DeGiorgi.weakSymmetryEnergy hx P a R =
      (volume.real S)⁻¹ * ∫ z in S, fx z := by
    rw [DeGiorgi.weakSymmetryEnergy, setAverage_eq, smul_eq_mul]
  have hscoreY : DeGiorgi.weakSymmetryEnergy hy Q b Rplus =
      (volume.real B)⁻¹ * ∫ y in B, fy y := by
    rw [DeGiorgi.weakSymmetryEnergy, setAverage_eq, smul_eq_mul]
  have hintegralY : (∫ y in B, fy y) =
      volume.real B * DeGiorgi.weakSymmetryEnergy hy Q b Rplus := by
    rw [hscoreY]
    field_simp [hVB.ne']
  have hfexpand : (∫ y in B, f y) =
      2 * (volume.real B * DeGiorgi.weakSymmetryEnergy hy Q b Rplus) +
        C * ∫ y in B, DeGiorgi.weakEnergyDensity hy y := by
    change (∫ y in B, 2 * fy y + C * DeGiorgi.weakEnergyDensity hy y) = _
    rw [integral_add (hfy.const_mul 2) (he.const_mul C),
      integral_const_mul, integral_const_mul, hintegralY]
  change DeGiorgi.weakSymmetryEnergy hx P a R ≤
    (2 * volume.real B / (c * volume.real S)) *
      DeGiorgi.weakSymmetryEnergy hy Q b Rplus +
    (C / (c * volume.real S)) * ∫ y in B, DeGiorgi.weakEnergyDensity hy y
  rw [hscoreX]
  calc
    (volume.real S)⁻¹ * (∫ z in S, fx z) ≤
        (volume.real S)⁻¹ * ((∫ y in B, f y) / c) :=
      mul_le_mul_of_nonneg_left hmain (inv_nonneg.mpr hVS.le)
    _ = _ := by
      rw [hfexpand]
      field_simp [hc.ne', hVS.ne']

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end

noncomputable section
open Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {d n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- A forward error below one half gives the reverse full symmetry-score
comparison on every covered smaller ball. Both actual chart-domain
containments are derived, and the transported plane returns to `P`. -/
theorem weakSymmetryEnergy_reverse_le_of_chart_transition
    {g : SmoothRiemannianMetric I M} {u : M → EuclideanSpace ℝ (Fin n)}
    {G : Fin n → (q : M) → TangentSpace I q}
    (Ψx Ψy : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hx : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψx z) j) Ψx.source)
    (hy : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψy z) j) Ψy.source)
    (hpairx : ∀ z ∈ Ψx.source, ∀ w j,
      (DeGiorgi.weakDifferential hx z w) j =
        g.inner (Ψx z) (G j (Ψx z)) (mfderiv 𝓘(ℝ, E) I Ψx z w))
    (hpairy : ∀ z ∈ Ψy.source, ∀ w j,
      (DeGiorgi.weakDifferential hy z w) j =
        g.inner (Ψy z) (G j (Ψy z)) (mfderiv 𝓘(ℝ, E) I Ψy z w))
    (A : E ≃ₗᵢ[ℝ] E) (P : Submodule ℝ E) (a b : E)
    {η R r : ℝ} (hη : 0 ≤ η) (hηhalf : η < 1 / 2)
    (hr : 0 < r) (hrR : r ≤ (1 - η) * R)
    (hsource : Metric.closedBall a R ⊆ (Ψx.trans Ψy.symm).source)
    (hanchor : (Ψx.trans Ψy.symm) a = b)
    (hD : ∀ z ∈ Metric.closedBall a R,
      ‖fderiv ℝ (Ψx.trans Ψy.symm) z -
        A.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ η)
    (haffine : ∀ z ∈ Metric.closedBall a R,
      ‖(Ψx.trans Ψy.symm) z - b - A (z - a)‖ ≤ η * ‖z - a‖) :
    let ηinv := η / (1 - η)
    let rplus := (1 + ηinv) * r
    Metric.ball b r ⊆ (Ψy.trans Ψx.symm).source ∧
      Metric.ball a rplus ⊆ Ψx.source ∧
      DeGiorgi.weakSymmetryEnergy hy (P.map A.toLinearEquiv.toLinearMap) b r ≤
        (2 * volume.real (Metric.ball a rplus) /
            ((1 - ηinv) ^ d * volume.real (Metric.ball b r))) *
          DeGiorgi.weakSymmetryEnergy hx P a rplus +
        (10 * ηinv ^ 2 * r ^ 2 /
            ((1 - ηinv) ^ d * volume.real (Metric.ball b r))) *
          ∫ z in Metric.ball a rplus, DeGiorgi.weakEnergyDensity hx z := by
  classical
  let T := Ψx.trans Ψy.symm
  let T₁ := DifferentialGeometry.PartialDiffeomorph.ofLE T
    (by norm_num : (1 : ℕ∞ω) ≤ ∞)
  let S := Ψy.trans Ψx.symm
  let Q := P.map A.toLinearEquiv.toLinearMap
  let ηinv := η / (1 - η)
  let rplus := (1 + ηinv) * r
  have hηone : η < 1 := by linarith
  have hden : 0 < 1 - η := sub_pos.mpr hηone
  have hR : 0 < R := pos_of_mul_pos_right (hr.trans_le hrR) hden.le
  have hηinv : 0 ≤ ηinv := div_nonneg hη hden.le
  have hηinvone : ηinv < 1 := by
    apply (div_lt_iff₀ hden).mpr
    linarith
  have hreverseEquiv : T₁.symm.toPartialEquiv = S.toPartialEquiv := rfl
  have hreverseSource : T₁.target = S.source :=
    congrArg PartialEquiv.source hreverseEquiv
  have hreverseFun : (T₁.symm : E → E) = (S : E → E) :=
    congrArg (fun e : PartialEquiv E E => (e : E → E)) hreverseEquiv
  have hcover : Metric.ball b ((1 - η) * R) ⊆ T₁ '' Metric.ball a R :=
    _root_.PartialDiffeomorph.ball_subset_image_ball_of_fderiv_sub_isometry_le
      T₁ A hR.le hη hηone hsource hanchor hD
  have hbounds := _root_.PartialDiffeomorph.inverse_bounds_on_image
    T₁ A hsource (Metric.mem_closedBall_self hR.le) hanchor hη hηone hD haffine
  have hqueryImage (w : E) (hw : w ∈ Metric.ball b r) :
      w ∈ T₁ '' Metric.closedBall a R := by
    obtain ⟨z, hz, hzw⟩ := hcover (Metric.ball_subset_ball hrR hw)
    exact ⟨z, Metric.ball_subset_closedBall hz, hzw⟩
  have hreverseDomain : Metric.ball b r ⊆ S.source := by
    intro w hw
    rw [← hreverseSource]
    exact (hbounds.2.2 w (hqueryImage w hw)).1
  have hreverseD : ∀ w ∈ Metric.ball b r,
      ‖fderiv ℝ S w - A.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ ηinv := by
    intro w hw
    rw [← hreverseFun]
    exact (hbounds.2.2 w (hqueryImage w hw)).2.2.1
  have hreverseAffine : ∀ w ∈ Metric.ball b r,
      ‖S w - a - A.symm (w - b)‖ ≤ ηinv * ‖w - b‖ := by
    intro w hw
    rw [← hreverseFun]
    exact (hbounds.2.2 w (hqueryImage w hw)).2.2.2
  have hrplusEq : rplus = r / (1 - η) := by
    dsimp only [rplus, ηinv]
    field_simp [hden.ne']
    ring
  have hrplusR : rplus ≤ R := by
    rw [hrplusEq]
    apply (div_le_iff₀ hden).mpr
    simpa only [mul_comm] using hrR
  have hreverseTarget : Metric.ball a rplus ⊆ Ψx.source := by
    intro z hz
    exact (hsource (Metric.ball_subset_closedBall (Metric.ball_subset_ball hrplusR hz))).1
  have hplane : Q.map A.symm.toLinearEquiv.toLinearMap = P := by
    ext v
    constructor
    · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
      change A.symm (A z) ∈ P
      rw [A.symm_apply_apply]
      exact hz
    · intro hv
      exact ⟨A v, ⟨v, hv, rfl⟩, A.symm_apply_apply v⟩
  refine ⟨hreverseDomain, hreverseTarget, ?_⟩
  have h := weakSymmetryEnergy_le_of_chart_transition Ψy Ψx hy hx hpairy hpairx
    A.symm Q b a hηinv hηinvone hr hreverseDomain hreverseTarget
    hreverseD hreverseAffine
  simpa only [hplane] using h

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
