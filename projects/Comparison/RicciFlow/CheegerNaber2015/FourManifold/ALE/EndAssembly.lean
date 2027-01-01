/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ALE.OutwardGluing
import RicciFlow.CheegerNaber2015.FourManifold.ALE.OutwardParameters
import RicciFlow.CheegerNaber2015.FourManifold.ALE.EndCover
import RicciFlow.CheegerNaber2015.FourManifold.ALE.Comparable

/-! Exhaustion by the one corrected smooth quotient chart at infinity. -/
noncomputable section
open Manifold Metric Set
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation "X" Q => positiveRadius × RoundSphereQuotient.Q Q
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- One partial diffeomorphism on the full exterior agrees locally with the actual corrected
original shell maps. Its complement in the original complete manifold is compact. -/
theorem exists_original_exterior_of_outward_gauges (g : SmoothRiemannianMetric (𝓡 4) M)
    (hg : RiemannianMetricComplete g) (p : M) (Q : RoundSphereQuotient V 3)
    (s : ℕ → ℝ) (hs : ∀ i, 0 < s i) (hd : ∀ i, s (i + 1) = 2 * s i)
    (e : ℕ → PartialDiffeomorph J (𝓡 4) (X Q) M ∞) (δ : ℕ → ℝ) (hδ : ∀ i, δ i ≤ 1 / 512)
    (he : ∀ i, IsMarkedC1RoundShellApproximation Q
      (scaleMetric ((s i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (hs i))) g) p (1 / 4) 3 (δ i) (e i))
    (H : ∀ i, DyadicShellGauge Q Q (e (i + 1)) (e i) (δ i)) :
    ∃ P : PartialDiffeomorph J (𝓡 4) (X Q) M ∞,
      P.source = {z | 11 / 16 * s 0 < z.1.val} ∧ IsCompact P.targetᶜ ∧
      {y | s 0 ≤ (riemannianEDistOf g y p).toReal} ⊆ P.target ∧
      ∀ i z, z.1.val ∈ Ioo (11 / 16 * s i) (23 / 16 * s i) →
        P z = correctedOutwardShell H (roundShellDilation Q (s 0)⁻¹ (inv_pos.mpr (hs 0))) i z := by
  let D := roundShellDilation Q (s 0)⁻¹ (inv_pos.mpr (hs 0))
  let ρ (z : X Q) := z.1.val
  let d (y : M) := (riemannianEDistOf g y p).toReal
  have hD (z : X Q) : (D z).1.val = z.1.val / s 0 := by change (s 0)⁻¹*_ = _; rw [div_eq_inv_mul]
  have hdist (i : ℕ) (y : M) : (riemannianEDistOf (scaleMetric ((s i)⁻¹^2)
      (sq_pos_of_pos (inv_pos.mpr (hs i))) g) y p).toReal = d y/s i := by
    rw [edistOf_scale,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sqrt_sq (inv_pos.mpr (hs i)).le,div_eq_inv_mul]
  let C := correctedOutwardParameter H D
  let f := correctedOutwardShell H D
  have herr (i : ℕ) (z : X Q) : |ρ (C i z) - ρ z/s i| ≤ 2*δ i :=
    correctedOutwardParameter_radius H D hd hD i z
  have hcore (i : ℕ) (z : X Q) (hz : ρ z ∈ Ioo (11/16*s i) (23/16*s i)) :
      ρ (C i z) ∈ Icc (1/4) 3 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (herr i z)
    have h₃ := (lt_div_iff₀ (hs i)).mpr hz.1
    have h₄ := (div_lt_iff₀ (hs i)).mpr hz.2
    constructor <;> linarith [hδ i]
  have hf (i : ℕ) (z : X Q) (hz : ρ z ∈ Ioo (11/16*s i) (23/16*s i)) :
      z ∈ (f i).source ∧ |d (f i z) - ρ z| ≤ s i/128 := by
    have hc := hcore i z hz
    refine ⟨⟨mem_univ _,(he i).source hc⟩,?_⟩
    have h₁ := (he i).forward (C i z) hc
    rw [hdist] at h₁
    have h₂ := abs_sub_le (d (f i z)/s i) (ρ (C i z)) (ρ z/s i)
    change |d (f i z)/s i - ρ (C i z)| < δ i at h₁
    have h₃ : |d (f i z)/s i - ρ z/s i| ≤ 1/128 := by linarith [herr i z,hδ i]
    rw [← sub_div,abs_div,abs_of_pos (hs i),div_le_iff₀ (hs i)] at h₃
    linarith
  obtain ⟨P,hsrc,htar,hP⟩ := exists_glued_outward_dyadic_chain s hs hd ρ
    (continuous_subtype_val.comp continuous_fst) d f (fun i z hz => (hf i z hz).1)
    (fun i z hz => (hf i z hz).2) (correctedOutwardShell_agrees H D hs hd hD)
  have hcov : {y | s 0 ≤ d y} ⊆ P.target := by
    intro y hy
    obtain ⟨i,hi⟩ := exists_outward_buffered_core hs hd hy
    have hh := (he i).capture y ((hdist i y).symm ▸ (show 1/4 ≤ d y/s i by linarith [hi.1]))
      ((hdist i y).symm ▸ (show d y/s i ≤ 3 by linarith [hi.2]))
    obtain ⟨hy',hy₁⟩ := hh
    rw [hdist] at hy₁
    let z := (C i).symm ((e i).symm y)
    have hz : C i z = (e i).symm y := (C i).apply_symm_apply _
    have h₁ := abs_le.mp (herr i z)
    rw [hz] at h₁
    obtain ⟨h₂,h₃⟩ := abs_lt.mp hy₁
    change -δ i < ρ ((e i).symm y) - d y/s i at h₂
    change ρ ((e i).symm y) - d y/s i < δ i at h₃
    rw [htar]
    refine mem_iUnion.mpr ⟨i,z,⟨(lt_div_iff₀ (hs i)).mp ?_,(div_lt_iff₀ (hs i)).mp ?_⟩,?_⟩
    · linarith [hi.1,hδ i,h₁.2]
    · linarith [hi.2,hδ i,h₁.1]
    · change e i (C i z) = y
      rw [hz]
      exact (e i).right_inv hy'
  refine ⟨P,hsrc,?_,hcov,hP⟩
  let := roundObservationMetric g
  let : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  apply (isCompact_closedBall p (s 0)).of_isClosed_subset P.open_target.isClosed_compl
  intro y hy
  change d y ≤ s 0
  exact (lt_of_not_ge (fun he : s 0 ≤ d y => hy (hcov he))).le

end DifferentialGeometry.FourManifold
