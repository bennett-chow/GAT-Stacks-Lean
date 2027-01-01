/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.WeakCutoffPowerMass
import CheegerColdingNaber.Analysis.Elliptic.LocalPowerMeasureDomination
import CheegerColdingNaber.Analysis.Elliptic.LocalPowerWeightedHessian

/-! Positive-alpha weighted Hessian estimates from one-sided weak cutoffs. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature
  Geometry.Riemannian.VolumeComparison Tensor0SBundle Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original harmonic weighted Hessian is integrable and bounded by an
upper-gradient deficit using only a one-sided weak cutoff. A local correction
measure is constructed from the harmonic function, rather than supplied. -/
theorem power_weighted_hessian_weak_cutoff_estimate
    (g : SmoothRiemannianMetric I M) {u χ : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) {U A K : Set M}
    (hU : IsOpen U) (hA : IsOpen A) (hK : IsCompact K) (hAK : A ⊆ K) (hKU : K ⊆ U)
    (hharm : ∀ x ∈ U, laplacian (LeviCivita g) g u x = 0)
    {κ β : ℝ} (hκ : 0 ≤ κ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hcoef : 0 < 1 - (1 - β) * ((Module.finrank ℝ E : ℝ) - 1))
    (hRic : ricciBoundedBelowOn g U (-κ))
    {L D : ℝ} (hL0 : 0 ≤ L) (hD : 0 ≤ D)
    (hL : ∀ x ∈ K, Real.sqrt (normGradSqFun g u x) ≤ L) {Λ : ℝ≥0}
    (hχ : ∀ x y, edist (χ x) (χ y) ≤ (Λ : ENNReal) * riemannianEDistOf g x y)
    (hχc : HasCompactSupport χ) (hχK : tsupport χ ⊆ interior K)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1) (hχA : EqOn χ (fun _ => 1) A)
    (hupper : ∀ x : M, ∀ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x →
      IsLocalMax (fun y => χ y - ψ y) x → -D ≤ laplacian (LeviCivita g) g ψ x) :
    let W := fun x => normSq0S g x 2 (hessTensorAt g u x) *
      Real.sqrt (normGradSqFun g u x) ^ (β - 2)
    IntegrableOn W A (riemannianVolumeMeasure I M g) ∧
      (β * (1 - (1 - β) * ((Module.finrank ℝ E : ℝ) - 1)) /
        (Module.finrank ℝ E : ℝ)) * (∫ x in A, W x ∂riemannianVolumeMeasure I M g) ≤
      D * (∫ x in K, L ^ β - Real.sqrt (normGradSqFun g u x) ^ β
        ∂riemannianVolumeMeasure I M g) +
      (β * κ) * ∫ x in K, Real.sqrt (normGradSqFun g u x) ^ β
        ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let e := normGradSqFun g u
  let q := fun x => Real.sqrt (e x) ^ β
  let W := fun x => normSq0S g x 2 (hessTensorAt g u x) * Real.sqrt (e x) ^ (β - 2)
  let Q := β * (1 - (1 - β) * ((Module.finrank ℝ E : ℝ) - 1)) /
    (Module.finrank ℝ E : ℝ)
  have hQ : 0 < Q := div_pos (mul_pos hβ0 hcoef) (by
    exact_mod_cast NeZero.pos (Module.finrank ℝ E))
  have hβκ : 0 ≤ β * κ := mul_nonneg hβ0.le hκ
  have he := normGradSqFun_contMDiff g hu
  have hq : Continuous q := he.continuous.sqrt.rpow_const (fun _ => Or.inr hβ0.le)
  obtain ⟨η, hη, hηc, hηone, hηU, hη01⟩ := Analysis.exists_mfd_bump (I := I) hK hU hKU
  let ηs : C^∞⟮I, M; ℝ⟯ := ⟨η, hη⟩
  have hweak := neg_gradient_power_isLaplacianLEDistributionalOn_of_harmonic
    g hu hU hharm hκ hβ0.le hβ1 hcoef.le hRic
  obtain ⟨ν, hνr, _, hν⟩ := exists_regular_measure_of_local_laplacian_lower_bound
    g hq (continuous_const.mul hq) hweak ηs hηc hηU (fun x => (hη01 (mem_range_self x)).1)
  let : ν.Regular := hνr
  have hνA (φ : C^∞⟮I, M; ℝ⟯) (hφ : HasCompactSupport (φ : M → ℝ))
      (hφA : tsupport (φ : M → ℝ) ⊆ A) :
      (∫ x, q x * ΔG g φ x ∂μ) + (∫ x, ((β * κ) * q x) * φ x ∂μ) =
        ∫ x, φ x ∂ν := by
    have hid : ηs * φ = φ := by
      ext x
      change η x * φ x = φ x
      by_cases hx : x ∈ tsupport (φ : M → ℝ)
      · rw [hηone.self_of_nhdsSet (hAK (hφA hx)), Pi.one_apply, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
    have hh := hν φ hφ
    rw [hid] at hh
    exact hh
  have hdom := withDensity_power_weighted_hessian_restrict_le_of_local_laplacian_identity
    g hu hU hA (hAK.trans hKU) hharm hβ0.le hβ1 hRic hνA
  have hmass := measure_power_le_upper_deficit_of_weak_cutoff g hβκ he
    (normGradSqFun_nonneg g u) (b := fun _ => 0) continuous_const hβ0.le
    (fun φ hφ hs => by simpa only [add_zero] using hνA φ hφ hs)
    (c := L ^ 2) hA hAK hK hχ hχc hχK hχ0 hχ1 hχA hD
    (by
      intro x hx
      have hs := Real.sq_sqrt (normGradSqFun_nonneg g u x)
      have hl := hL x hx
      nlinarith [Real.sqrt_nonneg (normGradSqFun g u x)])
    (fun _ _ => le_refl 0)
    (by
      intro ε hε _ x hx
      have hb := laplacian_regularized_gradient_power_ge_hessian_of_harmonic
        g hu hU hharm hκ hε hβ0.le hβ1 hRic (hKU hx)
      have hn : 0 ≤ Q * normSq0S g x 2 (hessTensorAt g u x) *
          Real.sqrt (ε + e x) ^ (β - 2) :=
        mul_nonneg (mul_nonneg hQ.le (normSq0S_nonneg g x 2 _))
          (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
      change Q * normSq0S g x 2 (hessTensorAt g u x) *
        Real.sqrt (ε + e x) ^ (β - 2) - (β * κ) * Real.sqrt (ε + e x) ^ β ≤ _ at hb
      linarith only [hb, hn]) hupper
  simp only [Real.sqrt_sq hL0, add_zero, integral_const_mul] at hmass
  have hW : IntegrableOn W A μ :=
    (integrableOn_power_weighted_hessian_of_contMDiffOn_harmonic
      g hU hu.contMDiffOn hharm hκ hβ0 hβ1 hcoef hRic hK hKU).mono_set hAK
  refine ⟨hW, ?_⟩
  have hW0 (x) : 0 ≤ W x :=
    mul_nonneg (normSq0S_nonneg g x 2 _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have hrhs : 0 ≤ D * (∫ x in K, L ^ β - q x ∂μ) + (β * κ) * ∫ x in K, q x ∂μ :=
    add_nonneg (mul_nonneg hD (setIntegral_nonneg hK.measurableSet (fun x hx =>
      sub_nonneg.mpr (Real.rpow_le_rpow (Real.sqrt_nonneg _) (hL x hx) hβ0.le))))
      (mul_nonneg hβκ (integral_nonneg fun _ => Real.rpow_nonneg (Real.sqrt_nonneg _) _))
  apply (ENNReal.ofReal_le_ofReal_iff hrhs).mp
  change ENNReal.ofReal (Q * ∫ x in A, W x ∂μ) ≤ _
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hW.const_mul Q)
    (Eventually.of_forall (fun x => mul_nonneg hQ.le (hW0 x)))]
  have hmA := Measure.le_iff.mp hdom A hA.measurableSet
  rw [Measure.restrict_apply_self, withDensity_apply _ hA.measurableSet] at hmA
  simpa only [W, Q, mul_assoc] using hmA.trans hmass

end DifferentialGeometry
