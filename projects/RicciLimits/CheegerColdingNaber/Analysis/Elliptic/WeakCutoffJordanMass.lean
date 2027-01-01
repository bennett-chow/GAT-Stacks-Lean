/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.LocalJordanCorrectionBound
import CheegerColdingNaber.Analysis.Elliptic.WeakCutoffPowerMass

/-! Whole local Jordan variation bounds from weak cutoffs. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A weak cutoff bounds full Jordan variation, retaining all positive singular
mass. The correction and Jordan pair need only have identities on the inner open set. -/
theorem jordan_sqrt_variation_le_upper_deficit_of_weak_cutoff
    (g : SmoothRiemannianMetric I M) {e b χ : M → ℝ}
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (he0 : ∀ x, 0 ≤ e x)
    (hb : Continuous b) (hb0 : ∀ x, 0 ≤ b x)
    {P N ν : Measure M} [P.Regular] [N.Regular] [ν.Regular]
    (hPN : P ⟂ₘ N) {A K : Set M}
    (hpair : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) → tsupport (φ : M → ℝ) ⊆ A →
      (∫ x, Real.sqrt (e x) * ΔG g φ x ∂riemannianVolumeMeasure I M g) =
        (∫ x, φ x ∂P) - ∫ x, φ x ∂N)
    (hν : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) → tsupport (φ : M → ℝ) ⊆ A →
      (∫ x, Real.sqrt (e x) * ΔG g φ x ∂riemannianVolumeMeasure I M g) +
        (∫ x, b x * φ x ∂riemannianVolumeMeasure I M g) = ∫ x, φ x ∂ν)
    {c D : ℝ} {L : ℝ≥0}
    (hA : IsOpen A) (hAK : A ⊆ K) (hK : IsCompact K)
    (hχ : ∀ x y, edist (χ x) (χ y) ≤ (L : ENNReal) * riemannianEDistOf g x y)
    (hχc : HasCompactSupport χ) (hχK : tsupport χ ⊆ interior K)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1) (hχA : EqOn χ (fun _ => 1) A)
    (hD : 0 ≤ D) (hc : ∀ x ∈ K, e x ≤ c)
    (hpositive : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x ∈ K,
      0 ≤ laplacian (LeviCivita g) g (fun y => Real.sqrt (ε + e y)) x + b x)
    (hupper : ∀ x : M, ∀ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x →
      IsLocalMax (fun y => χ y - ψ y) x → -D ≤ laplacian (LeviCivita g) g ψ x) :
    (P + N) A ≤ ENNReal.ofReal
      (D * (∫ x in K, Real.sqrt c - Real.sqrt (e x) ∂riemannianVolumeMeasure I M g) +
        2 * ∫ x in K, b x ∂riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hmass := measure_power_le_upper_deficit_of_weak_cutoff
    g (C := 0) (by norm_num) he he0 hb (β := 1) (by norm_num)
    (fun φ hφ hs => by simpa only [Real.rpow_one, zero_mul, zero_add] using hν φ hφ hs)
    hA hAK hK hχ hχc hχK hχ0 hχ1 hχA hD hc (fun x _ => hb0 x)
    (fun ε hε hε1 x hx => by
      simpa only [Real.rpow_one, zero_mul, add_zero] using hpositive ε hε hε1 x hx) hupper
  simp only [Real.rpow_one, zero_mul, zero_add] at hmass
  have hvar := jordan_variation_le_local_laplacian_correction g hb hb0 hPN hA hpair hν
  have hρ : (μ.withDensity (fun x => ENNReal.ofReal (b x))) A ≤
      ENNReal.ofReal (∫ x in K, b x ∂μ) := by
    apply (measure_mono hAK).trans
    rw [withDensity_apply _ hK.measurableSet,
      ofReal_integral_eq_lintegral_ofReal (hb.continuousOn.integrableOn_compact hK)
        (Eventually.of_forall hb0)]
  have hbint : 0 ≤ ∫ x in K, b x ∂μ := integral_nonneg hb0
  have hdef : 0 ≤ D * ∫ x in K, Real.sqrt c - Real.sqrt (e x) ∂μ :=
    mul_nonneg hD (setIntegral_nonneg hK.measurableSet (fun x hx =>
      sub_nonneg.mpr (Real.sqrt_le_sqrt (hc x hx))))
  apply hvar.trans
  apply (add_le_add hmass hρ).trans
  rw [← ENNReal.ofReal_add (add_nonneg hdef hbint) hbint]
  apply ENNReal.ofReal_le_ofReal
  linarith
end DifferentialGeometry
