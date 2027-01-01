/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.WeakCutoffMeasureLimit
import CheegerColdingNaber.Analysis.Integration.CompactPowerLimit

/-! Full correction-measure mass bounds from regularized powers and weak cutoffs. -/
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

/-- For a nonnegative smooth energy, the full regular correction measure of a
positive power of its square root is bounded using a one-sided weak cutoff.
The approximations and both limiting passages are constructed in the proof. -/
theorem measure_power_le_upper_deficit_of_weak_cutoff
    (g : SmoothRiemannianMetric I M) {e b χ : M → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (he0 : ∀ x, 0 ≤ e x) (hb : Continuous b)
    {β : ℝ} (hβ : 0 ≤ β) {ν : Measure M} [ν.Regular] {A K : Set M}
    (hν : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) → tsupport (φ : M → ℝ) ⊆ A →
      (∫ x, Real.sqrt (e x) ^ β * ΔG g φ x ∂riemannianVolumeMeasure I M g) +
        (∫ x, (C * Real.sqrt (e x) ^ β + b x) * φ x ∂riemannianVolumeMeasure I M g) = ∫ x, φ x ∂ν)
    {c D : ℝ} {L : ℝ≥0}
    (hA : IsOpen A) (hAK : A ⊆ K) (hK : IsCompact K)
    (hχ : ∀ x y, edist (χ x) (χ y) ≤ (L : ENNReal) * riemannianEDistOf g x y)
    (hχc : HasCompactSupport χ) (hχK : tsupport χ ⊆ interior K)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1) (hχA : EqOn χ (fun _ => 1) A)
    (hD : 0 ≤ D) (hc : ∀ x ∈ K, e x ≤ c) (hb0 : ∀ x ∈ K, 0 ≤ b x)
    (hpositive : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x ∈ K,
      0 ≤ laplacian (LeviCivita g) g (fun y => Real.sqrt (ε + e y) ^ β) x +
        C * Real.sqrt (ε + e x) ^ β + b x)
    (hupper : ∀ x : M, ∀ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x →
      IsLocalMax (fun y => χ y - ψ y) x → -D ≤ laplacian (LeviCivita g) g ψ x) :
    ν A ≤ ENNReal.ofReal
      (D * (∫ x in K, Real.sqrt c ^ β - Real.sqrt (e x) ^ β
        ∂riemannianVolumeMeasure I M g) +
        ∫ x in K, C * Real.sqrt (e x) ^ β + b x ∂riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let ε := fun i : ℕ => ((i : ℝ) + 1)⁻¹
  have hε (i : ℕ) : 0 < ε i := by dsimp only [ε]; positivity
  have hε1 (i : ℕ) : ε i ≤ 1 := by
    dsimp only [ε]
    exact inv_le_one_of_one_le₀ (by have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith)
  have hεzero : Tendsto ε atTop (𝓝 0) := by
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  let v := fun i x => Real.sqrt (ε i + e x) ^ β
  let w := fun i x => C * v i x + b x
  let a := fun i => Real.sqrt (ε i + c) ^ β
  have hv (i : ℕ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i) := by
    have hs := contMDiff_sqrt_pos_add e he he0 (hε i)
    intro x
    have hp : 0 < Real.sqrt (ε i + e x) :=
      Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (hε i) (he0 x))
    exact (Real.contDiffAt_rpow_const_of_ne hp.ne').contMDiffAt.comp x hs.contMDiffAt
  apply measure_le_upper_deficit_of_smooth_laplacian_limit g hν hv
    (fun i => (continuous_const.mul (hv i).continuous).add hb) (w := w) (a := a)
    hA hAK hK hχ hχc hχK hχ0 hχ1 hχA hD
  · intro i x hx
    exact Real.rpow_le_rpow (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt (by linarith [hc x hx])) hβ
  · intro i x hx
    exact add_nonneg (mul_nonneg hC (Real.rpow_nonneg (Real.sqrt_nonneg _) _)) (hb0 x hx)
  · intro i x hx
    rw [← laplacian_levi_eq g (hv i)]
    simpa only [w, v, add_assoc] using hpositive (ε i) (hε i) (hε1 i) x hx
  · exact hupper
  · intro φ hφc
    exact tendsto_integral_sqrt_add_rpow_mul he.continuous
      (Δ_g_contMDiff g φ).continuous
      (hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g φ hφc)) hβ hε1 hεzero
  · intro φ hφc
    have hid (t : M → ℝ) (ht : Continuous t) :
        (∫ x, (C * t x + b x) * φ x ∂μ) =
          C * (∫ x, t x * φ x ∂μ) + ∫ x, b x * φ x ∂μ := by
      have h1 : Integrable (fun x => C * (t x * φ x)) μ :=
        ((ht.mul φ.contMDiff.continuous).integrable_of_hasCompactSupport
          hφc.mul_left).const_mul C
      have h2 : Integrable (fun x => b x * φ x) μ :=
        (hb.mul φ.contMDiff.continuous).integrable_of_hasCompactSupport hφc.mul_left
      simp_rw [add_mul, mul_assoc]
      rw [integral_add h1 h2, integral_const_mul]
    change Tendsto (fun i => ∫ x, (C * v i x + b x) * φ x ∂μ) atTop
      (𝓝 (∫ x, (C * Real.sqrt (e x) ^ β + b x) * φ x ∂μ))
    simp_rw [hid (v _) (hv _).continuous]
    rw [hid _ (he.continuous.sqrt.rpow_const (fun _ => Or.inr hβ))]
    exact ((tendsto_integral_sqrt_add_rpow_mul he.continuous
      φ.contMDiff.continuous hφc hβ hε1 hεzero).const_mul C).add_const _
  · have hid (t : M → ℝ) (ht : Continuous t) :
        (∫ x in K, C * t x + b x ∂μ) =
          C * (∫ x in K, t x ∂μ) + ∫ x in K, b x ∂μ := by
      have h1 : IntegrableOn (fun x => C * t x) K μ :=
        (continuous_const.mul ht).continuousOn.integrableOn_compact hK
      have h2 : IntegrableOn b K μ := hb.continuousOn.integrableOn_compact hK
      rw [integral_add h1 h2, integral_const_mul]
    change Tendsto (fun i => ∫ x in K, C * v i x + b x ∂μ) atTop
      (𝓝 (∫ x in K, C * Real.sqrt (e x) ^ β + b x ∂μ))
    simp_rw [hid (v _) (hv _).continuous]
    rw [hid _ (he.continuous.sqrt.rpow_const (fun _ => Or.inr hβ))]
    have ht := tendsto_setIntegral_sqrt_add_rpow (μ := μ) he.continuous hK hβ hε1 hεzero
    exact (ht.const_mul C).add_const _
  · have hq := tendsto_setIntegral_sqrt_add_rpow (μ := μ) he.continuous hK hβ hε1 hεzero
    have ha : Tendsto a atTop (𝓝 (Real.sqrt c ^ β)) := by
      have hh := (Real.continuous_sqrt.tendsto (0 + c)).comp (hεzero.add_const c)
      simpa only [a, zero_add, Function.comp_apply] using!
        (Real.continuous_rpow_const hβ).tendsto _ |>.comp hh
    have hid (i : ℕ) : (∫ x in K, a i - v i x ∂μ) =
        μ.real K * a i - ∫ x in K, v i x ∂μ := by
      have haint : IntegrableOn (fun _ : M => a i) K μ :=
        continuousOn_const.integrableOn_compact hK
      have hvint : IntegrableOn (v i) K μ :=
        (hv i).continuous.continuousOn.integrableOn_compact hK
      rw [integral_sub haint hvint, integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
    have hid0 : (∫ x in K, Real.sqrt c ^ β - Real.sqrt (e x) ^ β ∂μ) =
        μ.real K * Real.sqrt c ^ β - ∫ x in K, Real.sqrt (e x) ^ β ∂μ := by
      have haint : IntegrableOn (fun _ : M => Real.sqrt c ^ β) K μ :=
        continuousOn_const.integrableOn_compact hK
      have hvint : IntegrableOn (fun x => Real.sqrt (e x) ^ β) K μ :=
        (he.continuous.sqrt.rpow_const (fun _ => Or.inr hβ)).continuousOn.integrableOn_compact hK
      rw [integral_sub haint hvint, integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
    change Tendsto (fun i => ∫ x in K, a i - v i x ∂μ) atTop
      (𝓝 (∫ x in K, Real.sqrt c ^ β - Real.sqrt (e x) ^ β ∂μ))
    simp_rw [hid]
    rw [hid0]
    exact (ha.const_mul _).sub hq

end DifferentialGeometry
