/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.WeakCutoffTestBound
import CheegerColdingNaber.Analysis.Integration.SmoothMeasureBound

/-! Weak limits of positive corrected Laplacians retain a one-sided cutoff mass bound. -/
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

/-- Smooth approximations with positive corrected Laplacians transfer the
one-sided cutoff estimate to the full regular limiting measure. Singular
positive mass is included; no absolute continuity of that measure is assumed. -/
theorem measure_le_upper_deficit_of_smooth_laplacian_limit
    (g : SmoothRiemannianMetric I M) {u b χ : M → ℝ}
    {ν : Measure M} [ν.Regular] {A K : Set M}
    (hν : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) → tsupport (φ : M → ℝ) ⊆ A →
      (∫ x, u x * ΔG g φ x ∂riemannianVolumeMeasure I M g) +
        (∫ x, b x * φ x ∂riemannianVolumeMeasure I M g) = ∫ x, φ x ∂ν)
    {v w : ℕ → M → ℝ} (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i))
    (hw : ∀ i, Continuous (w i))
    {a : ℕ → ℝ} {B D : ℝ} {L : ℝ≥0}
    (hA : IsOpen A) (hAK : A ⊆ K) (hK : IsCompact K)
    (hχ : ∀ x y, edist (χ x) (χ y) ≤ (L : ENNReal) * riemannianEDistOf g x y)
    (hχc : HasCompactSupport χ) (hχK : tsupport χ ⊆ interior K)
    (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1) (hχA : EqOn χ (fun _ => 1) A)
    (hD : 0 ≤ D) (ha : ∀ i x, x ∈ K → v i x ≤ a i)
    (hw0 : ∀ i x, x ∈ K → 0 ≤ w i x)
    (hpositive : ∀ i x, x ∈ K → 0 ≤ ΔG g ⟨v i, hv i⟩ x + w i x)
    (hupper : ∀ x : M, ∀ ψ : M → ℝ, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ψ x →
      IsLocalMax (fun y => χ y - ψ y) x → -D ≤ laplacian (LeviCivita g) g ψ x)
    (hweak : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      Tendsto (fun i => ∫ x, v i x * ΔG g φ x ∂riemannianVolumeMeasure I M g) atTop
        (𝓝 (∫ x, u x * ΔG g φ x ∂riemannianVolumeMeasure I M g)))
    (hcorrection : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      Tendsto (fun i => ∫ x, w i x * φ x ∂riemannianVolumeMeasure I M g) atTop
        (𝓝 (∫ x, b x * φ x ∂riemannianVolumeMeasure I M g)))
    (hcompact : Tendsto (fun i => ∫ x in K, w i x ∂riemannianVolumeMeasure I M g)
      atTop (𝓝 (∫ x in K, b x ∂riemannianVolumeMeasure I M g)))
    (hdeficit : Tendsto
      (fun i => ∫ x in K, a i - v i x ∂riemannianVolumeMeasure I M g) atTop (𝓝 B)) :
    ν A ≤ ENNReal.ofReal
      (D * B + ∫ x in K, b x ∂riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  apply measure_open_le_of_smooth_test_integral_le (I := I) hA
  intro φ hφc hφA _ hφ1
  have hφχ (x : M) : φ x ≤ χ x := by
    by_cases hx : x ∈ A
    · rw [hχA hx]
      exact hφ1 x
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφA h))]
      exact hχ0 x
  have hbound (i : ℕ) := integral_test_corrected_laplacian_le_upper_deficit
    g (hv i) (hw i) hχ hχc hK hχK hχ1 hD (ha i) (hw0 i) (hpositive i) hupper
    φ hφc (hφA.trans hAK) hφχ
  have hsplit (i : ℕ) :
      (∫ x, φ x * (ΔG g ⟨v i, hv i⟩ x + w i x) ∂μ) =
        (∫ x, v i x * ΔG g φ x ∂μ) + ∫ x, w i x * φ x ∂μ := by
    have hfirst : Integrable (fun x => φ x * ΔG g ⟨v i, hv i⟩ x) μ :=
      (φ.contMDiff.continuous.mul (Δ_g_contMDiff g ⟨v i, hv i⟩).continuous)
        |>.integrable_of_hasCompactSupport hφc.mul_right
    have hsecond : Integrable (fun x => φ x * w i x) μ :=
      (φ.contMDiff.continuous.mul (hw i)).integrable_of_hasCompactSupport hφc.mul_right
    have hgreen : (∫ x, φ x * ΔG g ⟨v i, hv i⟩ x ∂μ) =
        ∫ x, v i x * ΔG g φ x ∂μ := by
      simpa only [sub_zero, mul_comm] using!
        integral_test_laplacian_eq_integral_laplacian_test_sub_const
          g (hv i) φ.contMDiff hφc 0
    simp_rw [mul_add]
    rw [integral_add hfirst hsecond, hgreen]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun x => mul_comm _ _
  have hleft : Tendsto
      (fun i => ∫ x, φ x * (ΔG g ⟨v i, hv i⟩ x + w i x) ∂μ) atTop
      (𝓝 (∫ x, φ x ∂ν)) := by
    simp_rw [hsplit]
    rw [← hν φ hφc hφA]
    exact (hweak φ hφc).add (hcorrection φ hφc)
  exact le_of_tendsto_of_tendsto hleft
    ((hdeficit.const_mul D).add hcompact) (Eventually.of_forall hbound)

end DifferentialGeometry
