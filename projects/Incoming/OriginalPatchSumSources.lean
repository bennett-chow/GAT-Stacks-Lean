/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativePatchSum
import OriginalWeightedPatchSources

/-! # Finite partition and mixed Green tests on the same fiber -/
noncomputable section
open scoped Topology NNReal ContDiff Manifold
open Filter Set MeasureTheory UniformSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
namespace DifferentialGeometry.PDE.RicciFlow

/-- A moving test on a component through each anchor. Atomic
anchors may use the common finite majorant itself. -/
def nativeFiberGreen {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (W : ℝ → X → ℝ) : Prop :=
  ∃ (ν : Measure X) (b M : ℝ) (e : ℝ → ℝ), IsFiniteMeasure ν ∧ 0 < b ∧ 0 ≤ M ∧
    Tendsto e (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ e r ∧
      ∀ a : X, b ≤ ν.real {a} ∨
      ∃ (σ : Measure X) (S : Set X) (d : ℕ) (c D L m : ℝ) (k : X → ℝ) (α B : ℝ),
        σ ≤ ν ∧ a ∈ closure S ∧ 0 < c ∧ 0 < D ∧ 0 < L ∧ 0 < m ∧
        b ≤ c * D * m / (2 * L) ∧ 0 ≤ α ∧ 0 ≤ B ∧ α * B ≤ e r ∧
        let t := r ^ 2
        (∀ᶠ y in 𝓝[S] a, nativeLogarithmicTest (σ.restrict (Metric.ball a t))
          d c D (L / t ^ d) (fun _ => 1) y) ∧
        Integrable k σ ∧ (∀ᵐ z ∂σ, 0 ≤ k z) ∧
        (∀ᵐ z ∂σ.restrict (Metric.ball a t), m ≤ t ^ d * k z) ∧
        let μ := σ.withDensity (fun z => ENNReal.ofReal (k z))
        ∃ ℓ p u q : X → ℝ, Integrable ℓ σ ∧ Integrable ℓ μ ∧ (∀ z, |ℓ z| ≤ B) ∧
          Integrable p σ ∧ Integrable u σ ∧ Integrable q σ ∧
          (∀ᵐ z ∂σ, 0 ≤ p z ∧ 0 ≤ q z ∧
            ∀ t : ℝ, 0 ≤ p z * (t * t) + 2 * u z * t + q z) ∧
          nativePartitionGreen σ p α M ∧
          (∫ z, q z ∂σ) = (∫ z, ℓ z ∂σ) - ∫ z, ℓ z ∂μ ∧
          ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ →
            (∫ z, ψ (W r z) ∂μ) = (∫ z, ψ (W r z) ∂σ) - ∫ z, deriv ψ (W r z) * u z ∂σ

/-- Use exactly the sum of chart averages in the Green pairing
and in the original-volume error and logarithmic estimates. -/
def nativePatchAveragesContract : Prop :=
  ∀ {G R : Type*} [MeasurableSpace G] [MetricSpace R] [MeasurableSpace R] [BorelSpace R]
    (j : G → R) (ρ : Measure G) (d : G → ℝ) (F N : Set R) (n : ℕ)
    (w : Fin n → R → ℝ) (T : Fin n → ℝ → R → ℝ),
    MeasurableSet N → (∀ p ∈ F, N ∈ 𝓝 p) →
    (∀ x ∈ N, (∀ i, 0 ≤ w i x) ∧ (∑ i, w i x) = 1) →
    (∀ i, nativePatchEstimates j (ρ.restrict (j ⁻¹' N)) d F (w i) (T i)) →
    nativeFiberGreen (fun r (x : F) => ∑ i, w i x * T i r x) →
    nativeFiberAverages j ρ d F

/-- Use the same weighted chart sum on the fiber. The atomic
case costs no transfer. In the other case take the product of
the Green errors before its limit, uniformly in the anchor. -/
theorem native_patch_averages : nativePatchAveragesContract := by
  intro G R _ _ _ _ j ρ d F N n w T hN hn hw hp hg
  let W := fun r x => ∑ i, w i x * T i r x
  obtain ⟨C, e, U, hC, he, hsum⟩ := native_patch_sum j ρ d F N n w T hw hp
  obtain ⟨ν, b, M, g, hν, hb, hM, hlim, hh⟩ := hg
  let h := fun r => Real.sqrt (4 * g r * M * ν.real univ)
  have ht : Tendsto h (𝓝[>] 0) (𝓝 0) := by
    simpa [h] using (((hlim.const_mul 4).mul_const M).mul_const (ν.real univ)).sqrt
  refine ⟨N, W, ν, b, C, e, h, hN, hn, hν, hb, hC, he, ht, ?_⟩
  filter_upwards [hsum, hh, self_mem_nhdsWithin] with r hr hg' hr0
  change 0 < r at hr0
  obtain ⟨hm, hc, hlip, hpart, hi, hbnd, hj⟩ := hr
  refine ⟨hm, hc, hlip, ?_, n, w, U, hpart, hi, hbnd, hj⟩
  intro a
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr0
  rcases hg'.2 a with hatom | ⟨σ, S, k, c, D, L, m, K, α, B, hσ, ha, hc', hD, hL, hm',
    hmass, hα, hB, hprod, htest, hK, hK0, hlow, hgreen⟩
  · refine ⟨ν, ν, hν, le_rfl, hatom.trans (measureReal_mono ?_), ?_⟩
    · exact singleton_subset_iff.mpr (Metric.mem_ball_self hr2)
    intro ψ J _ hJ _ _
    exact le_add_of_nonneg_right (mul_nonneg hJ (Real.sqrt_nonneg _))
  have hf : IsFiniteMeasure σ := isFiniteMeasure_of_le ν hσ
  have hwf : Measurable (fun x : F => W r x) := hm.comp measurable_subtype_coe
  obtain ⟨hfin, _, hball, hcompare⟩ := native_chart_concentration σ S a ha k c D L m
    (r ^ 2) hc' hD hL hm' hr2 htest K hK hK0 hlow (fun x : F => W r x)
    α M B hwf hα hM hB hgreen
  refine ⟨_, σ, hfin, hσ, hmass.trans hball, ?_⟩
  intro ψ J hψ hJ _ hd
  apply (hcompare ψ J hψ hJ hd).trans
  have hvol : σ.real univ ≤ ν.real univ :=
    ENNReal.toReal_mono (measure_ne_top ν _) (hσ _)
  have hg0 := hg'.1
  unfold h
  gcongr

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_patch_averages))

end DifferentialGeometry.PDE.RicciFlow
end
