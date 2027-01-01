import RicciFlow.CheegerNaber2015.SectionNorm.Flux.Truncation
import RicciFlow.CheegerNaber2015.SectionNorm.Flux.ClassicalMeasure
import RicciFlow.CheegerNaber2015.SectionNorm.Flux.RegularValues

/-! Decreasing regular levels and the limit of their geometric boundary measures. -/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Integral.Measure Integral.DivergenceTheorem
  Topology.Morse

variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] {I : ModelWithCorners ℝ (MorseModel (m + 1)) H}
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] in
/-- A common sequence of positive regular radii for all compactly supported
tests in the open domain of the original section. -/
theorem exists_strictAnti_regular_radii_of_smooth_square {q : M → ℝ}
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => q y ^ 2)) :
    ∃ r : ℕ → ℝ, StrictAnti r ∧ Tendsto r atTop (𝓝 0) ∧ ∀ j, 0 < r j ∧
      ∀ x, -(q x ^ 2) = -((r j) ^ 2) → ¬ IsCriticalPointAt I (fun y => -(q y ^ 2)) x := by
  let f := fun y => -(q y ^ 2)
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := he.neg
  obtain ⟨a, ha, har, ha0⟩ :=
    (Measure.dense_of_ae hf.ae_regular_value).exists_seq_strictMono_tendsto (0 : ℝ)
  have hapos j : 0 < -a j := neg_pos.mpr (har j).1
  refine ⟨fun j => Real.sqrt (-a j), fun i j hij => Real.sqrt_lt_sqrt
    (hapos j).le (neg_lt_neg (ha hij)), ?_, ?_⟩
  · simpa only [neg_zero, Real.sqrt_zero] using ha0.neg.sqrt
  · intro j
    refine ⟨Real.sqrt_pos.mpr (hapos j), fun x hx => (har j).2 x ?_⟩
    simpa only [Real.sq_sqrt (hapos j).le, neg_neg] using hx

/-- For every decreasing positive regular sequence, not just one selected
subsequence, the geometric flux converges to the norm Laplacian restricted
to its zero set. The correction measure ν represents Δq + b dV. -/
theorem tendsto_regularLevel_flux_on_zero_set (g : SmoothRiemannianMetric I M) {q b : M → ℝ}
    (hq0 : ∀ x, 0 ≤ q x) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => q y ^ 2)) (hb : Continuous b)
    {ν : Measure M} [ν.Regular]
    (hν : ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      (∫ x, q x * ΔG g φ x ∂riemannianVolumeMeasure I M g) +
        (∫ x, b x * φ x ∂riemannianVolumeMeasure I M g) = ∫ x, φ x ∂ν)
    {r : ℕ → ℝ} (hr : Antitone r) (hr0 : Tendsto r atTop (𝓝 0)) (hrpos : ∀ n, 0 < r n)
    (hreg : ∀ n x, -(q x ^ 2) = -((r n) ^ 2) → ¬ IsCriticalPointAt I (fun y => -(q y ^ 2)) x)
    (φ : C^∞⟮I, M; ℝ⟯) (hφ : HasCompactSupport (φ : M → ℝ)) :
    Tendsto (fun n => regularLevelIntegral I g (fun y => -(q y ^ 2)) (-((r n) ^ 2))
      he.neg (hreg n) (fun x => φ x * Real.sqrt (normGradSqFun g q x))) atTop
      (𝓝 ((∫ x in {x | q x = 0}, φ x ∂ν) -
        ∫ x in {x | q x = 0}, b x * φ x ∂riemannianVolumeMeasure I M g)) := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let S := fun n => {x : M | r n ≤ q x}
  let Z := {x : M | q x = 0}
  have hqc : Continuous q := by simpa only [Real.sqrt_sq (hq0 _)] using he.continuous.sqrt
  have hopen : IsOpen Zᶜ := (isClosed_eq hqc continuous_const).isOpen_compl
  have hS n : IsClosed (S n) := isClosed_le continuous_const hqc
  have hSU n : S n ⊆ Zᶜ := fun x hx => (lt_of_lt_of_le (hrpos n) hx).ne'
  have hsmono : Monotone S := fun _ _ hij _ hx => (hr hij).trans hx
  have hcover : ⋃ n, S n = Zᶜ := by
    apply Subset.antisymm (iUnion_subset hSU)
    intro x hx
    have hx0 := lt_of_le_of_ne (hq0 x) (Ne.symm (show q x ≠ 0 from hx))
    obtain ⟨j, hj⟩ := (hr0.eventually_lt_const hx0).exists
    exact mem_iUnion.mpr ⟨j, hj.le⟩
  have hsmooth : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ q Zᶜ := fun x hx =>
    (contMDiffAt_of_nonneg_sq hq0 he (lt_of_le_of_ne (hq0 x)
      (Ne.symm (show q x ≠ 0 from hx)))).contMDiffWithinAt
  have ht {τ : Measure M} {v : M → ℝ} (hv : Integrable v τ) :
      Tendsto (fun j => ∫ x in S j, v x ∂τ) atTop (𝓝 (∫ x in Zᶜ, v x ∂τ)) := by
    simpa only [hcover] using
      tendsto_setIntegral_of_monotone (fun j => (hS j).measurableSet) hsmono hv.integrableOn
  have hLcs : HasCompactSupport (ΔG g φ) :=
    hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g φ hφ)
  have hLi : Integrable (ΔG g φ) μ :=
    (Δ_g_contMDiff g φ).continuous.integrable_of_hasCompactSupport hLcs
  have hqi : Integrable (fun x => q x * ΔG g φ x) μ :=
    (hqc.mul (Δ_g_contMDiff g φ).continuous).integrable_of_hasCompactSupport hLcs.mul_left
  have hbi : Integrable (fun x => b x * φ x) μ :=
    (hb.mul φ.contMDiff.continuous).integrable_of_hasCompactSupport hφ.mul_left
  have hνi : Integrable (φ : M → ℝ) ν := φ.contMDiff.continuous.integrable_of_hasCompactSupport hφ
  have hclass j := setIntegral_laplacian_on_closed_subset_smooth_locus g hb (hS j) hopen (hSU j)
    hsmooth hν φ.contMDiff.continuous hφ
  have heq (j : ℕ) := positive_truncation_regularLevel_flux g hq0 he (hrpos j) (hreg j) φ hφ
  have hsub (j : ℕ) :
      (∫ x in S j, (q x - r j) * ΔG g φ x ∂μ) =
      (∫ x in S j, q x * ΔG g φ x ∂μ) - r j * ∫ x in S j, ΔG g φ x ∂μ := by
    simp only [sub_mul, integral_sub hqi.integrableOn ((hLi.const_mul _).integrableOn),
      integral_const_mul]
  have hcomb := ((ht hqi).sub (hr0.mul (ht hLi))).sub ((ht hνi).sub (ht hbi))
  have hzero : (∫ x in Z, q x * ΔG g φ x ∂μ) = 0 := setIntegral_eq_zero_of_forall_eq_zero
    (fun x hx => by rw [show q x = 0 from hx, zero_mul])
  have hZ : MeasurableSet Z := (isClosed_eq hqc continuous_const).measurableSet
  have htarget :
      ((∫ x in Zᶜ, q x * ΔG g φ x ∂μ) - 0 * (∫ x in Zᶜ, ΔG g φ x ∂μ)) -
        ((∫ x in Zᶜ, φ x ∂ν) - ∫ x in Zᶜ, b x * φ x ∂μ) =
      (∫ x in Z, φ x ∂ν) - ∫ x in Z, b x * φ x ∂μ := by
    have hmain := hν φ hφ
    rw [zero_mul, sub_zero]
    linarith only [integral_add_compl hZ hqi, integral_add_compl hZ hbi,
      integral_add_compl hZ hνi, hzero, hmain]
  rw [← htarget]
  apply hcomb.congr
  intro j
  rw [heq j, hsub j, hclass j]
end DifferentialGeometry
