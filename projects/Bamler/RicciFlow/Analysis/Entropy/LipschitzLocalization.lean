/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.SmoothLocalization
import RicciFlow.Analysis.Entropy.WeightedContinuity
import RicciFlow.Analysis.Manifold.CompactSobolevSmoothing
import RicciFlow.Analysis.Sobolev.ProductGradientLimit
import RicciFlow.Analysis.Sobolev.GradientEnergyContinuity

/-!
# Entropy localization for compactly supported locally Lipschitz factors

One common-support smooth sequence passes the exact smooth identity to the
limit. The actual product-gradient energy, weighted cutoff energy, continuous
entropy at zero, and potential terms all converge along that same sequence.
No mass normalization, completeness, ambient compactness, or global density
bound is imposed.
-/
set_option autoImplicit false
noncomputable section
open Filter Manifold MeasureTheory Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Entropy
private theorem integral_four_terms {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a b c d : X → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
    (hc : Integrable c μ) (hd : Integrable d μ) (r : ℝ) :
    (∫ x, r * a x + b x + c x - d x ∂μ) =
      r * (∫ x, a x ∂μ) + (∫ x, b x ∂μ) + (∫ x, c x ∂μ) - ∫ x, d x ∂μ := by
  rw [integral_sub (f := fun x => r * a x + b x + c x) (g := d)
    (((ha.const_mul r).add hb).add hc) hd,
    integral_add (f := fun x => r * a x + b x) (g := c) ((ha.const_mul r).add hb) hc,
    integral_add (f := fun x => r * a x) (g := b) (ha.const_mul r) hb,
    integral_const_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] in
private theorem continuous_laplacian (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    Continuous (laplacian (LeviCivita g) g f) := by
  have h := (Δ_g_contMDiff (I := I) g ⟨f, hf⟩).continuous
  exact h.congr (fun x => (laplacian_levi_eq g hf x).symm)

/-- Exact integrated entropy localization for a nonnegative chartwise locally
Lipschitz compactly supported factor, with integrability of all four densities.
The potential is continuous and both scalar parameters are arbitrary real numbers. -/
theorem integral_entropy_density_localization_of_locallyLipschitz
    (g : SmoothRiemannianMetric I M) {f η V : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hη : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (η ∘ (extChartAt I α).symm))
    (hη0 : ∀ x, 0 ≤ η x)
    (hηc : HasCompactSupport η) (hV : Continuous V) (τ c : ℝ) :
    let ψ : M → ℝ := fun x => Real.exp (-f x / 2) * η x
    let A : M → ℝ := fun x => Real.exp (-f x) * η x ^ 2 *
      (τ * (2 * laplacian (LeviCivita g) g f x -
        g.inner x (gradientFun g f x) (gradientFun g f x) + V x) + f x - c)
    let B : M → ℝ := fun x => Real.exp (-f x) *
      g.inner x (gradientFun g η x) (gradientFun g η x)
    let C : M → ℝ := fun x => Real.exp (-f x) * Real.negMulLog (η x ^ 2)
    let W : M → ℝ := fun x => 4 * τ * g.inner x (gradientFun g ψ x) (gradientFun g ψ x) +
      τ * V x * ψ x ^ 2 + Real.negMulLog (ψ x ^ 2) - c * ψ x ^ 2
    Integrable A (riemannianVolumeMeasure I M g) ∧
    Integrable B (riemannianVolumeMeasure I M g) ∧
    Integrable C (riemannianVolumeMeasure I M g) ∧
    Integrable W (riemannianVolumeMeasure I M g) ∧
    (∫ x, W x ∂riemannianVolumeMeasure I M g) =
      (∫ x, A x ∂riemannianVolumeMeasure I M g) +
        4 * τ * (∫ x, B x ∂riemannianVolumeMeasure I M g) +
        ∫ x, C x ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  obtain ⟨K, hK, _, hηK, v, hv, hvlim, hvei, hvel⟩ :=
    RicciFlow.Analysis.Manifold.exists_nonneg_smooth_compactSupport_uniform_gradient_approx
      g hη hηc hη0 isOpen_univ (subset_univ _)
  have hvc (j : ℕ) : Continuous (v j) := (hv j).1.continuous
  have hηcont : Continuous η := hvlim.continuous (Eventually.of_forall hvc).frequently
  let w : M → ℝ := fun x => Real.exp (-f x / 2)
  let d : M → ℝ := fun x => Real.exp (-f x)
  let ψ : M → ℝ := fun x => w x * η x
  let Ψ : ℕ → M → ℝ := fun j x => w x * v j x
  have hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ w :=
    Real.contDiff_exp.contMDiff.comp (hf.neg.div_const 2)
  have hd : Continuous d := Real.continuous_exp.comp hf.continuous.neg
  have hΨ (j : ℕ) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (Ψ j) := hw.mul (hv j).1
  have hΨK (j : ℕ) : tsupport (Ψ j) ⊆ K := tsupport_mul_subset_right.trans (hv j).2.1
  have hψK : tsupport ψ ⊆ K := tsupport_mul_subset_right.trans hηK
  have hψcont : Continuous ψ := hw.continuous.mul hηcont
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hw.continuous.continuousOn
  have hΨlim : TendstoUniformly Ψ ψ atTop :=
    Integration.Integral.tendstoUniformly_mul_of_common_support hD
      (fun j x hx => image_eq_zero_of_notMem_tsupport (fun h => hx ((hv j).2.1 h)))
      (fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hηK h))) hvlim
  have hηdiff : ∀ᵐ x ∂μ, MDifferentiableAt I 𝓘(ℝ, ℝ) η x :=
    Integration.Measure.ae_mdifferentiableAt_of_chart_locallyLipschitz g hη
  obtain ⟨hΨei, hΨel⟩ := Sobolev.integral_gradient_error_mul_tendsto_zero g hK hw
    hvc hηcont (fun j => (hv j).2.1) hηK
    (fun j => Eventually.of_forall fun x => (hv j).1.mdifferentiable (by simp) x)
    hηdiff hvlim hvei hvel
  have hG := Sobolev.integral_weighted_gradient_energy_tendsto_of_common_support
    g hK (w := fun _ => (1 : ℝ)) continuous_const
    (Eventually.of_forall fun _ => zero_le_one) hΨ hΨK hψK hΨei hΨel
  simp only [one_mul] at hG
  have hB := Sobolev.integral_weighted_gradient_energy_tendsto_of_common_support
    g hK hd (Eventually.of_forall fun x => (Real.exp_pos (-f x)).le)
    (fun j => (hv j).1) (fun j => (hv j).2.1) hηK hvei hvel
  let k : M → ℝ := fun x => τ * (2 * laplacian (LeviCivita g) g f x -
    g.inner x (gradientFun g f x) (gradientFun g f x) + V x) + f x - c
  have hk : Continuous k :=
    (((((continuous_laplacian g hf).const_mul 2).sub
      (normGradSqFun_continuous g hf)).add hV).const_mul τ |>.add hf.continuous |>.sub
        continuous_const)
  have hsq : Continuous (fun z : ℝ => z ^ 2) := continuous_id.pow 2
  have hsq0 : (0 : ℝ) ^ 2 = 0 := by norm_num
  have hn : Continuous (fun z : ℝ => Real.negMulLog (z ^ 2)) :=
    Real.continuous_negMulLog.comp hsq
  have hn0 : Real.negMulLog ((0 : ℝ) ^ 2) = 0 := by simp
  have hA' := integral_weight_mul_continuous_tendsto_of_uniform_compact_support
    (μ := μ) hK (hd.mul hk) hsq hsq0 hvc hηcont (fun j => (hv j).2.1) hηK hvlim
  simp only [Pi.mul_apply] at hA'
  have hC := integral_weight_mul_continuous_tendsto_of_uniform_compact_support
    (μ := μ) hK hd hn hn0 hvc hηcont (fun j => (hv j).2.1) hηK hvlim
  have hP := integral_weight_mul_continuous_tendsto_of_uniform_compact_support
    (μ := μ) hK (hV.const_mul τ) hsq hsq0
    (fun j => (hΨ j).continuous) hψcont hΨK hψK hΨlim
  have hN := integral_weight_mul_continuous_tendsto_of_uniform_compact_support
    (μ := μ) hK (w := fun _ => (1 : ℝ)) continuous_const hn hn0
    (fun j => (hΨ j).continuous) hψcont hΨK hψK hΨlim
  simp only [one_mul] at hN
  have hM := integral_weight_mul_continuous_tendsto_of_uniform_compact_support
    (μ := μ) hK (w := fun _ => c) continuous_const hsq hsq0
    (fun j => (hΨ j).continuous) hψcont hΨK hψK hΨlim
  let A : M → ℝ := fun x => d x * η x ^ 2 * k x
  let B : M → ℝ := fun x => d x * g.inner x (gradientFun g η x) (gradientFun g η x)
  let C : M → ℝ := fun x => d x * Real.negMulLog (η x ^ 2)
  let W : M → ℝ := fun x => 4 * τ * g.inner x (gradientFun g ψ x) (gradientFun g ψ x) +
    τ * V x * ψ x ^ 2 + Real.negMulLog (ψ x ^ 2) - c * ψ x ^ 2
  let Aj : ℕ → M → ℝ := fun j x => d x * v j x ^ 2 * k x
  let Bj : ℕ → M → ℝ := fun j x => d x * g.inner x (gradientFun g (v j) x) (gradientFun g (v j) x)
  let Cj : ℕ → M → ℝ := fun j x => d x * Real.negMulLog (v j x ^ 2)
  let Wj : ℕ → M → ℝ := fun j x => 4 * τ * g.inner x
    (gradientFun g (Ψ j) x) (gradientFun g (Ψ j) x) +
    τ * V x * Ψ j x ^ 2 + Real.negMulLog (Ψ j x ^ 2) - c * Ψ j x ^ 2
  have hA : Integrable A μ := hA'.2.1.congr (Eventually.of_forall fun x => by dsimp [A]; ring)
  have hAl : Tendsto (fun j => ∫ x, Aj j x ∂μ) atTop (𝓝 (∫ x, A x ∂μ)) := by
    have he : (∫ x, (d x * k x) * η x ^ 2 ∂μ) = ∫ x, A x ∂μ :=
      integral_congr_ae (Eventually.of_forall fun x => by dsimp [A]; ring)
    rw [he] at hA'
    exact hA'.2.2.congr' (Eventually.of_forall fun j =>
      integral_congr_ae (Eventually.of_forall fun x => by dsimp [Aj]; ring))
  have hWi : Integrable W μ :=
    (((hG.1.const_mul (4 * τ)).add hP.2.1).add hN.2.1).sub hM.2.1
  have hWint : (∫ x, W x ∂μ) = (4 * τ) * (∫ x, g.inner x
      (gradientFun g ψ x) (gradientFun g ψ x) ∂μ) +
      (∫ x, τ * V x * ψ x ^ 2 ∂μ) + (∫ x, Real.negMulLog (ψ x ^ 2) ∂μ) -
      ∫ x, c * ψ x ^ 2 ∂μ :=
    integral_four_terms hG.1 hP.2.1 hN.2.1 hM.2.1 (4 * τ)
  have hWjint (j : ℕ) : (∫ x, Wj j x ∂μ) = (4 * τ) * (∫ x, g.inner x
      (gradientFun g (Ψ j) x) (gradientFun g (Ψ j) x) ∂μ) +
      (∫ x, τ * V x * Ψ j x ^ 2 ∂μ) + (∫ x, Real.negMulLog (Ψ j x ^ 2) ∂μ) -
      ∫ x, c * Ψ j x ^ 2 ∂μ :=
    integral_four_terms (hG.2.1 j) (hP.1 j) (hN.1 j) (hM.1 j) (4 * τ)
  have hWl : Tendsto (fun j => ∫ x, Wj j x ∂μ) atTop (𝓝 (∫ x, W x ∂μ)) := by
    rw [hWint]
    exact ((((hG.2.2.const_mul (4 * τ)).add hP.2.2).add hN.2.2).sub hM.2.2).congr'
      (Eventually.of_forall fun j => (hWjint j).symm)
  have hident (j : ℕ) : (∫ x, Wj j x ∂μ) = (∫ x, Aj j x ∂μ) +
      4 * τ * (∫ x, Bj j x ∂μ) + ∫ x, Cj j x ∂μ :=
    (integral_entropy_density_localization_of_smooth g hf (hv j).1
      (hK.of_isClosed_subset (isClosed_tsupport _) (hv j).2.1) hV τ c).2.2.2.2
  have hright := (hAl.add (hB.2.2.const_mul (4 * τ))).add hC.2.2
  have heq : (∫ x, W x ∂μ) = (∫ x, A x ∂μ) +
      4 * τ * (∫ x, B x ∂μ) + ∫ x, C x ∂μ :=
    tendsto_nhds_unique hWl (hright.congr' (Eventually.of_forall fun j => (hident j).symm))
  exact ⟨hA, hB.1, hC.2.1, hWi, heq⟩

/-- Positive-density form of the exact localization identity, with the actual
square-root entropy test and full negative logarithm of the density. -/
theorem integral_entropy_density_localization_of_positive_density
    (g : SmoothRiemannianMetric I M) {u η V : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hu0 : ∀ x, 0 < u x)
    (hη : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (η ∘ (extChartAt I α).symm))
    (hη0 : ∀ x, 0 ≤ η x)
    (hηc : HasCompactSupport η) (hV : Continuous V) (τ c : ℝ) :
    let f : M → ℝ := fun x => -Real.log (u x)
    let ψ : M → ℝ := fun x => Real.sqrt (u x) * η x
    let A : M → ℝ := fun x => u x * η x ^ 2 *
      (τ * (2 * laplacian (LeviCivita g) g f x -
        g.inner x (gradientFun g f x) (gradientFun g f x) + V x) + f x - c)
    let B : M → ℝ := fun x => u x *
      g.inner x (gradientFun g η x) (gradientFun g η x)
    let C : M → ℝ := fun x => u x * Real.negMulLog (η x ^ 2)
    let W : M → ℝ := fun x => 4 * τ * g.inner x (gradientFun g ψ x) (gradientFun g ψ x) +
      τ * V x * ψ x ^ 2 + Real.negMulLog (ψ x ^ 2) - c * ψ x ^ 2
    Integrable A (riemannianVolumeMeasure I M g) ∧
    Integrable B (riemannianVolumeMeasure I M g) ∧
    Integrable C (riemannianVolumeMeasure I M g) ∧
    Integrable W (riemannianVolumeMeasure I M g) ∧
    (∫ x, W x ∂riemannianVolumeMeasure I M g) =
      (∫ x, A x ∂riemannianVolumeMeasure I M g) +
        4 * τ * (∫ x, B x ∂riemannianVolumeMeasure I M g) +
        ∫ x, C x ∂riemannianVolumeMeasure I M g := by
  have hlog : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => Real.log (u x)) := by
    exact Real.contDiffOn_log.contMDiffOn.comp_contMDiff hu
      (fun x => by simpa only [mem_compl_iff, mem_singleton_iff] using (hu0 x).ne')
  have h := integral_entropy_density_localization_of_locallyLipschitz
    g hlog.neg hη hη0 hηc hV τ c
  have he (x : M) : Real.exp (-(-Real.log (u x))) = u x := by
    rw [neg_neg, Real.exp_log (hu0 x)]
  have hs (x : M) : Real.exp (-(-Real.log (u x)) / 2) = Real.sqrt (u x) := by
    rw [neg_neg, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (hu0 x)]
    congr 1
    ring
  simpa only [he, hs] using h

/-- Perelman normalization of the same identity, using the actual model dimension,
normalized log density, and square-root test. For pseudolocality take positive
backward time and the actual scalar curvature as the continuous potential. -/
theorem integral_entropy_density_localization_perelman
    (g : SmoothRiemannianMetric I M) {u η V : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (hu0 : ∀ x, 0 < u x)
    (hη : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (η ∘ (extChartAt I α).symm))
    (hη0 : ∀ x, 0 ≤ η x)
    (hηc : HasCompactSupport η) (hV : Continuous V) (τ : ℝ) :
    let n : ℝ := Module.finrank ℝ E
    let a : ℝ := (n / 2) * Real.log (4 * Real.pi * τ)
    let f : M → ℝ := fun x => -Real.log (u x) - a
    let ψ : M → ℝ := fun x => Real.sqrt (u x) * η x
    let A : M → ℝ := fun x => u x * η x ^ 2 *
      (τ * (2 * laplacian (LeviCivita g) g f x -
        g.inner x (gradientFun g f x) (gradientFun g f x) + V x) + f x - n)
    let B : M → ℝ := fun x => u x *
      g.inner x (gradientFun g η x) (gradientFun g η x)
    let C : M → ℝ := fun x => u x * Real.negMulLog (η x ^ 2)
    let W : M → ℝ := fun x => 4 * τ * g.inner x (gradientFun g ψ x) (gradientFun g ψ x) +
      τ * V x * ψ x ^ 2 + Real.negMulLog (ψ x ^ 2) - (n + a) * ψ x ^ 2
    Integrable A (riemannianVolumeMeasure I M g) ∧
    Integrable B (riemannianVolumeMeasure I M g) ∧
    Integrable C (riemannianVolumeMeasure I M g) ∧
    Integrable W (riemannianVolumeMeasure I M g) ∧
    (∫ x, W x ∂riemannianVolumeMeasure I M g) =
      (∫ x, A x ∂riemannianVolumeMeasure I M g) +
        4 * τ * (∫ x, B x ∂riemannianVolumeMeasure I M g) +
        ∫ x, C x ∂riemannianVolumeMeasure I M g := by
  let n : ℝ := Module.finrank ℝ E
  let a : ℝ := (n / 2) * Real.log (4 * Real.pi * τ)
  let F : M → ℝ := fun x => -Real.log (u x)
  let f : M → ℝ := fun x => F x - a
  have hF : ContMDiff I 𝓘(ℝ, ℝ) ∞ F := by
    have hlog : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => Real.log (u x)) :=
      Real.contDiffOn_log.contMDiffOn.comp_contMDiff hu
        (fun x => by simpa only [mem_compl_iff, mem_singleton_iff] using (hu0 x).ne')
    exact hlog.neg
  have hgrad (x : M) : gradientFun g f x = gradientFun g F x := by
    change gradientFun g (fun y => F y - a) x = _
    rw [gradientFun_sub g (hF.mdifferentiable (by simp) x) mdifferentiableAt_const,
      gradientFun_const, sub_zero]
  have hlap (x : M) : laplacian (LeviCivita g) g f x = laplacian (LeviCivita g) g F x :=
    laplacian_sub_const (LeviCivita g) g a (hF.mdifferentiable (by simp)) x
  have hA : (fun x => u x * η x ^ 2 *
      (τ * (2 * laplacian (LeviCivita g) g F x -
        g.inner x (gradientFun g F x) (gradientFun g F x) + V x) + F x - (n + a))) =
      (fun x => u x * η x ^ 2 *
      (τ * (2 * laplacian (LeviCivita g) g f x -
        g.inner x (gradientFun g f x) (gradientFun g f x) + V x) + f x - n)) := by
    funext x
    rw [hgrad, hlap]
    dsimp only [f]
    ring
  have h := integral_entropy_density_localization_of_positive_density
    g hu hu0 hη hη0 hηc hV τ (n + a)
  dsimp only at h ⊢
  change Integrable (fun x => u x * η x ^ 2 *
      (τ * (2 * laplacian (LeviCivita g) g F x -
        g.inner x (gradientFun g F x) (gradientFun g F x) + V x) + F x - (n + a))) _ ∧ _ at h
  rw [hA] at h
  exact h

end RicciFlow.Analysis.Entropy
