/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompactAdjointDef
import RicciFlow.Analysis.Heat.Evolving.CompleteHeatWeightDuality
import RicciFlow.Analysis.IntegralKernel.SignedBoundedFubini

/-! # Genuine duality of compact adjoint data and bounded heat weights -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual compact adjoint integral is dual to the forward kernel action
on a bounded nonnegative weight. Signed terminal data are allowed, and full
product integrability is proved before Fubini. -/
theorem compact_adjoint_pairing_duality
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t A : ℝ}
    (hKc : ContinuousOn (kernelUncurry K) (kernelDomain M a b))
    (hKpos : ∀ x y, 0 ≤ K x t y s)
    (hmass : ∀ x, Integrable (fun y => K x t y s) (riemannianVolumeMeasure I M (g s)) ∧
      (∫ y, K x t y s ∂riemannianVolumeMeasure I M (g s)) ≤ 1)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {φ h : M → ℝ} (hφ : Continuous φ) (hcφ : HasCompactSupport φ)
    (hh : Continuous h) (hhpos : ∀ x, 0 ≤ h x) (hA : 0 ≤ A) (hhb : ∀ x, h x ≤ A) :
    Integrable (fun y => compactAdjointEvolution g K t φ s y * h y)
      (riemannianVolumeMeasure I M (g s)) ∧
    (∫ y, compactAdjointEvolution g K t φ s y * h y
      ∂riemannianVolumeMeasure I M (g s)) =
      ∫ x, φ x * (∫ y, K x t y s * h y ∂riemannianVolumeMeasure I M (g s))
        ∂riemannianVolumeMeasure I M (g t) := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let μ := riemannianVolumeMeasure I M (g t)
  let ν := riemannianVolumeMeasure I M (g s)
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g t)
  let : IsFiniteMeasureOnCompacts ν := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g s)
  have hiφ : Integrable φ μ := hφ.integrable_of_hasCompactSupport hcφ
  have hi (x : M) : Integrable (fun y => K x t y s * h y) ν :=
    (hmass x).1.mul_bdd hh.aestronglyMeasurable (Eventually.of_forall fun y => by
      simpa only [Real.norm_of_nonneg (hhpos y)] using hhb y)
  have hpos (x y : M) : 0 ≤ K x t y s * h y := mul_nonneg (hKpos x y) (hhpos y)
  have hb (x : M) : (∫ y, K x t y s * h y ∂ν) ≤ A :=
    (le_abs_self _).trans
      (RicciFlow.Analysis.Integration.Measure.abs_integral_kernel_mul_le
        (hKpos x) (hmass x).1 (hmass x).2 hA
        (fun y => by simpa only [abs_of_nonneg (hhpos y)] using hhb y) (hi x))
  have hkc : Continuous (fun z : M × M => K z.1 t z.2 s) :=
    hKc.comp_continuous ((continuous_const.prodMk continuous_fst).prodMk
      (continuous_const.prodMk continuous_snd)) (fun _ => ⟨has, hst, htb⟩)
  have hm : AEStronglyMeasurable
      (fun z : M × M => φ z.1 * (K z.1 t z.2 s * h z.2)) (μ.prod ν) :=
    ((hφ.comp continuous_fst).mul (hkc.mul (hh.comp continuous_snd))).aestronglyMeasurable
  have hprod := RicciFlow.Analysis.IntegralKernel.signed_bounded_kernel_integrable
    φ (fun x y => K x t y s) h hiφ hi hpos hb hm
  have he (y : M) : (∫ x, φ x * (K x t y s * h y) ∂μ) =
      compactAdjointEvolution g K t φ s y * h y := by
    simp only [← mul_assoc, integral_mul_const, compactAdjointEvolution,
      ite_eq_right hst.ne, μ]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    ring
  refine ⟨hprod.integral_prod_right.congr (Eventually.of_forall he), ?_⟩
  have hdual := RicciFlow.Analysis.IntegralKernel.integral_signed_bounded_kernel_action
    φ (fun x y => K x t y s) h hiφ hi hpos hb hm
  rw [hdual]
  apply integral_congr_ae
  filter_upwards with y
  simp only [compactAdjointEvolution, ite_eq_right hst.ne, μ]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  ring

variable [I.Boundaryless]

/-- Exact adjoint/forward duality for the same complete kernel, its nonnegative
compact initial heat datum, and arbitrary signed compact terminal datum. -/
theorem complete_kernel_compact_adjoint_duality
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b σ s t A : ℝ}
    (hK : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞
      (kernelUncurry K) (kernelDomain M a b))
    (hKpos : ∀ r q, a ≤ r → r < q → q ≤ b → ∀ x y, 0 ≤ K x q y r)
    (hmass : ∀ r q, a ≤ r → r < q → q ≤ b → ∀ x,
      Integrable (fun y => K x q y r) (riemannianVolumeMeasure I M (g r)) ∧
      (∫ y, K x q y r ∂riemannianVolumeMeasure I M (g r)) ≤ 1)
    (hcomp : ∀ x y, K x t y σ =
      ∫ z, K x t z s * K z s y σ ∂riemannianVolumeMeasure I M (g s))
    (haσ : a ≤ σ) (hσs : σ < s) (hst : s < t) (htb : t ≤ b)
    {f φ : M → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfpos : ∀ x, 0 ≤ f x) (hA : 0 ≤ A) (hfb : ∀ x, f x ≤ A)
    (hφ : Continuous φ) (hcφ : HasCompactSupport φ) :
    Integrable (fun y => compactAdjointEvolution g K t φ s y * compactDataEvolution g K σ f s y)
      (riemannianVolumeMeasure I M (g s)) ∧
    (∫ y, compactAdjointEvolution g K t φ s y * compactDataEvolution g K σ f s y
      ∂riemannianVolumeMeasure I M (g s)) =
      ∫ x, φ x * compactDataEvolution g K σ f t x ∂riemannianVolumeMeasure I M (g t) := by
  have hsb : s ≤ b := hst.le.trans htb
  have hc := (contMDiff_compactDataEvolution_slice (g := g) hK haσ hσs hsb hf hfc).continuous
  have hp := compactDataEvolution_nonneg (fun r hr => hKpos σ r haσ hr.1 hr.2)
    hfpos (g := g) (b := b) (t := s) ⟨hσs.le, hsb⟩
  have hb (x : M) : compactDataEvolution g K σ f s x ≤ A :=
    (le_abs_self _).trans (compactDataEvolution_abs_le
      (fun r hr => hKpos σ r haσ hr.1 hr.2) (fun r hr => hmass σ r haσ hr.1 hr.2)
      hf hfc hA (fun y => by simpa only [abs_of_nonneg (hfpos y)] using hfb y)
      (g := g) (t := s) ⟨hσs.le, hsb⟩ x)
  have hd := compact_adjoint_pairing_duality hK.continuousOn
    (hKpos s t (haσ.trans hσs.le) hst htb) (hmass s t (haσ.trans hσs.le) hst htb)
    (haσ.trans hσs.le) hst htb hφ hcφ hc hp hA hb
  refine ⟨hd.1, hd.2.trans ?_⟩
  apply integral_congr_ae
  filter_upwards with x
  rw [(complete_kernel_compact_data_duality hK.continuousOn hKpos hmass hcomp
    haσ hσs hst htb hf hfc hfpos hA hfb x).2]

end RicciFlow.Analysis.Heat.Evolving
