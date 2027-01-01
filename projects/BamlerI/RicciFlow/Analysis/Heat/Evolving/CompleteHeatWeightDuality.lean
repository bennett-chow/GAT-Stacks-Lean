/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelCompactDataBound
import RicciFlow.Analysis.IntegralKernel.NonnegativeBoundedFubini

/-! # Exact complete-kernel duality for nonnegative compact data -/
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

/-- Nonnegative data stay nonnegative under the same nonnegative kernel,
including the equal-time initial face. -/
theorem compactDataEvolution_nonneg
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {s b t : ℝ}
    (hKpos : ∀ r ∈ Ioc s b, ∀ x y, 0 ≤ K x r y s)
    {f : M → ℝ} (hfpos : ∀ x, 0 ≤ f x) (ht : t ∈ Icc s b) (x : M) :
    0 ≤ compactDataEvolution g K s f t x := by
  by_cases hts : t = s
  · simpa only [compactDataEvolution, hts, ite_true] using hfpos x
  · simp only [compactDataEvolution, ite_eq_right hts]
    apply integral_nonneg
    intro y
    exact mul_nonneg (hKpos t ⟨lt_of_le_of_ne ht.1 (Ne.symm hts), ht.2⟩ x y) (hfpos y)

/-- Genuine product integrability for the same nonnegative complete-kernel
composition test, with bounded compact datum. -/
theorem complete_kernel_compact_data_product_integrable
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t T A : ℝ}
    (hKc : ContinuousOn (kernelUncurry K) (kernelDomain M a b))
    (hKpos : ∀ r q, a ≤ r → r < q → q ≤ b → ∀ x y, 0 ≤ K x q y r)
    (hmass : ∀ r q, a ≤ r → r < q → q ≤ b → ∀ x,
      Integrable (fun y => K x q y r) (riemannianVolumeMeasure I M (g r)) ∧
      (∫ y, K x q y r ∂riemannianVolumeMeasure I M (g r)) ≤ 1)
    (has : a ≤ s) (hst : s < t) (htT : t < T) (hTb : T ≤ b)
    {f : M → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfpos : ∀ x, 0 ≤ f x) (hA : 0 ≤ A) (hfb : ∀ x, f x ≤ A) (p : M) :
    Integrable (fun z : M × M => K p T z.1 t * (K z.1 t z.2 s * f z.2))
      ((riemannianVolumeMeasure I M (g t)).prod (riemannianVolumeMeasure I M (g s))) := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let μ := riemannianVolumeMeasure I M (g t)
  let ν := riemannianVolumeMeasure I M (g s)
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g t)
  let : IsFiniteMeasureOnCompacts ν := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g s)
  have hk : Integrable (fun x => K p T x t) μ :=
    (hmass t T (has.trans hst.le) htT hTb p).1
  have hkp := hKpos t T (has.trans hst.le) htT hTb p
  have hqf (x : M) : Integrable (fun y => K x t y s * f y) ν :=
    MeasureTheory.LocallyIntegrable.integrable_smul_right_of_hasCompactSupport
      (hmass s t has hst (htT.le.trans hTb) x).1.locallyIntegrable hf hfc
  have hqfp (x y : M) : 0 ≤ K x t y s * f y :=
    mul_nonneg (hKpos s t has hst (htT.le.trans hTb) x y) (hfpos y)
  have hbound (x : M) : (∫ y, K x t y s * f y ∂ν) ≤ A := by
    have hh := compactDataEvolution_abs_le
      (fun r hr => hKpos s r has hr.1 hr.2)
      (fun r hr => hmass s r has hr.1 hr.2) hf hfc hA
      (fun y => by simpa only [abs_of_nonneg (hfpos y)] using hfb y)
      (g := g) (t := t) ⟨hst.le, htT.le.trans hTb⟩ x
    simpa only [compactDataEvolution, ite_eq_right hst.ne'] using (le_abs_self _).trans hh
  have hkc : Continuous (fun x => K p T x t) :=
    hKc.comp_continuous ((continuous_const (y := (T, p))).prodMk
      ((continuous_const (y := t)).prodMk continuous_id))
      (fun _ => ⟨has.trans hst.le, htT, hTb⟩)
  have hqc : Continuous (fun z : M × M => K z.1 t z.2 s) :=
    hKc.comp_continuous ((continuous_const.prodMk continuous_fst).prodMk
      (continuous_const.prodMk continuous_snd)) (fun _ => ⟨has, hst, htT.le.trans hTb⟩)
  have hm : AEStronglyMeasurable
      (fun z : M × M => K p T z.1 t * (K z.1 t z.2 s * f z.2)) (μ.prod ν) :=
    ((hkc.comp continuous_fst).mul (hqc.mul (hf.comp continuous_snd))).aestronglyMeasurable
  have hi := RicciFlow.Analysis.IntegralKernel.nonnegative_bounded_kernel_integrable
    (fun x => K p T x t) (fun x y => K x t y s) f hk hkp hqf hqfp hbound hm
  exact hi

/-- Actual composition gives exact duality against the same compact-data
heat evolution. Product integrability is proved before invoking Fubini. -/
theorem complete_kernel_compact_data_duality
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t T A : ℝ}
    (hKc : ContinuousOn (kernelUncurry K) (kernelDomain M a b))
    (hKpos : ∀ r q, a ≤ r → r < q → q ≤ b → ∀ x y, 0 ≤ K x q y r)
    (hmass : ∀ r q, a ≤ r → r < q → q ≤ b → ∀ x,
      Integrable (fun y => K x q y r) (riemannianVolumeMeasure I M (g r)) ∧
      (∫ y, K x q y r ∂riemannianVolumeMeasure I M (g r)) ≤ 1)
    (hcomp : ∀ x y, K x T y s =
      ∫ z, K x T z t * K z t y s ∂riemannianVolumeMeasure I M (g t))
    (has : a ≤ s) (hst : s < t) (htT : t < T) (hTb : T ≤ b)
    {f : M → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfpos : ∀ x, 0 ≤ f x) (hA : 0 ≤ A) (hfb : ∀ x, f x ≤ A) (p : M) :
    Integrable (fun x => K p T x t * compactDataEvolution g K s f t x)
      (riemannianVolumeMeasure I M (g t)) ∧
    (∫ x, K p T x t * compactDataEvolution g K s f t x
      ∂riemannianVolumeMeasure I M (g t)) = compactDataEvolution g K s f T p := by
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let μ := riemannianVolumeMeasure I M (g t)
  let ν := riemannianVolumeMeasure I M (g s)
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g t)
  let : IsFiniteMeasureOnCompacts ν := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g s)
  have hi := complete_kernel_compact_data_product_integrable hKc hKpos hmass
    has hst htT hTb hf hfc hfpos hA hfb p
  refine ⟨?_, ?_⟩
  · have hh := hi.integral_prod_left
    change Integrable (fun x => ∫ y, K p T x t * (K x t y s * f y) ∂ν) μ at hh
    simp only [integral_const_mul] at hh
    simp only [compactDataEvolution, ite_eq_right hst.ne']
    exact hh
  · simp only [compactDataEvolution, ite_eq_right hst.ne', ite_eq_right (hst.trans htT).ne']
    calc
      _ = ∫ x, ∫ y, K p T x t * (K x t y s * f y) ∂ν ∂μ := by
        simp only [integral_const_mul]
        rfl
      _ = ∫ y, ∫ x, K p T x t * (K x t y s * f y) ∂μ ∂ν := integral_integral_swap hi
      _ = _ := by
        simp only [← mul_assoc, integral_mul_const, μ, ν, ← hcomp]

end RicciFlow.Analysis.Heat.Evolving
