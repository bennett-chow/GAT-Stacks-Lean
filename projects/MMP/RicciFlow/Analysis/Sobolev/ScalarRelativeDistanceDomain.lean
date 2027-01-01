/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
No license is granted by this file.
Authors: Yuan Liao (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.IntrinsicLipschitz
import RicciFlow.Analysis.Sobolev.ScalarRelativeApproximation

/-!
# Intrinsic Lipschitz scalars in the native relative H¹ domain

Finite actual volume and smooth compact cutoffs with vanishing gradient energy
place a bounded intrinsic Lipschitz scalar in the relative form domain of every
open set containing its topological support. The supported smooth approximants
converge in both actual scalar and metric-gradient L², and their whole canonical
lifts converge to the scalar-class-unique relative H¹ element with exact energy.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
  InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma compact_gradient_length_memLp (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f) :
    MemLp (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))) 2
      (riemannianVolumeMeasure I M g) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  let Z := gradG g ⟨f, hf⟩
  have hcont : Continuous (fun x => Real.sqrt (g.inner x (Z x) (Z x))) :=
    Real.continuous_sqrt.comp (TangentBundle.continuous_g_inner_of_smooth_sections g Z Z)
  apply hcont.memLp_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hfc
  intro x hx
  by_contra hxnot
  have hzero : gradFun g f x = 0 := by
    by_contra hne
    exact hxnot (support_gradFun_subset g f hne)
  apply hx
  change Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x)) = 0
  rw [hzero]
  simp only [map_zero, Real.sqrt_zero]

private lemma gradient_length_eLpNorm_tendsto_zero (g : SmoothRiemannianMetric I M)
    (χ : ℕ → M → ℝ)
    (hχ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (χ k))
    (hχc : ∀ k, HasCompactSupport (χ k))
    (henergy : Tendsto (fun k => ∫ x, g.inner x (gradFun g (χ k) x)
      (gradFun g (χ k) x) ∂riemannianVolumeMeasure I M g) atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (fun x => Real.sqrt
      (g.inner x (gradFun g (χ k) x) (gradFun g (χ k) x))) 2
      (riemannianVolumeMeasure I M g)) atTop (𝓝 0) := by
  let μ := riemannianVolumeMeasure I M g
  let q := fun k x => Real.sqrt (g.inner x (gradFun g (χ k) x) (gradFun g (χ k) x))
  have hm (k : ℕ) : MemLp (q k) 2 μ := compact_gradient_length_memLp g (hχ k) (hχc k)
  have heq (k : ℕ) : (eLpNorm (q k) 2 μ).toReal =
      Real.sqrt (∫ x, g.inner x (gradFun g (χ k) x) (gradFun g (χ k) x) ∂μ) := by
    have hsq : ‖(hm k).toLp (q k)‖ ^ 2 =
        ∫ x, g.inner x (gradFun g (χ k) x) (gradFun g (χ k) x) ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(hm k).coeFn_toLp] with x hx
      rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      apply Real.sq_sqrt
      by_cases hz : gradFun g (χ k) x = 0
      · simp only [hz, map_zero, le_refl]
      · exact (g.pos x _ hz).le
    rw [← Lp.norm_toLp (q k) (hm k), ← hsq]
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  apply (ENNReal.tendsto_toReal_zero_iff (fun k => (hm k).eLpNorm_lt_top.ne)).mp
  simp_rw [heq]
  simpa only [μ, Function.comp_def, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto 0).comp henergy

/-- Bounded intrinsic Lipschitz scalars admit supported compact smooth approximants
inside every open set containing their topological support. Their whole canonical
lifts converge to a relative H¹ element with the original scalar class, canonical
weak gradient, sharp metric bound and exact coefficient-one energy. The scalar
class alone determines this element among all ambient native H¹ elements. -/
theorem intrinsic_lipschitz_exists_scalarRelativeFormDomain_of_cutoffs_in_open
    (g : SmoothRiemannianMetric I M)
    [IsFiniteMeasure (riemannianVolumeMeasure I M g)]
    {u : M → ℝ} {L B : ℝ≥0}
    (hLip : ∀ x y, edist (u x) (u y) ≤
      (L : ℝ≥0∞) * riemannianEDistOf (I := I) g x y)
    (hB : ∀ x, ‖u x‖₊ ≤ B)
    (χ : ℕ → M → ℝ)
    (hχ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (χ k))
    (hχc : ∀ k, HasCompactSupport (χ k))
    (hχb : ∀ k x, χ k x ∈ Icc (0 : ℝ) 1)
    (hχlim : ∀ x, Tendsto (fun k => χ k x) atTop (𝓝 1))
    (hχenergy : Tendsto (fun k => ∫ x, g.inner x (gradFun g (χ k) x)
      (gradFun g (χ k) x) ∂riemannianVolumeMeasure I M g) atTop (𝓝 0))
    (D : Set M) (hD : IsOpen D) (huD : tsupport u ⊆ D) :
    HasWeakRiemannianGradLp g u (fun x => gradFun g u x) ∧
    ∃ hu : MemLp u 2 (riemannianVolumeMeasure I M g),
      MemLp (fun x => Real.sqrt (g.inner x (gradFun g u x) (gradFun g u x)))
        2 (riemannianVolumeMeasure I M g) ∧
      (∀ᵐ x ∂riemannianVolumeMeasure I M g,
        Real.sqrt (g.inner x (gradFun g u x) (gradFun g u x)) ≤ (L : ℝ)) ∧
      ∃ (v : ℕ → M → ℝ)
        (hv : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (v k) ∧ HasCompactSupport (v k) ∧
          tsupport (v k) ⊆ D),
        Tendsto (fun k => eLpNorm (fun x => v k x - u x) 2
          (riemannianVolumeMeasure I M g)) atTop (𝓝 0) ∧
        Tendsto (fun k => eLpNorm (fun x => Real.sqrt
          (g.inner x (gradFun g (v k) x - gradFun g u x)
            (gradFun g (v k) x - gradFun g u x))) 2
          (riemannianVolumeMeasure I M g)) atTop (𝓝 0) ∧
        let S : ℕ → SmoothCcTensorH1 g 0 0 := fun k =>
          ⟨SmoothCcTensor.ofScalar g (v k) (hv k).1 (hv k).2.1⟩
        ∃ a ∈ scalarRelativeFormDomain g D,
          Tendsto (fun k => smoothToTensorH1Compl g 0 0 (S k)) atTop (𝓝 a) ∧
          scalarH1ToL2 g a = hu.toLp u ∧
          Integrable (fun x => g.inner x (gradFun g u x) (gradFun g u x))
            (riemannianVolumeMeasure I M g) ∧
          ‖a‖ ^ 2 = ‖hu.toLp u‖ ^ 2 +
            ∫ x, g.inner x (gradFun g u x) (gradFun g u x)
              ∂riemannianVolumeMeasure I M g ∧
          ∀ b : TensorH1Compl g 0 0, scalarH1ToL2 g b = hu.toLp u → b = a := by
  obtain ⟨hG, hu, hGn, hbound⟩ := intrinsic_lipschitz_weakGradient_memL2 g hLip hB
  have hub : ∃ C : ℝ, ∀ x, |u x| ≤ C := by
    refine ⟨B, fun x => ?_⟩
    simpa only [← Real.norm_eq_abs] using
      (show ‖u x‖ ≤ (B : ℝ) from by exact_mod_cast hB x)
  exact ⟨hG, hu, hGn, hbound,
    hG.exists_tendsto_scalarRelativeFormDomain_of_cutoffs_in_open
      hu hGn hub χ hχ hχc hχb (Eventually.of_forall hχlim)
      (gradient_length_eLpNorm_tendsto_zero g χ hχ hχc hχenergy) D hD huD⟩

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
