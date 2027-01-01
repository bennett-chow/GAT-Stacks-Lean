/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Elliptic.WeightedRegularity
import RicciFlow.Geometry.Operator.PositiveWeightedLaplacian

/-! # From Sobolev weighted Poisson solutions to the smooth geometric equation -/

noncomputable section
open Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainSmoothMul
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Analysis

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The smooth positive density underlying the weighted Riemannian measure. -/
def expNegDensity (f : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x => Real.exp (-f x), Real.contDiff_exp.contMDiff.comp f.contMDiff.neg⟩

omit [NeZero (Module.finrank ℝ E)] in
/-- Agreement between the Sobolev mean and the weighted manifold integral. -/
theorem weightedMean_expNeg_smooth (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (u : SmoothScalar g) :
    weightedMean g (expNegDensity f) (smoothToH1Compl g u) =
      ∫ x, u.toFun x ∂weightedVolume g f := by
  rw [weightedMean_smooth, integral_weightedVolume]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun x => mul_comm _ _))

omit [NeZero (Module.finrank ℝ E)] in
/-- Agreement between the Sobolev form and the actual weighted gradient energy. -/
theorem weightedDirichletForm_expNeg_smooth (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (u v : SmoothScalar g) :
    weightedDirichletForm g (expNegDensity f) (smoothToH1Compl g u) (smoothToH1Compl g v) =
      ∫ x, g.inner x (gradFun g u.toFun x) (gradFun g v.toFun x) ∂weightedVolume g f := by
  rw [weightedDirichletForm_smooth, integral_weightedVolume]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun x => mul_comm _ _))

omit [NeZero (Module.finrank ℝ E)] in
/-- Agreement between the Sobolev scalar form and the weighted data pairing. -/
theorem weightedL2Form_expNeg_smooth (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (u v : SmoothScalar g) :
    weightedL2Form g (expNegDensity f) (smoothToH1Compl g u) (smoothToH1Compl g v) =
      ∫ x, u.toFun x * v.toFun x ∂weightedVolume g f := by
  rw [weightedL2Form_smooth, integral_weightedVolume]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun x => mul_comm _ _))

/-- Smoothness of the weak solution for a smooth positive exponential density. -/
theorem weightedWeak_eq_smooth (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (h : SmoothScalar g) (u : H1Compl g)
    (hu : ∀ v : H1Compl g, weightedDirichletForm g (expNegDensity f) u v =
      weightedL2Form g (expNegDensity f) (smoothToH1Compl g h) v) :
    ∃ w : SmoothScalar g, u = smoothToH1Compl g w := by
  let a : C^∞⟮I, M; ℝ⟯ := ⟨fun x => Real.exp (-f x / 2),
    Real.contDiff_exp.contMDiff.comp (f.contMDiff.neg.div_const 2)⟩
  let b : C^∞⟮I, M; ℝ⟯ := ⟨fun x => Real.exp (f x / 2),
    Real.contDiff_exp.contMDiff.comp (f.contMDiff.div_const 2)⟩
  have hab : ∀ x, a x * b x = 1 := by
    intro x
    change Real.exp (-f x / 2) * Real.exp (f x / 2) = 1
    rw [← Real.exp_add, show -f x / 2 + f x / 2 = 0 by ring, Real.exp_zero]
  have haa : a*a = expNegDensity f := by
    ext x
    change Real.exp (-f x / 2) * Real.exp (-f x / 2) = Real.exp (-f x)
    rw [← Real.exp_add, show -f x / 2 + -f x / 2 = -f x by ring]
  exact weightedWeak_eq_smooth_of_square g a b hab h u (by simpa only [haa] using hu)

omit [NeZero (Module.finrank ℝ E)] in
/-- A smooth weak solution satisfies the positive weighted Laplace equation
at every point. The proof uses the residual itself as a test function. -/
theorem positiveWeightedLaplacian_eq_of_weak (g : SmoothRiemannianMetric I M)
    (f h u : C^∞⟮I, M; ℝ⟯)
    (hu : ∀ v : C^∞⟮I, M; ℝ⟯,
      (∫ x, g.inner x (gradFun g v x) (gradFun g u x) ∂weightedVolume g f) =
        ∫ x, v x * h x ∂weightedVolume g f) :
    ∀ x, positiveWeightedLaplacian g f u x = h x := by
  have hL : ContMDiff I 𝓘(ℝ, ℝ) ∞ (positiveWeightedLaplacian g f u) :=
    (weightedLaplacian_contMDiff g f u).neg
  let d : C^∞⟮I, M; ℝ⟯ :=
    ⟨fun x => positiveWeightedLaplacian g f u x - h x, hL.sub h.contMDiff⟩
  have he := (positiveWeightedLaplacian_green g f d u).trans (hu d)
  have h0 : (∫ x, d x * d x ∂weightedVolume g f) = 0 := by
    have h1 := (d.contMDiff.continuous.mul hL.continuous).integrable_of_hasCompactSupport
      (μ := weightedVolume g f) (HasCompactSupport.of_compactSpace _)
    have h2 := (d.contMDiff.continuous.mul h.contMDiff.continuous).integrable_of_hasCompactSupport
      (μ := weightedVolume g f) (HasCompactSupport.of_compactSpace _)
    change (∫ x, d x * (positiveWeightedLaplacian g f u x - h x) ∂weightedVolume g f) = 0
    simp_rw [mul_sub]
    have hi := integral_sub h1 h2
    simp only [Pi.mul_apply] at hi
    rw [hi, he, sub_self]
  rw [integral_weightedVolume] at h0
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hc : Continuous (fun x => d x * d x * Real.exp (-f x)) :=
    (d.contMDiff.continuous.mul d.contMDiff.continuous).mul
      (Real.continuous_exp.comp f.contMDiff.continuous.neg)
  have hi := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun x => mul_nonneg (mul_self_nonneg (d x)) (Real.exp_pos _).le) hi).mp h0
  intro x
  have hx := congrFun (Measure.eq_of_ae_eq hae hc continuous_zero) x
  have hd : d x * d x = 0 := (mul_eq_zero.mp hx).resolve_right (Real.exp_ne_zero _)
  exact sub_eq_zero.mp (mul_self_eq_zero.mp hd)

end RicciFlow.Analysis
