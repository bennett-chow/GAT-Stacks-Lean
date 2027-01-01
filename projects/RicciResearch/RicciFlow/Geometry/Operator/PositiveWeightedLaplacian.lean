/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.WeightedLaplacian
import DifferentialGeometry.Analysis.Elliptic.HarmonicRigidity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The nonnegative weighted Laplacian on a closed manifold

We use the actual Riemannian volume and the density `exp (-f)`. The operator
is the negative of the existing geometric weighted Laplacian. No normalization
of the weighted measure is required for Green's identity or the kernel theorem.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The measure with smooth strictly positive density `exp (-f)` relative to volume. -/
def weightedVolume (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) : Measure M :=
  (riemannianVolumeMeasure I M g).withDensity (fun x => ENNReal.ofReal (Real.exp (-f x)))

/-- Weighted integrals are integrals against the prescribed density and volume. -/
theorem integral_weightedVolume (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (h : M → ℝ) :
    ∫ x, h x ∂weightedVolume g f =
      ∫ x, h x * Real.exp (-f x) ∂riemannianVolumeMeasure I M g := by
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (-f x))) :=
    ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp f.contMDiff.continuous.neg).measurable
  calc
    _ = ∫ x, (ENNReal.ofReal (Real.exp (-f x))).toReal • h x
        ∂riemannianVolumeMeasure I M g :=
      integral_withDensity_eq_integral_toReal_smul hm
        (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) h
    _ = _ := by
      simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]

variable [I.Boundaryless]

/-- The nonnegative sign convention `L = -Δ_f`. -/
def positiveWeightedLaplacian (g : SmoothRiemannianMetric I M)
    (f u : C^∞⟮I, M; ℝ⟯) (x : M) : ℝ := -weightedLaplacian g f u x

variable [CompactSpace M]

omit [I.Boundaryless] in
/-- A smooth positive weight on a compact manifold has finite total mass. -/
instance weightedVolume_isFiniteMeasure (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) : IsFiniteMeasure (weightedVolume g f) := by
  let : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  exact isFiniteMeasure_withDensity_ofReal
    ((Real.continuous_exp.comp f.contMDiff.continuous.neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).2

/-- Green's identity with exactly the nonnegative operator and weighted measure. -/
theorem positiveWeightedLaplacian_green (g : SmoothRiemannianMetric I M)
    (f h u : C^∞⟮I, M; ℝ⟯) :
    (∫ x, h x * positiveWeightedLaplacian g f u x ∂weightedVolume g f) =
      ∫ x, g.inner x (gradFun g h x) (gradFun g u x) ∂weightedVolume g f := by
  rw [integral_weightedVolume, integral_weightedVolume]
  simp only [positiveWeightedLaplacian, mul_neg, neg_mul, integral_neg]
  rw [integral_mul_weightedLaplacian_eq_neg_integral_inner_grad g f h u
    (HasCompactSupport.of_compactSpace _), neg_neg]

/-- The same Green identity proves weighted symmetry. -/
theorem positiveWeightedLaplacian_symmetric (g : SmoothRiemannianMetric I M)
    (f h u : C^∞⟮I, M; ℝ⟯) :
    (∫ x, h x * positiveWeightedLaplacian g f u x ∂weightedVolume g f) =
      ∫ x, u x * positiveWeightedLaplacian g f h x ∂weightedVolume g f := by
  rw [positiveWeightedLaplacian_green, positiveWeightedLaplacian_green]
  congr 1
  funext x
  exact (g.symm x _ _)

/-- Nonnegativity is a consequence of the Riemannian energy identity. -/
theorem positiveWeightedLaplacian_nonneg (g : SmoothRiemannianMetric I M)
    (f u : C^∞⟮I, M; ℝ⟯) :
    0 ≤ ∫ x, u x * positiveWeightedLaplacian g f u x ∂weightedVolume g f := by
  rw [positiveWeightedLaplacian_green]
  exact integral_nonneg (fun x => metric_inner_self_nonneg g x _)

/-- The image of the weighted Laplacian has zero weighted mean. -/
theorem integral_positiveWeightedLaplacian (g : SmoothRiemannianMetric I M)
    (f u : C^∞⟮I, M; ℝ⟯) :
    (∫ x, positiveWeightedLaplacian g f u x ∂weightedVolume g f) = 0 := by
  have h := positiveWeightedLaplacian_symmetric g f (ContMDiffMap.const 1) u
  simp only [positiveWeightedLaplacian, weightedLaplacian_const,
    neg_zero, mul_zero, integral_zero] at h
  change (∫ x, 1 * positiveWeightedLaplacian g f u x ∂weightedVolume g f) = 0 at h
  simpa only [one_mul] using h

/-- On a connected closed manifold, every smooth weighted harmonic function is constant. -/
theorem exists_eq_const_of_positiveWeightedLaplacian_eq_zero [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (f u : C^∞⟮I, M; ℝ⟯)
    (hu : ∀ x, positiveWeightedLaplacian g f u x = 0) :
    ∃ c : ℝ, ∀ x, u x = c := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  let : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hc : Continuous (fun x =>
      g.inner x (gradFun g u x) (gradFun g u x) * Real.exp (-f x)) :=
    (DifferentialGeometry.Analysis.Laplacian.continuous_inner_gradFun_self g u).mul
      (Real.continuous_exp.comp f.contMDiff.continuous.neg)
  have hi := hc.integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _)
  have he : (∫ x, g.inner x (gradFun g u x) (gradFun g u x) * Real.exp (-f x) ∂μ) = 0 := by
    have hg := positiveWeightedLaplacian_green g f u u
    simp only [hu, mul_zero, integral_zero] at hg
    rw [integral_weightedVolume] at hg
    exact hg.symm
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun x => mul_nonneg (metric_inner_self_nonneg g x _) (Real.exp_pos _).le) hi).mp he
  have hz : ∀ x, gradFun g u x = 0 := by
    intro x
    have heq := congrFun (Measure.eq_of_ae_eq hae hc continuous_zero) x
    have hn := (mul_eq_zero.mp heq).resolve_right (Real.exp_ne_zero _)
    by_contra hne
    exact (g.pos x _ hne).ne' hn
  have hl : IsLocallyConstant (fun x => u x) := by
    apply isLocallyConstant_of_mfderiv_eq_zero (u.contMDiff.mdifferentiable (by simp))
    intro x
    ext v
    rw [← inner_gradFun g u x v, hz x]
    exact congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L v) (map_zero (g.inner x))
  obtain ⟨c, hc⟩ := hl.exists_eq_const
  exact ⟨c, fun x => congrFun hc x⟩

/-- On a probability-weighted closed connected manifold, equal images and equal
means determine the smooth function uniquely. This is the uniqueness half of
the normalized weighted Poisson problem. -/
theorem eq_of_positiveWeightedLaplacian_eq_of_integral_eq [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    [IsProbabilityMeasure (weightedVolume g f)] (u v : C^∞⟮I, M; ℝ⟯)
    (hL : ∀ x, positiveWeightedLaplacian g f u x = positiveWeightedLaplacian g f v x)
    (hmean : (∫ x, u x ∂weightedVolume g f) = ∫ x, v x ∂weightedVolume g f) : u = v := by
  have hd : ∀ x, positiveWeightedLaplacian g f (u - v) x = 0 := by
    intro x
    have h := hL x
    simp only [positiveWeightedLaplacian] at h ⊢
    rw [sub_eq_add_neg, ← neg_one_smul ℝ v, weightedLaplacian_add,
      weightedLaplacian_const_smul]
    linarith
  obtain ⟨c, hc⟩ := exists_eq_const_of_positiveWeightedLaplacian_eq_zero g f (u - v) hd
  have hiu := u.contMDiff.continuous.integrable_of_hasCompactSupport
    (μ := weightedVolume g f) (HasCompactSupport.of_compactSpace _)
  have hiv := v.contMDiff.continuous.integrable_of_hasCompactSupport
    (μ := weightedVolume g f) (HasCompactSupport.of_compactSpace _)
  have hz : (∫ x, (u - v) x ∂weightedVolume g f) = 0 := by
    change (∫ x, u x - v x ∂weightedVolume g f) = 0
    rw [integral_sub hiu hiv, hmean, sub_self]
  simp only [hc, integral_const, probReal_univ, one_smul] at hz
  ext x
  have hx := hc x
  change u x - v x = c at hx
  exact sub_eq_zero.mp (hx.trans hz)

end RicciFlow.Geometry.Operator
