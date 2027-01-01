/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lp.Basic
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Compact smooth multipliers for weak Riemannian gradients

Multiplication by a compactly supported smooth scalar preserves the native
intrinsic `W¹,p` witness for `1 ≤ p`, on a possibly noncompact manifold.
Integrability is localized to compact supports; all energy norms use the given
Riemannian metric and its volume measure.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [Module.Finite ℝ E] [T2Space M] [SigmaCompactSpace M] in
private lemma metric_length_compactSupport (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : HasCompactSupport (fun x : M => (X x : E))) :
    HasCompactSupport (fun x => Real.sqrt (g.inner x (X x) (X x))) := by
  refine hX.mono ?_
  intro x hx hzero
  apply hx
  have hz : X x = (0 : TangentSpace I x) := hzero
  change Real.sqrt (g.inner x (X x) (X x)) = 0
  rw [hz, map_zero]
  simp only [Real.sqrt_zero]

private lemma pairing_integrable_of_compactSupport
    {g : SmoothRiemannianMetric I M} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) p
      (riemannianVolumeMeasure I M g))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : HasCompactSupport (fun x : M => (X x : E))) :
    Integrable (fun x => g.inner x (G x) (X x))
      (riemannianVolumeMeasure I M g) := by
  let : IsLocallyFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hnorm : Continuous (fun x => Real.sqrt (g.inner x (X x) (X x))) :=
    Real.continuous_sqrt.comp
      (TangentBundle.continuous_g_inner_of_smooth_sections g X X)
  have hdom := (hGn.locallyIntegrable hp).integrable_smul_right_of_hasCompactSupport
    hnorm (metric_length_compactSupport g X hX)
  refine hdom.mono' (hG.pairing_aestronglyMeasurable X) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact g.abs_metric_inner_le_sqrt_metric_quadratic x (G x) (X x)

private lemma weak_smooth_mul_of_compactSupport [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u φ : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u p (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) p
      (riemannianVolumeMeasure I M g))
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφc : HasCompactSupport φ) :
    HasWeakRiemannianGradLp g (fun x => φ x * u x)
      (fun x => φ x • G x + u x • gradFun (I := I) g φ x) := by
  let : IsLocallyFiniteMeasure (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isLocallyFiniteMeasure g
  let Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := gradG g ⟨φ, hφ⟩
  have hZc : HasCompactSupport (fun x : M => (Z x : E)) :=
    hasCompactSupport_grad_g g ⟨φ, hφ⟩ hφc
  have hpair (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
      g.inner x (φ x • G x + u x • gradFun (I := I) g φ x) (X x) =
        φ x * g.inner x (G x) (X x) + u x * g.inner x (Z x) (X x) := by
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
    rfl
  have hZ (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
      Continuous (fun x => g.inner x (Z x) (X x)) :=
    TangentBundle.continuous_g_inner_of_smooth_sections g Z X
  refine ⟨?_, ?_⟩
  · intro X
    have hm := (hφ.continuous.aestronglyMeasurable.mul
        (hG.pairing_aestronglyMeasurable X)).add
      (hu.aestronglyMeasurable.mul (hZ X).aestronglyMeasurable)
    exact hm.congr (Eventually.of_forall fun x => (hpair X x).symm)
  · intro X _hX
    let Y := smoothSmul φ hφ X
    have hY : HasCompactSupport (fun x : M => (Y x : E)) := by
      change HasCompactSupport (fun x : M => φ x • (X x : E))
      exact hφc.smul_right
    have hweak := hG.pairing_eq Y hY
    have hleft_eq : (fun x => g.inner x (G x) (Y x)) =
        (fun x => φ x * g.inner x (G x) (X x)) := by
      funext x
      change g.inner x (G x) (φ x • X x) = _
      rw [map_smul, smul_eq_mul]
    have hleft : Integrable (fun x => φ x * g.inner x (G x) (X x))
        (riemannianVolumeMeasure I M g) := by
      rw [← hleft_eq]
      exact pairing_integrable_of_compactSupport hp hG hGn Y hY
    have hZXc : HasCompactSupport (fun x => g.inner x (Z x) (X x)) := by
      refine hZc.mono ?_
      intro x hx hzero
      apply hx
      have hz : Z x = (0 : TangentSpace I x) := hzero
      change g.inner x (Z x) (X x) = 0
      rw [hz, map_zero]
      rfl
    have hright : Integrable (fun x => u x * g.inner x (Z x) (X x))
        (riemannianVolumeMeasure I M g) :=
      (hu.locallyIntegrable hp).integrable_smul_right_of_hasCompactSupport (hZ X) hZXc
    have hdiv : Integrable (fun x => φ x * u x * divergenceG g X x)
        (riemannianVolumeMeasure I M g) := by
      have h := (hu.locallyIntegrable hp).integrable_smul_right_of_hasCompactSupport
        (hφ.continuous.mul (divergence_g_contMDiff g X).continuous) hφc.mul_right
      simpa only [smul_eq_mul, Pi.mul_apply, mul_left_comm, mul_assoc] using h
    have hact (x : M) : tangentSectionAction X φ x = g.inner x (Z x) (X x) := by
      rw [g.symm x (Z x) (X x)]
      exact tangentSectionAction_eq_inner_grad_g g ⟨φ, hφ⟩ X x
    have hright_eq : (fun x => u x * divergenceG g Y x) =
        (fun x => φ x * u x * divergenceG g X x +
          u x * g.inner x (Z x) (X x)) := by
      funext x
      rw [show divergenceG g Y x =
          φ x * divergenceG g X x + tangentSectionAction X φ x from
        divergence_g_smoothSmul g φ hφ X x, hact x]
      ring
    rw [hleft_eq, hright_eq, integral_add hdiv hright] at hweak
    rw [integral_congr_ae (Eventually.of_forall (hpair X)), integral_add hleft hright]
    linarith

/-- A compact smooth multiplier preserves an intrinsic weak `W¹,p` witness.
The returned field is the product-rule field, and the scalar support stays inside
the multiplier's support. The manifold need not be compact or complete. -/
theorem HasWeakRiemannianGradLp.smooth_mul_witness_of_hasCompactSupport [I.Boundaryless]
    {g : SmoothRiemannianMetric I M} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {u φ : M → ℝ} {G : ∀ x : M, TangentSpace I x}
    (hG : HasWeakRiemannianGradLp g u G)
    (hu : MemLp u p (riemannianVolumeMeasure I M g))
    (hGn : MemLp (fun x => Real.sqrt (g.inner x (G x) (G x))) p
      (riemannianVolumeMeasure I M g))
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφc : HasCompactSupport φ) :
    MemLp (fun x => φ x * u x) p (riemannianVolumeMeasure I M g) ∧
      HasWeakRiemannianGradLp g (fun x => φ x * u x)
        (fun x => φ x • G x + u x • gradFun (I := I) g φ x) ∧
      MemLp (fun x => Real.sqrt
        (g.inner x (φ x • G x + u x • gradFun (I := I) g φ x)
          (φ x • G x + u x • gradFun (I := I) g φ x))) p
        (riemannianVolumeMeasure I M g) ∧
      tsupport (fun x => φ x * u x) ⊆ tsupport φ ∧
      HasCompactSupport (fun x => φ x * u x) := by
  let μ := riemannianVolumeMeasure I M g
  let Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ := gradG g ⟨φ, hφ⟩
  have hφtop : MemLp φ ⊤ μ := hφ.continuous.memLp_top_of_hasCompactSupport hφc μ
  refine ⟨hφtop.fun_mul hu, weak_smooth_mul_of_compactSupport hp hG hu hGn hφ hφc,
    ?_, tsupport_mul_subset_left, hφc.mul_right⟩
  change MemLp (fun x => Real.sqrt
    (g.inner x (φ x • G x + u x • Z x) (φ x • G x + u x • Z x))) p μ
  have hZ : Continuous (fun x => Real.sqrt (g.inner x (Z x) (Z x))) :=
    Real.continuous_sqrt.comp
      (TangentBundle.continuous_g_inner_of_smooth_sections g Z Z)
  have hZtop : MemLp (fun x => Real.sqrt (g.inner x (Z x) (Z x))) ⊤ μ :=
    hZ.memLp_top_of_hasCompactSupport
      (metric_length_compactSupport g Z (hasCompactSupport_grad_g g ⟨φ, hφ⟩ hφc)) μ
  have hGself : AEStronglyMeasurable (fun x => g.inner x (G x) (G x)) μ := by
    have hmeas := hGn.aestronglyMeasurable.pow 2
    refine hmeas.congr (Eventually.of_forall fun x => ?_)
    apply Real.sq_sqrt
    by_cases hx : G x = 0
    · simpa only [hx, map_zero] using (le_rfl : (0 : ℝ) ≤ 0)
    · exact (g.pos x (G x) hx).le
  have hZself : AEStronglyMeasurable (fun x => g.inner x (Z x) (Z x)) μ :=
    (TangentBundle.continuous_g_inner_of_smooth_sections g Z Z).aestronglyMeasurable
  have hcross : AEStronglyMeasurable (fun x => g.inner x (G x) (Z x)) μ :=
    hG.pairing_aestronglyMeasurable Z
  have hφmeas : AEStronglyMeasurable φ μ := hφ.continuous.aestronglyMeasurable
  have humeas : AEStronglyMeasurable u μ := hu.aestronglyMeasurable
  have hself : AEStronglyMeasurable (fun x =>
      g.inner x (φ x • G x + u x • Z x) (φ x • G x + u x • Z x)) μ := by
    have hm := (((hφmeas.pow 2).mul hGself).add
        (((hφmeas.const_mul 2).mul humeas).mul hcross)).add
      ((humeas.pow 2).mul hZself)
    refine hm.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply,
      map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
    rw [g.symm x (Z x) (G x)]
    ring
  have hnorm : AEStronglyMeasurable (fun x =>
      Real.sqrt (g.inner x (φ x • G x + u x • Z x)
        (φ x • G x + u x • Z x))) μ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hself
  have hdom : MemLp (fun x =>
      ‖φ x‖ * Real.sqrt (g.inner x (G x) (G x)) +
        Real.sqrt (g.inner x (Z x) (Z x)) * ‖u x‖) p μ :=
    (hφtop.norm.fun_mul hGn).add (hZtop.fun_mul hu.norm)
  refine hdom.mono hnorm (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg
    (add_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))]
  have hb := Geometry.Riemannian.sqrt_inner_add_le g x (φ x • G x) (u x • Z x)
  rw [Geometry.Riemannian.sqrt_inner_smul, Geometry.Riemannian.sqrt_inner_smul] at hb
  simpa only [Real.norm_eq_abs, mul_comm] using hb

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
