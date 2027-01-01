/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Distance.Basic
import DifferentialGeometry.Geometry.Metric.Construction.Immersion
import DifferentialGeometry.Geometry.Metric.Product

/-!
# Distance contraction from tangent contraction

A C¹ map that decreases the quadratic metric pairing decreases the canonical
extended Riemannian distance. The proof maps each admissible C¹ path and compares
its length, then takes infima. No existence of a minimizing path is required.
In particular, completeness, connectedness and injectivity are unnecessary.

The first projection of any fixed immersion into a Riemannian product decreases
distance for the induced metric. This applies to the compact metric families
used for complete-flow heat-kernel approximation, including points in the cap.
It does not identify intrinsic balls or assert equality of core distances.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `riemannianEDistOf_map_le_of_inner_le` from
`riemannianEDistOf_snd_le_prod` in `Geometry/Metric/Product/Completeness.lean`. Changes: the
projection of a product is generalised to a smooth map with a pointwise bound on the pulled-back
metric.
-/

noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Geometry.Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

/-- A C¹ map with pointwise quadratic metric contraction decreases extended
Riemannian distance, including when no admissible path joins the source points. -/
theorem riemannianEDistOf_map_le_of_inner_le
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {f : M → N} (hf : ContMDiff I J 1 f)
    (hbound : ∀ (x : M) (v : TangentSpace I x),
      h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x v) ≤ g.inner x v v)
    (x y : M) : riemannianEDistOf h (f x) (f y) ≤ riemannianEDistOf g x y := by
  rw [edistOf_iInf, edistOf_iInf]
  refine le_iInf fun γ => le_iInf fun hγ => ?_
  let γ' : Path (f x) (f y) := γ.map hf.continuous
  have hγ' : CMDiff 1 γ' := hf.comp hγ
  calc
    _ ≤ ∫⁻ t, ENNReal.ofReal (Real.sqrt
        (h.inner (γ' t) (mfderiv% γ' t 1) (mfderiv% γ' t 1))) :=
      iInf_le_of_le γ' (iInf_le_of_le hγ' le_rfl)
    _ ≤ _ := by
      refine lintegral_mono fun t => ?_
      apply ENNReal.ofReal_le_ofReal
      apply Real.sqrt_le_sqrt
      have hder := mfderiv_comp_apply t (hf.mdifferentiableAt one_ne_zero)
        (hγ.mdifferentiableAt one_ne_zero) 1
      change h.inner (f (γ t)) (mfderiv% (f ∘ γ) t 1)
        (mfderiv% (f ∘ γ) t 1) ≤ _
      rw [hder]
      exact hbound (γ t) (mfderiv% γ t 1)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] [T2Space N]
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] {B : Type*} [TopologicalSpace B]
  {L : ModelWithCorners ℝ A B} [L.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace B P] [IsManifold L ∞ P] [T2Space P]

/-- Projection to the first factor decreases distance for the metric induced
by any smooth immersion into a product. No embedding or completeness is needed. -/
theorem riemannianEDistOf_fst_le_immersionInducedMetric_prod
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    {f : P → M × N} (hf : IsImmersion L (I.prod J) ∞ f) (x y : P) :
    riemannianEDistOf g (f x).1 (f y).1 ≤
      riemannianEDistOf (immersionInducedMetric (g.prod h) hf) x y := by
  apply riemannianEDistOf_map_le_of_inner_le (immersionInducedMetric (g.prod h) hf) g
    (f := fun p => (f p).1) ((contMDiff_fst.comp hf.contMDiff).of_le (by simp))
  intro p v
  have hd : mfderiv L I (fun p => (f p).1) p v = (mfderiv L (I.prod J) f p v).1 := by
    have hder := mfderiv_comp_apply p
      ((contMDiff_fst (I := I) (J := J) (n := ∞)).mdifferentiableAt (by simp))
      (hf.contMDiff.mdifferentiableAt (by simp)) v
    rw [mfderiv_fst] at hder
    exact hder
  rw [hd, immersionInducedMetric_inner, SmoothRiemannianMetric.prod_inner]
  exact le_add_of_nonneg_right
    (metric_inner_self_nonneg h (f p).2 (mfderiv L (I.prod J) f p v).2)
end RicciFlow.Geometry.Metric
