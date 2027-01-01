/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted terminal comparisons for the restart.
-/
import ChartSlope
import ResolutionPositive
import DifferentialGeometry.Geometry.Curvature.RicciPullback

noncomputable section
open Filter Set MeasureTheory Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential FCapacityCanonicalApproximation
open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof
open scoped Manifold ContDiff Topology ENNReal

namespace MMPCheck
open Projective DifferentialGeometry.PDE.RicciFlow
attribute [local instance] ComplexManifold.realIsManifold

variable {E N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ, E) ∞ N]
    [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)


variable {V : Type*} [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ∞ V]
    [T2Space V] [SigmaCompactSpace V]
private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric

omit [SigmaCompactSpace N] [SigmaCompactSpace V] in
/-- Ricci tensors correspond on a holomorphic open lift carrying the
metric. The differential is taken on the underlying real manifolds. -/
theorem lift_ricci (j : N → V) (hj : nativeDiscPointForward E j)
    (h : SmoothRiemannianMetric II V) (k : SmoothRiemannianMetric II N)
    (hk : nativeDiscPointIsometry k h j) (x : N) (v w : TangentSpace II x) :
    ricciTensor k x v w =
      ricciTensor h (j x) (mfderiv II II j x v) (mfderiv II II j x w) := by
  obtain ⟨-, D, e, -, he⟩ := hj
  let f : N ≃ₘ⟮II, II⟯ D :=
    ⟨e.toEquiv, SchwarzPotential.contMDiff_real_of_complex e.contMDiff,
      SchwarzPotential.contMDiff_real_of_complex e.symm.contMDiff⟩
  rw [show j = (Subtype.val : D → V) ∘ f from (funext he).symm] at hk ⊢
  have hmet : k = Diffeomorph.pullbackMetricCross (h.restrictOpen D) f := by
    apply SmoothRiemannianMetric.ext_inner
    intro y u a
    rw [hk, Diffeomorph.pullbackMetricCross_inner, SmoothRiemannianMetric.restrictOpen_inner,
      mfderiv_comp y (contMDiff_subtype_val.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0))
        (f.contMDiff.mdifferentiableAt (by decide)), mfderiv_subtype_val]
    rfl
  rw [hmet, ricciTensor_pullbackMetricCross, ricciTensor_restrictOpen,
    mfderiv_comp x (contMDiff_subtype_val.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0))
      (f.contMDiff.mdifferentiableAt (by decide))]
  rfl

open DifferentialGeometry.DifferentialForm

omit [SigmaCompactSpace N] [SigmaCompactSpace V] in
/-- Both the form and the scalar weight pull back along the metric
lift. The Ricci term includes the complex structure in the first slot. -/
theorem lift_curvature (j : N → V) (hj : nativeDiscPointForward E j)
    (h : SmoothRiemannianMetric II V) (k : SmoothRiemannianMetric II N)
    (hk : nativeDiscPointIsometry k h j)
    (R : V → ℝ) (hs : ContMDiff II 𝓘(ℝ) ∞ (fun y => Real.log (R y))) (χ : Form E V 2)
    (hc : ∀ (y : V) (u w : TangentSpace II y),
      ((-(1 / 2 : ℝ)) • χ + manifoldDdc J _ hs) y ![u, w] = ricciFormAt h y u w) :
    let cj := SchwarzPotential.contMDiff_real_of_complex hj.1
    let ht : ContMDiff II 𝓘(ℝ) ∞ (fun y => Real.log (R (j y))) := hs.comp cj
    ∀ (x : N) (u w : TangentSpace II x),
      ((-(1 / 2 : ℝ)) • pullback j cj χ + manifoldDdc J _ ht) x ![u, w] =
        ricciFormAt k x u w := by
  intro cj ht x u w
  have hJ := fun y => canonicalRealTangentJ_mfderiv (hj.1.mdifferentiable (by simp) y)
  have he : (-(1 / 2 : ℝ)) • pullback j cj χ + manifoldDdc J _ ht =
      pullback j cj ((-(1 / 2 : ℝ)) • χ + manifoldDdc J _ hs) := by
    rw [pullback_add, pullback_smul, pullback_manifoldDdc J J cj hJ]
    rfl
  rw [he, pullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    show mfderiv II II j x ∘ ![u, w] = ![mfderiv II II j x u, mfderiv II II j x w] by
      funext l; fin_cases l <;> rfl, hc]
  unfold ricciFormAt
  rw [lift_ricci j hj h k hk, hJ]

end MMPCheck
end
