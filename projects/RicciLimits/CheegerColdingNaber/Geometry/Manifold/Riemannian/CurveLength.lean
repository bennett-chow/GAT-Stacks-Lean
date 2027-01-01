/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Analysis.ODE.LinearGrowthComplete
import DifferentialGeometry.Geometry.Metric.Distance.Basic
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A displacement bound from intrinsic curve speed

Integrate the actual tangent norm along a C¹ curve. No completeness or existence
of minimizing geodesics is needed. The path-length argument follows the private
variable-speed lemma in DifferentialGeometry's Analysis/ODE/LinearGrowthComplete.lean,
commit 10ddf1ae376ca4679fbeca5631e37de9f1a32342, under Apache-2.0; see
licenses/DifferentialGeometry-Apache-2.0.txt.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A uniform intrinsic speed bound controls endpoint extended distance. -/
theorem riemannianEDistOf_le_of_speed_bound
    (g : SmoothRiemannianMetric I M) {γ : ℝ → M} {a b C : ℝ}
    (hab : a ≤ b) (hC : 0 ≤ C)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc a b))
    (hvel : ∀ t ∈ Icc a b, Real.sqrt (g.inner (γ t)
      (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)) ≤ C) :
    riemannianEDistOf g (γ a) (γ b) ≤ ENNReal.ofReal (C * (b - a)) := by
  let cg : ContinuousRiemannianMetric E (fun x : M => TangentSpace I x) :=
    g.toContinuousRiemannianMetric
  let : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨cg.toRiemannianMetric⟩
  have hpath : riemannianEDist I (γ a) (γ b) ≤ pathELength I γ a b :=
    riemannianEDist_le_pathELength hγ rfl rfl hab
  apply hpath.trans
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  calc
    _ ≤ ∫⁻ _t in Icc a b, ENNReal.ofReal C := by
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      rw [tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g]
      exact ENNReal.ofReal_le_ofReal (hvel t ht)
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
        ← ENNReal.ofReal_mul hC]
end DifferentialGeometry
