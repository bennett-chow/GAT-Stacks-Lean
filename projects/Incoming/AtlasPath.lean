/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted application of the affine path lemma to the prescribed atlas.
-/
import PrescribedMetric
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpath

/-! # Identify the returned metric with the pullback of the given flow

The same map pulls back both endpoint forms and both scalar functions.
The metric identity is needed only at proper times.
-/

noncomputable section

open Set Manifold Bundle ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.DifferentialForm DifferentialGeometry.PDE.RicciFlow
open FCapacityReferenceVolumeRicciProof
open scoped Manifold ContDiff Topology

namespace MMPCheck

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V U : Type*} [TopologicalSpace V] [TopologicalSpace U]
    [ChartedSpace F V] [ChartedSpace F U]
    [IsManifold 𝓘(ℂ, F) ∞ V] [IsManifold 𝓘(ℂ, F) ∞ U]
    [T2Space V]

attribute [local instance] ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, F)
local notation "IC" => 𝓘(ℂ, F)

/-- Use endpoint potentials for the two pulled forms. No equality of metrics,
nor a second affine path on V, is assumed. -/
theorem atlas_path (b : V ≃ₘ⟮II, II⟯ U) (hj : ContMDiff IC IC ∞ b)
    {T : ℝ} {A B : Form F U 2} {H K : V → V → ℝ}
    (ha : nativeDiscPointModel H (pullback b b.contMDiff A))
    (hb : nativeDiscPointModel K (pullback b b.contMDiff B))
    {φ ν : ℝ → C^∞⟮II, U; ℝ⟯} {g : ℝ → SmoothRiemannianMetric II U}
    (hp : nativeDiscPointPath T A (T⁻¹ • (B - A)) g φ ν)
    {h : ℝ → SmoothRiemannianMetric II V}
    (hh : ∀ t ∈ Ioo 0 T, ∀ x : V, ∀ v w : TangentSpace II x,
      (h t).inner x v w = localDdc (fun y =>
        (1 - t / T) * (H x y - 0) + t / T * (K x y - (0 + T * 0)) + φ t (b y))
          x v (J x w)) :
    let G := fun t => Diffeomorph.pullbackMetricCross (g t) b
    let a := pullback b b.contMDiff A
    let c := pullback b b.contMDiff B
    let f := fun t => (⟨(φ t) ∘ b, (φ t).contMDiff.comp b.contMDiff⟩ : C^∞⟮II, V; ℝ⟯)
    let k := fun t => (⟨(ν t) ∘ b, (ν t).contMDiff.comp b.contMDiff⟩ : C^∞⟮II, V; ℝ⟯)
    nativeDiscPointPath T a (T⁻¹ • (c - a)) G f k ∧ EqOn h G (Ioo 0 T) := by
  intro G a c f k
  have ht : nativeDiscPointTransport b g G := by
    intro t x v w
    exact Diffeomorph.pullbackMetricCross_inner (g t) b x v w
  have he : pullback b b.contMDiff (T⁻¹ • (B - A)) = T⁻¹ • (c - a) := by
    rw [pullback_smul, sub_eq_add_neg, ← neg_one_smul ℝ A, pullback_add,
      pullback_smul, neg_one_smul, ← sub_eq_add_neg]
  have hG : nativeDiscPointPath T a (T⁻¹ • (c - a)) G f k := by
    rw [← he]
    exact (native_disc_marking_pointpath F b hj T A _ g φ ν G ht hp).2.2
  refine ⟨hG, prescribed_metric_zero (φ := f) ha hb ?_ hh⟩
  exact fun t ht' => ⟨(hG.2.2.2 t ht').1.1, (hG.2.2.2 t ht').2⟩

end MMPCheck

end
