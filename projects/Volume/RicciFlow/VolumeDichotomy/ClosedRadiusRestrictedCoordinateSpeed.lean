/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
import Mathlib.Analysis.Real.Sqrt

/-! # The same physical coordinate speed in a nested open spatial patch -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Lifting an actual coordinate inverse into two prescribed open patches
retains its original metric derivative bound with exactly the same constant. -/
theorem coordinate_speed_bound_on_nested_open_patch
    (g : SmoothRiemannianMetric I M) (W : TopologicalSpace.Opens M)
    (U : TopologicalSpace.Opens W) {O S : Set V} (openO : IsOpen O) (subset : S ⊆ O)
    (f : V → U) (smooth : ContMDiffOn 𝓘(ℝ, V) I 1 f O) (raw : V → M)
    (same : ∀ x ∈ O, (f x).val.val = raw x) (C : ℝ)
    (bound : ∀ x ∈ S, ∀ v : V,
      Real.sqrt (g.inner (raw x) (mfderiv 𝓘(ℝ, V) I raw x v)
        (mfderiv 𝓘(ℝ, V) I raw x v)) ≤ C*‖v‖) :
    ∀ x ∈ S, ∀ v : V,
      Real.sqrt (((g.restrictOpen W).restrictOpen U).inner (f x)
        (mfderiv 𝓘(ℝ, V) I f x v) (mfderiv 𝓘(ℝ, V) I f x v)) ≤ C*‖v‖ := by
  intro x hx v
  have hxO := subset hx
  have df := (smooth.contMDiffAt (openO.mem_nhds hxO)).mdifferentiableAt (by simp)
  have incU : MDifferentiableAt I I (Subtype.val : U → W) (f x) :=
    (contMDiff_subtype_val (I := I) (U := U) (n := ∞)).mdifferentiableAt (by simp)
  have incW : MDifferentiableAt I I (Subtype.val : W → M) (f x).val :=
    (contMDiff_subtype_val (I := I) (U := W) (n := ∞)).mdifferentiableAt (by simp)
  have inc := incW.comp (f x) incU
  have dinc : mfderiv I I ((Subtype.val : W → M) ∘ (Subtype.val : U → W)) (f x) =
      ContinuousLinearMap.id ℝ E := by
    rw [mfderiv_comp _ incW incU, mfderiv_subtype_val, mfderiv_subtype_val]
    rfl
  have chain := mfderiv_comp x inc df
  rw [dinc] at chain
  have chain' : mfderiv 𝓘(ℝ, V) I (fun y => (f y).val.val) x =
      mfderiv 𝓘(ℝ, V) I f x := by
    convert chain using 1
    all_goals rfl
  have agree : (fun y => (f y).val.val) =ᶠ[𝓝 x] raw := by
    filter_upwards [openO.mem_nhds hxO] with y hy
    exact same y hy
  have draw := agree.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := I)
  have draw' : mfderiv 𝓘(ℝ, V) I (fun y => (f y).val.val) x =
      mfderiv 𝓘(ℝ, V) I raw x := by
    convert draw using 1
    all_goals rfl
  have equal : mfderiv 𝓘(ℝ, V) I f x = mfderiv 𝓘(ℝ, V) I raw x :=
    chain'.symm.trans draw'
  change Real.sqrt (g.inner (f x).val.val
    (mfderiv 𝓘(ℝ, V) I f x v) (mfderiv 𝓘(ℝ, V) I f x v)) ≤ _
  rw [equal, same x hxO]
  exact bound x hx v
end RicciFlow.VolumeDichotomy
