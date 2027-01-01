/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCharacteristicRadiusPhase
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import DifferentialGeometry.Geometry.Metric.Basic

/-! # Local radius phases under the prescribed partial isometry -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E H M F K N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [TopologicalSpace N] [ChartedSpace K N]

private theorem inverse_derivative_in_target
    (Φ : PartialDiffeomorph I J M N ∞) (x : N) (hx : x ∈ Φ.target)
    (v : TangentSpace J x) :
    mfderiv I J Φ (Φ.symm x) (mfderiv J I Φ.symm x v) = v := by
  have inverse : (fun y : N => Φ (Φ.symm y)) =ᶠ[𝓝 x] (fun y => y) :=
    Filter.eventuallyEq_of_mem (Φ.open_target.mem_nhds hx) (fun y hy => Φ.right_inv' hy)
  have forward : MDifferentiableAt I J Φ (Φ.symm x) :=
    (Φ.contMDiffOn_toFun.contMDiffAt
      (Φ.open_source.mem_nhds (Φ.map_target' hx))).mdifferentiableAt (by simp)
  have backward : MDifferentiableAt J I Φ.symm x :=
    (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hx)).mdifferentiableAt (by simp)
  have equal := congrArg (fun D => D v) (inverse.mfderiv_eq (I := J) (I' := J))
  change mfderiv J J (Φ ∘ Φ.symm) x v = mfderiv J J id x v at equal
  rw [mfderiv_comp x forward backward] at equal
  change mfderiv I J Φ (Φ.symm x) (mfderiv J I Φ.symm x v) =
    mfderiv J J id x v at equal
  rw [mfderiv_id] at equal
  change mfderiv I J Φ (Φ.symm x) (mfderiv J I Φ.symm x v) = v at equal
  exact equal

variable [IsManifold I ∞ M] [IsManifold J ∞ N]

/-- A genuine partial isometry transfers local smooth phase approximations
without changing the metric budget, radius, neighborhood/tolerance order or
physical point. The inverse is the given partial inverse throughout. -/
theorem local_radius_phase_approximation_of_partial_isometry
    (Φ : PartialDiffeomorph I J M N ∞)
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric J N)
    (nativeRadius : M → ℝ≥0∞) (R : N → ℝ≥0∞) (r L : ℝ)
    (pull : ∀ p ∈ Φ.source, ∀ v : TangentSpace I p,
      G.inner (Φ p) (mfderiv I J Φ p v) (mfderiv I J Φ p v) = g.inner p v v)
    (same : ∀ p ∈ Φ.source, R (Φ p) = nativeRadius p)
    (localPhase : ∀ p ∈ Φ.source, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∀ δ : ℝ, 0 < δ → ∃ u : M → ℝ,
        ContMDiffOn I 𝓘(ℝ) ∞ u U ∧
        (∀ y ∈ U, |u y - characteristicRadiusPhase r (nativeRadius y)| ≤ δ) ∧
        ∀ y ∈ U, ∀ v : TangentSpace I y,
          |mvfderiv I u y v| ≤ L*Real.sqrt (g.inner y v v))
    {x : N} (hx : x ∈ Φ.target) :
    ∃ V : Set N, IsOpen V ∧ x ∈ V ∧
      ∀ δ : ℝ, 0 < δ → ∃ u : N → ℝ,
        ContMDiffOn J 𝓘(ℝ) ∞ u V ∧
        (∀ y ∈ V, |u y - characteristicRadiusPhase r (R y)| ≤ δ) ∧
        ∀ y ∈ V, ∀ v : TangentSpace J y,
          |mvfderiv J u y v| ≤ L*Real.sqrt (G.inner y v v) := by
  obtain ⟨U,openU,member,phase⟩ := localPhase (Φ.symm x) (Φ.map_target' hx)
  let V := Φ.target ∩ Φ.symm ⁻¹' U
  have openV : IsOpen V :=
    Φ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage Φ.open_target openU
  refine ⟨V,openV,⟨hx,member⟩,?_⟩
  intro δ positive
  obtain ⟨u,smooth,error,bound⟩ := phase δ positive
  refine ⟨u ∘ Φ.symm,
    smooth.comp (Φ.contMDiffOn_invFun.mono inter_subset_left) (fun y hy => hy.2),?_,?_⟩
  · intro y hy
    have equal := same (Φ.symm y) (Φ.map_target' hy.1)
    have right : Φ (Φ.symm y) = y := Φ.right_inv' hy.1
    rw [right] at equal
    simpa only [Function.comp_apply,equal.symm] using error (Φ.symm y) hy.2
  · intro y hy v
    have backward : MDifferentiableAt J I Φ.symm y :=
      (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hy.1)).mdifferentiableAt
        (by simp)
    have forward : MDifferentiableAt I 𝓘(ℝ) u (Φ.symm y) :=
      (smooth.contMDiffAt (openU.mem_nhds hy.2)).mdifferentiableAt (by simp)
    rw [_root_.mvfderiv_comp_apply (I := I) (I' := J)
      (f := Φ.symm) (g := u) y forward backward v]
    have estimate := bound (Φ.symm y) hy.2 (mfderiv J I Φ.symm y v)
    have inner : g.inner (Φ.symm y)
        (mfderiv J I Φ.symm y v) (mfderiv J I Φ.symm y v) = G.inner y v v := by
      have h := pull (Φ.symm y) (Φ.map_target' hy.1) (mfderiv J I Φ.symm y v)
      simp only [inverse_derivative_in_target Φ y hy.1 v] at h
      exact h.symm.trans (congrArg (fun z => G.inner z v v) (Φ.right_inv' hy.1))
    rw [inner] at estimate
    exact estimate
end RicciFlow.VolumeDichotomy
