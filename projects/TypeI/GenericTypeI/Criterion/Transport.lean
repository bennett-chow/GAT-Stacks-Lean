module

public import GenericTypeI.Criterion.Defs
public import GenericTypeI.Defs.Blackbox4Upgrade
public import DGExt.Geometry.Flow.RicciFlow.Soliton.Bryant.Equivalence
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Transport of metric-comparison witnesses across a model isometry

The extracted limit of the rescaled flows lives on an arbitrary three-manifold `N`, and
Brendle's classification identifies it with the Bryant steady soliton flow on `E3` through an
isometry `Φ : E3 ≃ₘ N`.  This file transports a `MetricComparisonOn` witness across such a
`Φ`, which is the comparison-transport step of the proof of Theorem `thm:criterion`(1)
(`paper/generic-type-i.tex`, lines 389-402).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace GenericTypeI

open Criterion (E3 I3)

open DifferentialGeometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Soliton
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

universe u

/-- A `MetricComparisonOn` witness transports across a model isometry `Φ : E3 ≃ₘ N`:
if `h` is the pullback of `h'` along `Φ`, a comparison of `h'` with `g'` along `φ'` gives a
comparison of `h` with `g'` along the composed map `y ↦ φ' (Φ y)`. -/
def MetricComparisonOn.transport_isometry
    {N : Type u} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold I3 ∞ N]
    [T2Space N] [SigmaCompactSpace N]
    {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold I3 ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {h : ℝ → SmoothRiemannianMetric I3 E3}
    {h' : ℝ → SmoothRiemannianMetric I3 N}
    {g' : ℝ → SmoothRiemannianMetric I3 M}
    {φ' : PartialDiffeomorph I3 I3 N M ∞}
    {K : Set E3} {K' : Set N} {times : Set ℝ} {k : ℕ} {η : ℝ}
    (Φ : E3 ≃ₘ⟮I3, I3⟯ N)
    (hh : ∀ s : ℝ, Diffeomorph.pullbackMetric (h' s) Φ = h s)
    (hK_map : MapsTo (Φ : E3 → N) K K')
    (hK_src : K' ⊆ φ'.source)
    (C : MetricComparisonOn h' g' (φ' : N → M) K' times k η) :
    MetricComparisonOn h g' (fun y => φ' (Φ y)) K times k η := by
  refine
    { pullback := fun s => pullbackTensor02FieldCross Φ (C.pullback s)
      pullback_eq := ?_
      jet := fun b s => pullbackTensor02FieldCross Φ (C.jet b s)
      jet_zero := ?_
      jet_succ := ?_
      equivalence := ?_
      close := ?_ }
  · intro s y hy v
    simp only [pullbackTensor02FieldCross_apply, C.pullback_eq s (Φ y) (hK_map hy)]
    have hΦ_diff : MDifferentiableAt I3 I3 (Φ : E3 → N) y :=
      Φ.contMDiff.mdifferentiableAt (by simp)
    have hφ'_diff : MDifferentiableAt I3 I3 (φ' : N → M) (Φ y) :=
      (φ'.contMDiffOn_toFun (Φ y) (hK_src (hK_map hy))).mdifferentiableWithinAt
        (by simp) |>.mdifferentiableAt (φ'.open_source.mem_nhds (hK_src (hK_map hy)))
    have hchain : ∀ q : Fin 2,
        mfderiv I3 I3 (fun y => φ' (Φ y)) y (v q) =
          mfderiv I3 I3 (φ' : N → M) (Φ y) (mfderiv I3 I3 (Φ : E3 → N) y (v q)) :=
      fun q => mfderiv_comp_apply y hφ'_diff hΦ_diff (v q)
    rw [hchain 0, hchain 1]
  · intro s y v
    simp only [pullbackTensor02FieldCross_apply, C.jet_zero s (Φ y)]
    have hinner : (h s).inner y (v 0) (v 1) =
        (h' s).inner (Φ y) (mfderiv I3 I3 (Φ : E3 → N) y (v 0))
          (mfderiv I3 I3 (Φ : E3 → N) y (v 1)) := by
      have hpb := congrArg (fun m : SmoothRiemannianMetric I3 E3 => m.inner y (v 0) (v 1)) (hh s)
      rw [Diffeomorph.pullbackMetric_inner] at hpb
      exact hpb.symm
    rw [hinner]
  · intro b s hs y hy v
    simp only [pullbackTensor02FieldCross_apply]
    rw [C.jet_succ b s hs (Φ y) (hK_map hy)]
  · intro s hs y hy v
    have heq := C.equivalence s hs (Φ y) (hK_map hy)
      (mfderiv I3 I3 (Φ : E3 → N) y v)
    have hinner : (h s).inner y v v =
        (h' s).inner (Φ y) (mfderiv I3 I3 (Φ : E3 → N) y v)
          (mfderiv I3 I3 (Φ : E3 → N) y v) := by
      have hpb := congrArg (fun m : SmoothRiemannianMetric I3 E3 => m.inner y v v) (hh s)
      rw [Diffeomorph.pullbackMetric_inner] at hpb
      exact hpb.symm
    simp only [pullbackTensor02FieldCross_apply]
    rw [hinner]
    exact heq
  · intro a b hab s hs y hy
    have hhs : h s = Diffeomorph.pullbackMetricCross (h' s) Φ := by
      rw [Diffeomorph.pullbackMetricCross_eq_pullbackMetric, hh s]
    rw [hhs, tensor02CovDerivNormWith_pullbackTensor02FieldCross]
    exact C.close a b hab s hs (Φ y) (hK_map hy)


/-- The coercion of `Φ.toPartialDiffeomorph` is `Φ` itself. -/
theorem diffeo_toPartialDiffeomorph_apply_general
    {N : Type u} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold I3 ∞ N]
    (Φ : E3 ≃ₘ⟮I3, I3⟯ N) (y : E3) :
    (Φ.toPartialDiffeomorph : E3 → N) y = Φ y := by
  simp [Diffeomorph.toPartialDiffeomorph]

end GenericTypeI
