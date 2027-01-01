/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameTensorNorm
import RicciFlow.Geometry.Hodge.FrameEndomorphismNorm
import RicciFlow.Analysis.InnerProductSpace.OrderedBilinearComposition

/-! # Sharp norm bound for the actual geometric corrector residual

Scalar residual synthesis and output composition are measured in the original
metric. Both the ordered two-form normalization and the torsion action are
explicit; no analytic estimate on the scalar correctors is assumed.
-/

noncomputable section
open Bundle ContinuousLinearMap
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The scalar residual minus the actual synthesized endomorphism acting on
a bilinear tensor has its sharp ordered coefficient bound. -/
theorem orderedBilinearNorm_frameCorrectorResidual_le
    (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (α : ι → DifferentialForm I M 1) (ρ : ι → DifferentialForm I M 2)
    (x : M) (T : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :
    orderedBilinearNorm (g.inner x) (fun i => X i x)
      (frameTensor X ρ x - (compL ℝ _ _ _ (frameEndomorphism X α x)).comp T) ≤
      Real.sqrt (2 * ∑ a, (normalizedMetric g 2).inner x (ρ a x) (ρ a x)) +
        Real.sqrt (∑ a, (normalizedMetric g 1).inner x (α a x) (α a x)) *
          orderedBilinearNorm (g.inner x) (fun i => X i x) T := by
  let b := hframe.toBasisAt (x := x) (Set.mem_univ x)
  have hb (i : ι) : b i = X i x := IsLocalFrameOn.toBasisAt_coe ..
  have hbo : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
    simpa only [hb] using horth x
  have hcomp := orderedBilinearNorm_postcomp_le_of_metric_bound
    (g.inner x) b hbo (frameEndomorphism X α x) T (Real.sqrt_nonneg _)
    (frameEndomorphism_metric_norm_le g X horth α x)
  have hbf : (b : ι → TangentSpace I x) = fun i => X i x := funext hb
  rw [hbf] at hcomp
  have hneg (B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :
      orderedBilinearNorm (g.inner x) (fun i => X i x) (-B) =
        orderedBilinearNorm (g.inner x) (fun i => X i x) B := by
    simp only [orderedBilinearNorm, _root_.neg_apply, map_neg, neg_sq]
  rw [sub_eq_add_neg]
  exact (orderedBilinearNorm_add_le ..).trans (by
    rw [orderedBilinearNorm_frameTensor_eq g X hframe horth, hneg]
    exact add_le_add le_rfl hcomp)

end DifferentialGeometry.Geometry.Hodge.Frame
