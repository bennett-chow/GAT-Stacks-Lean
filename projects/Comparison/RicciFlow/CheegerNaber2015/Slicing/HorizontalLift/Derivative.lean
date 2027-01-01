/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.HorizontalLift.Field

/-! Differentiating the cutoff profiles along the actual manifold Gram map. -/

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.HorizontalLift

open Geometry.Operator Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem profile_chain {k : ℕ} (g : SmoothRiemannianMetric I M) (u : Fin k → M → ℝ)
    {U : Set M} (hU : IsOpen U) (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Q : Parameters k → Z}
    (hQ : ContDiff ℝ ∞ Q) {x : M} (hx : x ∈ U) (w : TangentSpace I x) :
    mfderiv I 𝓘(ℝ, Z) (Q ∘ gram g u) x w =
      fderiv ℝ Q (gram g u x) (mfderiv I 𝓘(ℝ, Parameters k) (gram g u) x w) := by
  have hd := ((contMDiffOn_gradientGram g u hU hu).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt
    (by simp)
  exact DFunLike.congr_fun
    (((hQ.differentiable (by simp) _).hasFDerivAt.hasMFDerivAt.comp x hd.hasMFDerivAt).mfderiv) w

/-- Directional derivatives of all lifted scalar coefficients are uniformly
controlled by the metric speed, target length and original Hessian sum. -/
theorem abs_mfderiv_component_le {k : ℕ} (g : SmoothRiemannianMetric I M) (u : Fin k → M → ℝ)
    {U : Set M} (hU : IsOpen U) (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U)
    {θ C : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hC : 0 ≤ C) {x : M} (hx : x ∈ U)
    (hD : ‖fderiv ℝ (coefficient k hθ) (gram g u x)‖ ≤ C)
    (hG : ∀ a, Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ 2)
    (v : Target k) (a : Fin k) (w : TangentSpace I x) :
    |mvfderiv I (component g u hθ v a) x w| ≤
      C * ((4 * hessianSum g u x) * Real.sqrt (g.inner x w w)) * ‖v‖ := by
  let L : (Target k →L[ℝ] Target k) →L[ℝ] ℝ :=
    (EuclideanSpace.proj a : Target k →L[ℝ] ℝ).comp (ContinuousLinearMap.apply ℝ (Target k) v)
  let Q := coefficient k hθ
  let P := gram g u x
  let dP := mfderiv I 𝓘(ℝ, Parameters k) (gram g u) x w
  let B := fderiv ℝ Q P dP
  have hq : ContDiff ℝ ∞ Q := contDiff_coefficient hθ hθ1
  have hcomp : fderiv ℝ (L ∘ Q) P = L.comp (fderiv ℝ Q P) :=
    (L.hasFDerivAt.comp P (hq.differentiable (by simp) P).hasFDerivAt).fderiv
  have he : mfderiv I 𝓘(ℝ, ℝ) (component g u hθ v a) x w = (B v) a := by
    rw [show component g u hθ v a = (L ∘ Q) ∘ gram g u from rfl,
      profile_chain g u hU hu (L.contDiff.comp hq) hx w, hcomp]
    rfl
  have hb : ‖B‖ ≤ C * ((4 * hessianSum g u x) * Real.sqrt (g.inner x w w)) :=
    ((fderiv ℝ Q P).le_opNorm dP).trans
      (mul_le_mul hD (norm_mfderiv_gradientGram_apply_le g u hU hu hx hG w) (norm_nonneg _) hC)
  have he' := congrArg (fun t : ℝ => |t|) he
  apply he'.le.trans
  exact ((PiLp.norm_apply_le (B v) a).trans (B.le_opNorm v)).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

/-- Directional derivative of the inner good-set weight obeys the same
Hessian bound, including throughout its transition annulus. -/
theorem abs_mfderiv_goodWeight_le {k : ℕ} (g : SmoothRiemannianMetric I M) (u : Fin k → M → ℝ)
    {U : Set M} (hU : IsOpen U) (hu : ∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u a) U)
    {θ C : ℝ} (hθ : 0 < θ) (hC : 0 ≤ C) {x : M} (hx : x ∈ U)
    (hD : ‖fderiv ℝ (weight k hθ) (gram g u x)‖ ≤ C)
    (hG : ∀ a, Real.sqrt (g.inner x (gradFun g (u a) x) (gradFun g (u a) x)) ≤ 2)
    (w : TangentSpace I x) :
    |mvfderiv I (goodWeight g u hθ) x w| ≤
      C * ((4 * hessianSum g u x) * Real.sqrt (g.inner x w w)) := by
  let L := fderiv ℝ (weight k hθ) (gram g u x)
  let dP := mfderiv I 𝓘(ℝ, Parameters k) (gram g u) x w
  have hq : ContDiff ℝ ∞ (weight k hθ) := (weight k hθ).contDiff
  have he : mfderiv I 𝓘(ℝ, ℝ) (goodWeight g u hθ) x w = L dP :=
    profile_chain g u hU hu hq hx w
  apply (congrArg (fun t : ℝ => |t|) he).le.trans
  exact (L.le_opNorm dP).trans
    (mul_le_mul hD (norm_mfderiv_gradientGram_apply_le g u hU hu hx hG w) (norm_nonneg _) hC)

end DifferentialGeometry.HorizontalLift
