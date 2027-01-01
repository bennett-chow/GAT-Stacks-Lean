/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonAxialFrame
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Recovering all normalized velocity jets from the metric and scalar height -/
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped ContDiff Topology Manifold
namespace BryantBlueprint.SteadyTranslation
open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Analysis.Calculus.Compactness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 600000 in
-- Elaborate the inverse-operator evaluations on the finite-dimensional dual.
/-- Full spatial jet convergence of inverse-metric gradients using only genuine
metric coefficient and scalar-height convergence. Invertibility is required
at the limit, hence holds eventually on every compact chart subdomain. -/
theorem coordinate_gradient_convergence {U : Set E} (hU : IsOpen U)
    {A : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ} {A₀ : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hA : MapCInfConvergenceOnCompacts U A A₀) (hAc : ∀ n, ContDiffOn ℝ ∞ (A n) U)
    (hA₀ : ContDiffOn ℝ ∞ A₀ U) (hinv : ∀ x ∈ U, (A₀ x).IsInvertible)
    {f : ℕ → E → ℝ} {f₀ : E → ℝ} (hf : MapCInfConvergenceOnCompacts U f f₀)
    (hfc : ∀ n, ContDiffOn ℝ ∞ (f n) U) (hf₀ : ContDiffOn ℝ ∞ f₀ U) :
    MapCInfConvergenceOnCompacts U
      (fun n x => (A n x).inverse (fderiv ℝ (f n) x))
      (fun x => (A₀ x).inverse (fderiv ℝ f₀ x)) := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let P := (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)
  let : ProperSpace P := FiniteDimensional.proper ℝ P
  let V := {q : P | q.1.IsInvertible}
  have hV : IsOpen V := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage continuous_fst
  let read := fun q : P => q.1.inverse q.2
  have hread : ContDiffOn ℝ ∞ read V := by
    intro q hq
    have h := (show q.1.IsInvertible from hq).contDiffAt_map_inverse (n := ∞)
    exact ((h.comp q contDiffAt_fst).clm_apply contDiffAt_snd).contDiffWithinAt
  have hc (n : ℕ) : ContDiffOn ℝ ∞ (fun x => fderiv ℝ (f n) x) U :=
    (hfc n).fderiv_of_isOpen hU le_rfl
  have hc₀ : ContDiffOn ℝ ∞ (fun x => fderiv ℝ f₀ x) U := hf₀.fderiv_of_isOpen hU le_rfl
  have hpair := mapCInfConvergence_prodMk hU hA (hf.fderivOn hU hfc hf₀) hAc hA₀ hc hc₀
  let B := fun n (x : E) => (A n x, fderiv ℝ (f n) x)
  let B₀ := fun x : E => (A₀ x, fderiv ℝ f₀ x)
  have hB : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (B n) U :=
    Eventually.of_forall fun n => (hAc n).prodMk (hc n)
  have hB₀ : ContDiffOn ℝ ∞ B₀ U := hA₀.prodMk hc₀
  have hm : MapsTo B₀ U V := fun x hx => hinv x hx
  exact mapCInfConvergenceOnCompacts_postcomp_of_limit_mapsTo hU hV B B₀ read hpair hB hB₀ hread hm

omit [FiniteDimensional ℝ E] in
/-- In true coordinates for the physical scaled metric and height, raising the
differential of the height gives precisely the inverse-length-scaled physical
gradient. The equalities need only hold at this point. -/
theorem map_coordinate_gradient {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (p : M) (e : E ≃L[ℝ] TangentSpace I p)
    {d : ℝ} (hd : 0 < d) (A : E →L[ℝ] E →L[ℝ] ℝ) (hA : A.IsInvertible)
    (hmet : ∀ v w, A v w = d ^ 2 * g.inner p (e v) (e w))
    (α : E →L[ℝ] ℝ) (hα : ∀ w, α w =
      d * (NormedSpace.fromTangentSpace (f p)) (mfderiv I 𝓘(ℝ) f p (e w))) :
    e (A.inverse α) = d⁻¹ • gradFun g f p := by
  apply e.symm.injective
  rw [e.symm_apply_apply, hA.inverse_apply_eq]
  ext w
  rw [hα, hmet, e.apply_symm_apply, map_smul]
  change d * ((NormedSpace.fromTangentSpace (f p)) (mfderiv I 𝓘(ℝ) f p (e w))) =
    d ^ 2 * (d⁻¹ * g.inner p (gradFun g f p) (e w))
  rw [inner_gradFun]
  let b : ℝ := (NormedSpace.fromTangentSpace (f p)) (mfderiv I 𝓘(ℝ) f p (e w))
  change d * b = d ^ 2 * (d⁻¹ * b)
  field_simp [hd.ne']

end BryantBlueprint.SteadyTranslation
