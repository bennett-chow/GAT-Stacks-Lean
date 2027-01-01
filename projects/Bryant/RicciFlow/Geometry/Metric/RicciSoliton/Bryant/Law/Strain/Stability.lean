/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Strain.HarmonicDerivative
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Strain.Linearity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.LawInputs

/-! # Law's homogeneous Lichnerowicz equation for the Lie strain

The result is the local intertwining identity used in Michael B. Law, *On steady and
expanding Ricci solitons with asymptotic symmetries*, arXiv:2505.20576v4, Theorem 3.2,
following §4 of Simon Brendle's *Rotational symmetry of self-similar solutions to
the Ricci flow* (Invent. Math. 194, 2013). The proof applies on
any boundaryless steady soliton of positive dimension and uses neither completeness
nor a curvature inequality.
-/

noncomputable section
open Bundle Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle

namespace BryantBlueprint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.PDE.RicciFlow.Pullback
open DifferentialGeometry.TensorLieDeriv DifferentialGeometry.Integral.DivergenceTheorem
local notation "Vec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯
local notation "Field" => Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞

open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Geometry.Curvature.CovariantDerivative

omit [I.Boundaryless] in
theorem metricNabla0S_domDomCongr {s t : ℕ} (g : SmoothRiemannianMetric I M)
    (e : Fin s ≃ Fin t) (A : Field s) :
    metricNabla0S g (Tensor0SField.domDomCongr ∞ e A) =
      Tensor0SField.domDomCongr ∞ (frontExtendEquiv e) (metricNabla0S g A) := by
  apply DFunLike.ext _ _ fun x => ?_
  rw [metricNabla0S_apply, totalNabla0SFun_domDomCongr, Tensor0SField.domDomCongr_apply]
  rfl

omit [I.Boundaryless] in
/-- The weighted rough Laplacian commutes with every permutation of covariant slots. -/
theorem weightedRoughLaplacian_domDomCongr {s t : ℕ} (g : SmoothRiemannianMetric I M)
    (p : C^∞⟮I, M; ℝ⟯) (f : Fin s ≃ Fin t) (A : Field s) (x : M)
    (vs : Fin t → TangentSpace I x) :
    weightedRoughLaplacian0S g p (Tensor0SField.domDomCongr ∞ f A) x vs =
      weightedRoughLaplacian0S g p A x (vs ∘ f) := by
  obtain ⟨e, he⟩ := Tensor0SBundle.exists_orthonormal_basis g x
  rw [weightedRoughLaplacian0S_frame g p _ x e he, weightedRoughLaplacian0S_frame g p _ x e he]
  simp only [metricNabla0S_domDomCongr, Tensor0SField.domDomCongr_apply,
    Tensor0SSpace.domDomCongr_apply]
  have hcons {k l : ℕ} (j : Fin k ≃ Fin l) (a : TangentSpace I x)
      (u : Fin l → TangentSpace I x) :
      Fin.cons a u ∘ frontExtendEquiv j = Fin.cons a (u ∘ j) :=
    funext (cons_apply_frontExtendEquiv j a u)
  apply congrArg₂ (fun a b : ℝ => a - b)
  · apply Finset.sum_congr rfl
    intro i _
    apply congrArg _
    change Fin.cons (e i) (Fin.cons (e i) vs) ∘ frontExtendEquiv (frontExtendEquiv f) =
      Fin.cons (e i) (Fin.cons (e i) (vs ∘ f))
    rw [hcons, hcons]
  · exact congrArg _ (hcons f _ vs)

/-- Transpose both covariant slots. -/
def transposeTwo (A : Field 2) : Field 2 := Tensor0SField.domDomCongr ∞ (Equiv.swap 0 1) A

omit [I.Boundaryless] [T2Space M] in
theorem transposeTwo_apply (A : Field 2) (x : M) (v z : TangentSpace I x) :
    transposeTwo A x (vec2 (I := I) v z) = A x (vec2 (I := I) z v) := by
  rw [transposeTwo, Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

omit [I.Boundaryless] in
/-- Curvature pair symmetry and skew symmetry in both pairs make transposition
preserve the homogeneous stability equation. -/
theorem SteadyStabilityEquation.transpose {g : SmoothRiemannianMetric I M}
    {p : C^∞⟮I, M; ℝ⟯} {A : Field 2} (hA : SteadyStabilityEquation g p A) :
    SteadyStabilityEquation g p (transposeTwo A) := by
  intro x n e he v z
  have hswap : vec2 (I := I) v z ∘ (Equiv.swap 0 1) = vec2 (I := I) z v := by
    funext i
    fin_cases i <;> rfl
  change weightedRoughLaplacian0S g p (Tensor0SField.domDomCongr ∞ (Equiv.swap 0 1) A) x _ = _
  rw [weightedRoughLaplacian_domDomCongr, hswap, hA x e he]
  apply congrArg (fun t : ℝ => -2 * t)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [transposeTwo_apply, metricRm04_swap_pairs g x z (e j) (e i) v,
    metricRm04_swap_both g x (e i) v z (e j)]

/-- Brendle's local strain identity on a steady soliton, with the outward-potential
sign encoded by the chosen weight `p`. Both the field and the tensor are genuine
smooth sections on the same manifold. -/
theorem steadyStabilityEquation_lieDerivMetric [NeZero (Module.finrank ℝ E)]
    {g : SmoothRiemannianMetric I M} {p : C^∞⟮I, M; ℝ⟯} (hs : gradientRicciSoliton g p 0)
    {U : Vec} {h : Field 2} (hU : ∀ x, weightedVectorLaplacian g p U x = 0)
    (hh : ∀ x v w, h x (vec2 (I := I) v w) = lieDerivMetric g U x v w) :
    SteadyStabilityEquation g p h := by
  let A := metricNabla0S g (metricDualOneForm g U)
  have hA : SteadyStabilityEquation g p A := fun x _ e he v w =>
    weightedRoughLaplacian_nabla_dual_of_harmonic hs hU x e he v w
  have heq : h = A + transposeTwo A := by
    apply DFunLike.ext _ _ fun x => tensor0SSpace_ext (I := I) 2 x ?_
    intro vs
    have hvs : vs = vec2 (I := I) (vs 0) (vs 1) := by funext i; fin_cases i <;> rfl
    rw [hvs, hh, lieDerivMetric_eq_symm_metricNabla]
    change _ = (A x + transposeTwo A x) (vec2 (I := I) (vs 0) (vs 1))
    rw [Tensor0SSpace.add_apply, transposeTwo_apply]
  rw [heq]
  simpa only [neg_one_smul, sub_neg_eq_add] using hA.sub_smul hA.transpose (-1)

/-- Discharge the Bryant project's exact Law strain contract. The only geometric input
is the steady gradient soliton equation in its outward-potential convention. -/
theorem lawStrainStability_of_steady {N : Type*} [TopologicalSpace N] [ChartedSpace (Euc 4) N]
    [IsManifold 𝓘(ℝ, Euc 4) ∞ N] [T3Space N] {g : SmoothRiemannianMetric 𝓘(ℝ, Euc 4) N}
    {f : C^∞⟮𝓘(ℝ, Euc 4), N; ℝ⟯} (hs : gradientRicciSoliton g (-f) 0) :
    LawStrainStability g f :=
  fun _ _ hU hh => steadyStabilityEquation_lieDerivMetric hs hU hh

end BryantBlueprint
