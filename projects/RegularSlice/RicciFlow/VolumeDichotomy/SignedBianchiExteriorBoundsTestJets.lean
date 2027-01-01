/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiExteriorBoundsNatural
import RicciFlow.VolumeDichotomy.SignedBianchiGaussian
import RicciFlow.VolumeDichotomy.SignedBianchiPrincipalCanonical

/-! # Physical estimates for the same globally glued canonical test -/
noncomputable section
open Bundle Filter Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Lowered covariant first jets agree for vector fields with the same germ.
This is a direct application of the genuine metric connection's locality and
the already proved metric lowering identity. -/
theorem bianchi_lowered_vector_jet_eq_of_germ
    (g : SmoothRiemannianMetric I M)
    (X Y : SmoothTangentField (I := I) (M := M)) (x : M)
    (he : (fun y => X y) =ᶠ[𝓝 x] fun y => Y y) :
    metricNabla0S g (partialEval0SField (metricTensorField g) X) x =
      metricNabla0S g (partialEval0SField (metricTensorField g) Y) x := by
  have hd := (metricCov g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    X.mdifferentiableAt Y.mdifferentiableAt univ_mem he
  ext v
  have hv : v = ![v 0,v 1] := by funext a; fin_cases a <;> rfl
  rw [hv,metricNabla_lowered_field_apply,metricNabla_lowered_field_apply]
  rw [congrArg (fun L => L (v 0)) hd]

/-- The derivative bound holds for a glued global test Z, with constants from
its actual local principal geometry. It is invariant under all patch signs. -/
theorem bianchi_global_test_derivative_bound_of_local_principal
    (g : SmoothRiemannianMetric I M)
    (ν n Z : SmoothTangentField (I := I) (M := M)) (w b α : C^∞⟮I, M; ℝ⟯) (x : M)
    (basis : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (ho : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (hν : basis 0 = ν x) (hn : basis 1 = n x)
    (hZ : (fun y => Z y) =ᶠ[𝓝 x] fun y => bianchiHorizontalTestField g ν n w α y)
    (D W₀ B₀ W₁ B₁ P₁ W₂ : ℝ) (hD : 0 < D) (hW₀ : 0 ≤ W₀) (hB₀ : 0 ≤ B₀)
    (hden : D ≤ w x - b x / 2) (hw : |w x| ≤ W₀) (hb : |b x| ≤ B₀)
    (hdw : Real.sqrt (normGradSqFun g w x) ≤ W₁)
    (hdb : Real.sqrt (normGradSqFun g b x) ≤ B₁)
    (hdP : Real.sqrt (normSq0S g x 3
      (metricNabla0S g (bianchiLowerPlaneTensor g ν n) x)) ≤ P₁)
    (hHess : Real.sqrt (normSq0S g x 2 (metricNabla0S g
      (partialEval0SField (metricTensorField g) (bianchiTopGradient g w)) x)) ≤ W₂)
    (hα : (α : M → ℝ) =ᶠ[𝓝 x] fun y => 8 * w y / (w y - b y / 2)) :
    Real.sqrt (normSq0S g x 2 (metricNabla0S g
      (partialEval0SField (metricTensorField g) Z) x)) ≤
      4 * ((4 * (W₀ * B₁ + B₀ * W₁) / D ^ 2) * W₁ + (8 * W₀ / D) * (P₁ * W₁ + W₂)) := by
  rw [bianchi_lowered_vector_jet_eq_of_germ g Z (bianchiHorizontalTestField g ν n w α) x hZ]
  have hν' : bianchiLowerFirstBasis basis 0 = ν x := by
    simpa only [bianchiLowerFirstBasis_apply,bianchiLowerFirstAmbientCycle_zero] using hν
  have hn' : bianchiLowerFirstBasis basis 3 = n x := by
    simpa only [bianchiLowerFirstBasis_apply,bianchiLowerFirstAmbientCycle_three] using hn
  exact bianchiHorizontalTestField_derivative_bound g ν n w b α x (bianchiLowerFirstBasis basis)
    (bianchiLowerFirstBasis_orthonormal g x basis ho) hν' hn'
    D W₀ B₀ W₁ B₁ P₁ W₂ hD hW₀ hB₀ hden hw hb hdw hdb hdP hHess hα

omit [I.Boundaryless] in
/-- A glued centered tensor has the exact Gaussian cancellation by its local
actual principal representation, not by an assumed divergence equation. -/
theorem bianchi_global_centered_potential_first_of_local
    (g : SmoothRiemannianMetric I M) (f w b : C^∞⟮I, M; ℝ⟯)
    (C : Tensor0SField (I := I) (M := M) ∞ 2)
    (ν n : SmoothTangentField (I := I) (M := M)) (x : M)
    (hC : ∀ᶠ y in 𝓝 x, C y = bianchiCenteredLowerTensor g ν n w b y)
    (hp : 0 < normGradSqFun g f x) (hν : ν x = potentialUnitNormal g f x)
    (hu : g.inner x (ν x) (ν x) = 1) (hh : g.inner x (n x) (ν x) = 0)
    (V : TangentSpace I x) : C x ![gradFun g f x,V] = 0 := by
  rw [hC.self_of_nhds]
  exact bianchiCenteredLowerTensor_potential_first g f ν n w b x hp hν hu hh V

omit [T2Space M] in
/-- The actual global vector test has the local physical value bound. -/
theorem bianchi_global_test_norm_le_of_local
    (g : SmoothRiemannianMetric I M)
    (ν n Z : SmoothTangentField (I := I) (M := M)) (w b α : C^∞⟮I, M; ℝ⟯) (x : M)
    (hν : g.inner x (ν x) (ν x) = 1) (hn : g.inner x (n x) (n x) = 1)
    (hνn : g.inner x (ν x) (n x) = 0)
    (hZ : (fun y => Z y) =ᶠ[𝓝 x] fun y => bianchiHorizontalTestField g ν n w α y)
    (D W : ℝ) (hD : 0 < D) (hW : 0 ≤ W) (hden : D ≤ w x - b x / 2) (hw : |w x| ≤ W)
    (hα : (α : M → ℝ) =ᶠ[𝓝 x] fun y => 8 * w y / (w y - b y / 2)) :
    Real.sqrt (g.inner x (Z x) (Z x)) ≤ (8 * W / D) * Real.sqrt (normGradSqFun g w x) := by
  have he : Z x = bianchiHorizontalTestField g ν n w α x := hZ.self_of_nhds
  rw [he]
  exact bianchiHorizontalTestField_norm_le g ν n w b α x hν hn hνn D W hD hW hden hw hα

/-- The glued centered tensor is bounded by the actual canonical lower gap,
including at a lower tie. -/
theorem bianchi_global_centered_norm_le_of_local_principal
    (g : SmoothRiemannianMetric I M) (w b : C^∞⟮I, M; ℝ⟯)
    (C : Tensor0SField (I := I) (M := M) ∞ 2)
    (ν n : SmoothTangentField (I := I) (M := M)) (x : M)
    (hC : ∀ᶠ y in 𝓝 x, C y = bianchiCenteredLowerTensor g ν n w b y)
    (basis : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (ho : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (hν : basis 0 = ν x) (hn : basis 1 = n x) (μ : Fin 3 → ℝ)
    (hd : pointwiseHorizontalHodgeMatrix g x (fun k => basis k.succ) = Matrix.diagonal μ)
    (hw : w x = μ 0) (hb : b x = μ 1 + μ 2) (horder : μ 1 ≤ μ 2) :
    Real.sqrt (normSq0S g x 2 (C x)) ≤ μ 2 - μ 1 := by
  rw [hC.self_of_nhds]
  have hν' : bianchiLowerFirstBasis basis 0 = ν x := by
    simpa only [bianchiLowerFirstBasis_apply,bianchiLowerFirstAmbientCycle_zero] using hν
  have hn' : bianchiLowerFirstBasis basis 3 = n x := by
    simpa only [bianchiLowerFirstBasis_apply,bianchiLowerFirstAmbientCycle_three] using hn
  have h := bianchi_centered_lower_principal_norm_le_gap g ν n w b x
    (bianchiLowerFirstBasis basis) (bianchiLowerFirstBasis_orthonormal g x basis ho)
    hν' hn' (fun j => μ (bianchiLowerFirstCycle j))
    (bianchiLowerFirstBasis_hodge_diagonal g ν x basis ho hν μ hd)
    (by simpa using hw) (by simpa using hb) (by simpa using horder)
  simpa only [bianchiLowerFirstCycle_zero,bianchiLowerFirstCycle_one] using h

/-- The norm-defined global gap agrees with the actual lower eigenvalue gap
on every local canonical principal patch, including repeated lower eigenvalues. -/
theorem bianchi_global_centered_gap_eq_of_local_principal
    (g : SmoothRiemannianMetric I M) (w b : C^∞⟮I, M; ℝ⟯)
    (C : Tensor0SField (I := I) (M := M) ∞ 2)
    (ν n : SmoothTangentField (I := I) (M := M)) (x : M)
    (hC : ∀ᶠ y in 𝓝 x, C y = bianchiCenteredLowerTensor g ν n w b y)
    (basis : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (ho : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (hν : basis 0 = ν x) (hn : basis 1 = n x) (μ : Fin 3 → ℝ)
    (hd : pointwiseHorizontalHodgeMatrix g x (fun k => basis k.succ) = Matrix.diagonal μ)
    (hw : w x = μ 0) (hb : b x = μ 1 + μ 2) (horder : μ 1 ≤ μ 2) :
    Real.sqrt (2 * normSq0S g x 2 (C x)) = μ 2 - μ 1 := by
  rw [hC.self_of_nhds]
  have hν' : bianchiLowerFirstBasis basis 0 = ν x := by
    simpa only [bianchiLowerFirstBasis_apply,bianchiLowerFirstAmbientCycle_zero] using hν
  have hn' : bianchiLowerFirstBasis basis 3 = n x := by
    simpa only [bianchiLowerFirstBasis_apply,bianchiLowerFirstAmbientCycle_three] using hn
  have h := bianchi_centered_lower_principal_gap g ν n w b x
    (bianchiLowerFirstBasis basis) (bianchiLowerFirstBasis_orthonormal g x basis ho)
    hν' hn' (fun j => μ (bianchiLowerFirstCycle j))
    (bianchiLowerFirstBasis_hodge_diagonal g ν x basis ho hν μ hd)
    (by simpa using hw) (by simpa using hb) (by simpa using horder)
  exact h

end RicciFlow.VolumeDichotomy
