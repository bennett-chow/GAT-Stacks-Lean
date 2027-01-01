import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import DifferentialGeometry.Topology.Manifold.ChartDifferential
import IndexTheory.Geometry.AngularNumeratorOne
import IndexTheory.Geometry.UnitSphereConnectionCoordinates
import IndexTheory.Geometry.VolumeCurvatureDerivative
import IndexTheory.Connection.CovariantTensorCoordinates

/-! # Exterior derivative of the second angular numerator

The smooth Levi–Civita volume is parallel, curvature obeys second Bianchi,
and the tautological derivative has curvature equal to the pullback curvature.
These canonical identities yield the derivative on the actual metric unit tangent bundle.
-/

noncomputable section

open scoped BigOperators

namespace IndexTheory.AngularForm

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem tensor_sub_second
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) (u a b c d : E) :
    A ![u,a-b,c,d] = A ![u,a,c,d] - A ![u,b,c,d] := by
  have hu (w : E) : Function.update ![u,0,c,d] (1 : Fin 4) w = ![u,w,c,d] := by
    funext k
    fin_cases k <;> rfl
  simpa only [hu] using A.map_update_sub ![u,0,c,d] (1 : Fin 4) a b

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
private theorem cyclic_tensor_derivative_algebra
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (N : V → ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (u : E) (η f : V → E) (D P : V → V → E)
    (hfirst : ∀ a b c d, A ![b,a,c,d] = -A ![a,b,c,d])
    (hlast : ∀ a b c d, A ![a,b,d,c] = -A ![a,b,c,d])
    (hNlast : ∀ U a b c d, N U ![a,b,d,c] = -N U ![a,b,c,d])
    (hP : ∀ U W, P U W = P W U)
    (hBianchi : ∀ v U W Z, N U ![u,v,f W,f Z] +
      N W ![u,v,f Z,f U] + N Z ![u,v,f U,f W] = 0)
    (X Y Z T : V) :
    let Q := fun U W Y Z => N U ![u,η W,f Y,f Z] + A ![η U,η W,f Y,f Z] +
      A ![u,D U W,f Y,f Z] + A ![u,η W,P U Y,f Z] + A ![u,η W,f Y,P U Z]
    let K := fun U W => D U W - D W U
    (Q X Y Z T + Q X Z T Y + Q X T Y Z) -
      (Q Y X Z T + Q Y Z T X + Q Y T X Z) +
      (Q Z X Y T + Q Z Y T X + Q Z T X Y) -
      (Q T X Y Z + Q T Y Z X + Q T Z X Y) =
      2 * (A ![η X,η Y,f Z,f T] - A ![η X,η Z,f Y,f T] +
        A ![η X,η T,f Y,f Z] + A ![η Y,η Z,f X,f T] -
        A ![η Y,η T,f X,f Z] + A ![η Z,η T,f X,f Y]) +
      A ![u,K X Y,f Z,f T] - A ![u,K X Z,f Y,f T] +
      A ![u,K X T,f Y,f Z] + A ![u,K Y Z,f X,f T] -
      A ![u,K Y T,f X,f Z] + A ![u,K Z T,f X,f Y] := by
  intro Q K
  dsimp only [Q, K]
  simp_rw [tensor_sub_second]
  simp only [hP Y X]
  simp only [hP Z X]
  simp only [hP Z Y]
  simp only [hP T X]
  simp only [hP T Y]
  simp only [hP T Z]
  rw [hlast u (η Y) (f T) (P X Z)]
  rw [hNlast X u (η Z) (f Y) (f T)]
  rw [hlast (η X) (η Z) (f Y) (f T)]
  rw [hlast u (D X Z) (f Y) (f T)]
  rw [hlast u (η Z) (f Y) (P X T)]
  rw [hlast u (η T) (f Z) (P X Y)]
  rw [hfirst (η X) (η Y) (f Z) (f T)]
  rw [hlast u (η X) (f T) (P Y Z)]
  rw [hNlast Y u (η Z) (f X) (f T)]
  rw [hlast (η Y) (η Z) (f X) (f T)]
  rw [hlast u (D Y Z) (f X) (f T)]
  rw [hlast u (η Z) (f X) (P Y T)]
  rw [hfirst (η X) (η Z) (f Y) (f T)]
  rw [hNlast Z u (η Y) (f X) (f T)]
  rw [hfirst (η Y) (η Z) (f T) (f X)]
  rw [hlast u (D Z Y) (f X) (f T)]
  rw [hlast u (η Y) (f X) (P Z T)]
  rw [hlast u (η T) (f Y) (P X Z)]
  rw [hfirst (η X) (η T) (f Y) (f Z)]
  rw [hlast u (η X) (f Z) (P Y T)]
  rw [hNlast T u (η Y) (f X) (f Z)]
  rw [hfirst (η Y) (η T) (f Z) (f X)]
  rw [hlast (η Y) (η T) (f X) (f Z)]
  rw [hlast u (D T Y) (f X) (f Z)]
  rw [hfirst (η Z) (η T) (f X) (f Y)]
  rw [hlast (η Y) (η Z) (f X) (f T)]
  have hX := hBianchi (η X) Y Z T
  rw [hNlast Z u (η X) (f Y) (f T)] at hX
  have hY := hBianchi (η Y) X Z T
  rw [hNlast Z u (η Y) (f X) (f T)] at hY
  have hZ := hBianchi (η Z) X Y T
  rw [hNlast Y u (η Z) (f X) (f T)] at hZ
  have hT := hBianchi (η T) X Y Z
  rw [hNlast Y u (η T) (f X) (f Z)] at hT
  linear_combination -hX + hY - hZ + hT

end IndexTheory.AngularForm

noncomputable section

open scoped BigOperators

namespace IndexTheory.AngularForm

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem fderiv_covariant_multilinear_apply {n : ℕ}
    {A : V → ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ}
    {W : Fin n → V → E} {x : V}
    (hA : DifferentiableAt ℝ A x) (hW : ∀ i, DifferentiableAt ℝ (W i) x)
    (X : V) (C : E →L[ℝ] E)
    (N : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ)
    (hcov : ∀ v, fderiv ℝ A x X v = N v + ∑ i, A x (Function.update v i (C (v i)))) :
    fderiv ℝ (fun y => A y (fun i => W i y)) x X =
      N (fun i => W i x) + ∑ i, A x (Function.update (fun j => W j x) i
        (fderiv ℝ (W i) x X + C (W i x))) := by
  have hd := congrArg (fun L : V →L[ℝ] ℝ => L X)
    (hA.hasFDerivAt.continuousMultilinearMap_apply (fun i => (hW i).hasFDerivAt)).fderiv
  have hd' : fderiv ℝ (fun y => A y (fun i => W i y)) x X =
      fderiv ℝ A x X (fun i => W i x) +
        ∑ i, A x (Function.update (fun j => W j x) i (fderiv ℝ (W i) x X)) := by
    simpa using hd
  rw [hd', hcov, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [(A x).map_update_add]
  ring

private theorem cyclic_tensor_directional_derivative
    {A : V → ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ}
    {s : V → E} {η f : V → V →L[ℝ] E} {x : V}
    (hA : DifferentiableAt ℝ A x) (hs : DifferentiableAt ℝ s x)
    (hη : DifferentiableAt ℝ η x) (hf : DifferentiableAt ℝ f x)
    (C : V →L[ℝ] E →L[ℝ] E)
    (N : V → ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (hcov : ∀ X v, fderiv ℝ A x X v = N X v +
      ∑ i, A x (Function.update v i (C X (v i))))
    (hsCov : ∀ X, η x X = fderiv ℝ s x X + C X (s x)) (X Y Z T : V) :
    let D := fun U W => fderiv ℝ (fun y => η y W) x U + C U (η x W)
    let P := fun U W => fderiv ℝ (fun y => f y W) x U + C U (f x W)
    fderiv ℝ (fun y => A y ![s y,η y Y,f y Z,f y T]) x X =
      N X ![s x,η x Y,f x Z,f x T] + A x ![η x X,η x Y,f x Z,f x T] +
      A x ![s x,D X Y,f x Z,f x T] +
      A x ![s x,η x Y,P X Z,f x T] + A x ![s x,η x Y,f x Z,P X T] := by
  intro D P
  let W : Fin 4 → V → E := ![s, fun y => η y Y, fun y => f y Z, fun y => f y T]
  have hW : ∀ i, DifferentiableAt ℝ (W i) x := by
    intro i
    fin_cases i
    · exact hs
    · exact hη.clm_apply (differentiableAt_const Y)
    · exact hf.clm_apply (differentiableAt_const Z)
    · exact hf.clm_apply (differentiableAt_const T)
  have h := fderiv_covariant_multilinear_apply hA hW X (C X) (N X) (hcov X)
  have hWeval (y : V) : (fun i => W i y) = ![s y,η y Y,f y Z,f y T] := by
    funext i
    fin_cases i <;> rfl
  simp only [hWeval, Fin.sum_univ_four] at h
  have hupdate0 : Function.update ![s x,η x Y,f x Z,f x T] (0 : Fin 4)
      (fderiv ℝ (W 0) x X + C X (W 0 x)) = ![η x X,η x Y,f x Z,f x T] := by
    rw [hsCov X]
    funext i
    fin_cases i <;> rfl
  have hupdate1 : Function.update ![s x,η x Y,f x Z,f x T] (1 : Fin 4)
      (fderiv ℝ (W 1) x X + C X (W 1 x)) = ![s x,D X Y,f x Z,f x T] := by
    funext i
    fin_cases i <;> rfl
  have hupdate2 : Function.update ![s x,η x Y,f x Z,f x T] (2 : Fin 4)
      (fderiv ℝ (W 2) x X + C X (W 2 x)) = ![s x,η x Y,P X Z,f x T] := by
    funext i
    fin_cases i <;> rfl
  have hupdate3 : Function.update ![s x,η x Y,f x Z,f x T] (3 : Fin 4)
      (fderiv ℝ (W 3) x X + C X (W 3 x)) = ![s x,η x Y,f x Z,P X T] := by
    funext i
    fin_cases i <;> rfl
  rw [hupdate0,hupdate1,hupdate2,hupdate3] at h
  exact h.trans (by ring)

private theorem extDeriv_three_apply
    {B : V → V [⋀^Fin 3]→L[ℝ] ℝ} {x : V}
    (hB : DifferentiableAt ℝ B x) (X Y Z T : V) :
    extDeriv B x ![X,Y,Z,T] =
      fderiv ℝ (fun y => B y ![Y,Z,T]) x X -
      fderiv ℝ (fun y => B y ![X,Z,T]) x Y +
      fderiv ℝ (fun y => B y ![X,Y,T]) x Z -
      fderiv ℝ (fun y => B y ![X,Y,Z]) x T := by
  rw [extDeriv_apply hB]
  change (∑ i : Fin 4, (-1 : ℤ)^i.val •
    fderiv ℝ (fun y => B y (i.removeNth ![X,Y,Z,T])) x (![X,Y,Z,T] i)) = _
  rw [Fin.sum_univ_four]
  have h0 : (0 : Fin 4).removeNth ![X,Y,Z,T] = ![Y,Z,T] := by funext i; fin_cases i <;> rfl
  have h1 : (1 : Fin 4).removeNth ![X,Y,Z,T] = ![X,Z,T] := by funext i; fin_cases i <;> rfl
  have h2 : (2 : Fin 4).removeNth ![X,Y,Z,T] = ![X,Y,T] := by funext i; fin_cases i <;> rfl
  have h3 : (3 : Fin 4).removeNth ![X,Y,Z,T] = ![X,Y,Z] := by funext i; fin_cases i <;> rfl
  rw [h0,h1,h2,h3]
  norm_num
  ring

private theorem extDeriv_cyclic_tensor
    {A : V → ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ}
    {s : V → E} {η f : V → V →L[ℝ] E}
    {B : V → V [⋀^Fin 3]→L[ℝ] ℝ} {x : V}
    (hA : DifferentiableAt ℝ A x) (hs : DifferentiableAt ℝ s x)
    (hη : DifferentiableAt ℝ η x) (hf : DifferentiableAt ℝ f x)
    (hB : DifferentiableAt ℝ B x)
    (hBeval : ∀ U W Z, (fun y => B y ![U,W,Z]) =ᶠ[nhds x]
      (fun y => A y ![s y,η y U,f y W,f y Z] +
        A y ![s y,η y W,f y Z,f y U] + A y ![s y,η y Z,f y U,f y W]))
    (C : V →L[ℝ] E →L[ℝ] E)
    (N : V → ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
    (hcov : ∀ X v, fderiv ℝ A x X v = N X v +
      ∑ i, A x (Function.update v i (C X (v i))))
    (hsCov : ∀ X, η x X = fderiv ℝ s x X + C X (s x))
    (hfirst : ∀ a b c d, A x ![b,a,c,d] = -A x ![a,b,c,d])
    (hlast : ∀ a b c d, A x ![a,b,d,c] = -A x ![a,b,c,d])
    (hNlast : ∀ U a b c d, N U ![a,b,d,c] = -N U ![a,b,c,d])
    (hP : ∀ U W, fderiv ℝ (fun y => f y W) x U + C U (f x W) =
      fderiv ℝ (fun y => f y U) x W + C W (f x U))
    (hBianchi : ∀ v U W Z, N U ![s x,v,f x W,f x Z] +
      N W ![s x,v,f x Z,f x U] + N Z ![s x,v,f x U,f x W] = 0)
    (X Y Z T : V) :
    let D := fun U W => fderiv ℝ (fun y => η y W) x U + C U (η x W)
    let K := fun U W => D U W - D W U
    extDeriv B x ![X,Y,Z,T] =
      2 * (A x ![η x X,η x Y,f x Z,f x T] - A x ![η x X,η x Z,f x Y,f x T] +
        A x ![η x X,η x T,f x Y,f x Z] + A x ![η x Y,η x Z,f x X,f x T] -
        A x ![η x Y,η x T,f x X,f x Z] + A x ![η x Z,η x T,f x X,f x Y]) +
      A x ![s x,K X Y,f x Z,f x T] - A x ![s x,K X Z,f x Y,f x T] +
      A x ![s x,K X T,f x Y,f x Z] + A x ![s x,K Y Z,f x X,f x T] -
      A x ![s x,K Y T,f x X,f x Z] + A x ![s x,K Z T,f x X,f x Y] := by
  intro D K
  let Q := fun U W Z => fun y => A y ![s y,η y U,f y W,f y Z]
  have hQ (U W Z : V) : DifferentiableAt ℝ (Q U W Z) x := by
    let W' : Fin 4 → V → E := ![s, fun y => η y U, fun y => f y W, fun y => f y Z]
    have hW' : ∀ i, DifferentiableAt ℝ (W' i) x := by
      intro i
      fin_cases i
      · exact hs
      · exact hη.clm_apply (differentiableAt_const U)
      · exact hf.clm_apply (differentiableAt_const W)
      · exact hf.clm_apply (differentiableAt_const Z)
    have hh := (hA.hasFDerivAt.continuousMultilinearMap_apply
      (fun i => (hW' i).hasFDerivAt)).differentiableAt
    have he : (fun y => A y (fun i => W' i y)) = Q U W Z := by
      funext y
      congr 1
      funext i
      fin_cases i <;> rfl
    rwa [he] at hh
  have hBD (U W Z R : V) : fderiv ℝ (fun y => B y ![U,W,Z]) x R =
      fderiv ℝ (Q U W Z) x R + fderiv ℝ (Q W Z U) x R + fderiv ℝ (Q Z U W) x R := by
    rw [(hBeval U W Z).fderiv_eq]
    change fderiv ℝ (Q U W Z + Q W Z U + Q Z U W) x R = _
    rw [fderiv_add ((hQ U W Z).add (hQ W Z U)) (hQ Z U W),
      fderiv_add (hQ U W Z) (hQ W Z U)]
    rfl
  rw [extDeriv_three_apply hB, hBD, hBD, hBD, hBD]
  dsimp only [Q]
  simp_rw [cyclic_tensor_directional_derivative hA hs hη hf C N hcov hsCov]
  have h := cyclic_tensor_derivative_algebra (A x) N (s x) (η x) (f x) D
    (fun U W => fderiv ℝ (fun y => f y W) x U + C U (f x W))
    hfirst hlast hNlast hP hBianchi X Y Z T
  exact h.trans (by ring)

end IndexTheory.AngularForm

noncomputable section

open Bundle Manifold Module Set Filter DifferentialGeometry
open DifferentialGeometry.MetricUnitTangent DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.TensorLieDeriv DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology BigOperators

namespace IndexTheory.AngularForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

local notation "SModel" => 𝓘(ℝ, Fin (finrank ℝ (E × E) - finrank ℝ ℝ) → ℝ)
local notation "SFiber" => (Fin (finrank ℝ (E × E) - finrank ℝ ℝ) → ℝ)

private local instance : NormedAddCommGroup (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E)
private local instance : NormedSpace ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E)
private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E)
private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E)

private local instance : NormedAddCommGroup (SFiber →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := SFiber) (F := E)
private local instance : NormedSpace ℝ (SFiber →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := SFiber) (F := E)
private local instance : NormedAddCommGroup (E →L[ℝ] SFiber →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := SFiber →L[ℝ] E)
private local instance : NormedSpace ℝ (E →L[ℝ] SFiber →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := SFiber →L[ℝ] E)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
private theorem tangentConstInChart_center (x : M) (X : E) :
    tangentConstInChart (I := I) x X x = X := by
  have h := tangentConstInChart_self_continuousLinearMapAt (I := I) x (X : TangentSpace I x)
  change tangentConstInChart (I := I) x (trivToE (I := I) x x X) x = X at h
  have he : trivToE (I := I) x x X = X :=
    (trivToE_self_apply (I := I) x X).trans ((centeredChartTangentEquiv_apply x X).trans
      (tangentSpaceModelContinuousLinearEquiv_apply x X))
  rw [he] at h
  exact h

omit [I.Boundaryless] [T2Space M] in
private theorem tensor_coefficients_center {n : ℕ}
    (T : Tensor0SField (I := I) (M := M) (n := ∞) n) (x : M) (v : Fin n → E) :
    tensor0SModelInChart n x (fun y => T y) (extChartAt I x x) v = T x v := by
  rw [tensor0SModelInChart_center_eq_tensor0SModelAt, tensor0SModelAt_apply]
  change T x (fun i => tangentConstInChart (I := I) x (v i) x) = T x v
  simp only [tangentConstInChart_center]

private theorem sphere_tensorCoefficients_covariant
    (g : SmoothRiemannianMetric I M)
    (T : Tensor0SField (I := I) (M := M) (n := ∞) 4) (p : MetricUnitTangent g) :
    let F := projectionChart g p
    let z := extChartAt SModel p p
    let A := tensor0SModelInChart 4 (base p) (fun y => T y) ∘ F
    let C := pullbackConnectionForm (leviCivitaConnectionFormInChart g (base p)) F
    let N := fun U => (totalNabla0SFun 4 (LeviCivita g) T (base p)).curryLeft (fderiv ℝ F z U)
    DifferentiableAt ℝ A z ∧ ∀ U v,
      fderiv ℝ A z U v = N U v + ∑ i, A z (Function.update v i (C z U (v i))) := by
  intro F z A C N
  have hFz : F z = extChartAt I (base p) (base p) := by
    change extChartAt I (base p) (base ((extChartAt SModel p).symm (extChartAt SModel p p))) = _
    rw [(extChartAt SModel p).left_inv (mem_extChartAt_source p)]
  have hF := (contDiffAt_projectionChart_and_tautologicalSectionChart g p).1.differentiableAt (by simp)
  let A0 := tensor0SModelInChart 4 (base p) (fun y => T y)
  have hA0 : DifferentiableAt ℝ A0 (F z) := by
    rw [hFz]
    have h := tensor0SModelInChart_differentiableWithinAt_center_of_contMDiffAt
      (fun y => T y) (base p) T.contMDiff.contMDiffAt
    simpa only [ModelWithCorners.range_eq_univ, differentiableWithinAt_univ] using h
  refine ⟨hA0.comp z hF, ?_⟩
  intro U v
  have hd := tensor0SModelInChart_fderiv_leviCivita g T (base p) (fderiv ℝ F z U) v
  simp only [tangentConstInChart_center] at hd
  have hC (w : E) : C z U w =
      chartChristoffelContraction g (base p) (fderiv ℝ F z U) w (extChartAt I (base p) (base p)) := by
    change leviCivitaConnectionFormInChart g (base p) (F z) (fderiv ℝ F z U) w = _
    rw [hFz]
    exact leviCivitaConnectionFormInChart_apply g (base p) (mem_extChartAt_target (base p)) _ w
  have hh : fderiv ℝ A z U v = fderiv ℝ A0 (F z) (fderiv ℝ F z U) v := by
    rw [show A = A0 ∘ F from rfl, fderiv_comp z hA0 hF]
    rfl
  rw [hh, hFz, hd]
  change _ + _ = _ + _
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change A0 (extChartAt I (base p) (base p)) _ = A0 (F z) _
  rw [hFz, hC]

private theorem sphere_projection_covariant_symmetric
    (g : SmoothRiemannianMetric I M) (p : MetricUnitTangent g) (U W : SFiber) :
    let F := projectionChart g p
    let z := extChartAt SModel p p
    let C := pullbackConnectionForm (leviCivitaConnectionFormInChart g (base p)) F
    fderiv ℝ (fun y => fderiv ℝ F y W) z U + C z U (fderiv ℝ F z W) =
      fderiv ℝ (fun y => fderiv ℝ F y U) z W + C z W (fderiv ℝ F z U) := by
  intro F z C
  have hF := (contDiffAt_projectionChart_and_tautologicalSectionChart g p).1
  have hd : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF.fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num)
  have hsym := hF.isSymmSndFDerivAt (by simp) U W
  have he (V R : SFiber) : fderiv ℝ (fun y => fderiv ℝ F y V) z R =
      fderiv ℝ (fderiv ℝ F) z R V := by
    exact congrArg (fun L : SFiber →L[ℝ] E => L R)
      (((ContinuousLinearMap.apply ℝ E V).hasFDerivAt.comp z hd.hasFDerivAt).fderiv)
  rw [he W U, he U W]
  rw [hsym]
  congr 1
  have hFz : F z = extChartAt I (base p) (base p) := by
    change extChartAt I (base p) (base ((extChartAt SModel p).symm (extChartAt SModel p p))) = _
    rw [(extChartAt SModel p).left_inv (mem_extChartAt_source p)]
  change leviCivitaConnectionFormInChart g (base p) (F z) (fderiv ℝ F z U) (fderiv ℝ F z W) =
    leviCivitaConnectionFormInChart g (base p) (F z) (fderiv ℝ F z W) (fderiv ℝ F z U)
  rw [hFz, leviCivitaConnectionFormInChart_apply g (base p) (mem_extChartAt_target (base p)),
    leviCivitaConnectionFormInChart_apply g (base p) (mem_extChartAt_target (base p))]
  exact chartChristoffelContraction_symm g (base p) _ _ _

omit [T2Space M] in
private theorem sphere_projectionChart_fderiv
    (g : SmoothRiemannianMetric I M) (p : MetricUnitTangent g) {y : SFiber}
    (hy : y ∈ (extChartAt SModel p).target)
    (hb : base ((extChartAt SModel p).symm y) ∈ (extChartAt I (base p)).source)
    (U : SFiber) :
    fderiv ℝ (projectionChart g p) y U =
      trivToE (I := I) (base p) (base ((extChartAt SModel p).symm y))
        (mfderiv SModel I (projection g) ((extChartAt SModel p).symm y)
          ((trivializationAt SFiber (TangentSpace SModel) p).symmL ℝ
            ((extChartAt SModel p).symm y) U)) := by
  have h := DifferentialGeometry.Topology.Manifold.fderiv_fixed_chart_eq_trivialization_comp_mfderiv
    (projection g) p (base p) ((extChartAt SModel p).symm y)
    ((extChartAt SModel p).map_target hy) hb (projection g).contMDiff.continuous.continuousAt
  rw [(extChartAt SModel p).right_inv hy] at h
  exact congrArg (fun L : SFiber →L[ℝ] E => L U) h

omit [I.Boundaryless] [T2Space M] in
private theorem tensor_coefficients_trivialized {n : ℕ}
    (T : Tensor0SField (I := I) (M := M) (n := ∞) n)
    {a x : M} (hx : x ∈ (extChartAt I a).source) (v : Fin n → TangentSpace I x) :
    tensor0SModelInChart n a (fun y => T y) (extChartAt I a x)
      (fun i => trivToE (I := I) a x (v i)) = T x v := by
  have he : x ∈ (trivializationAt E (TangentSpace I) a).baseSet := by
    simpa only [extChartAt_source, TangentBundle.trivializationAt_baseSet] using hx
  unfold tensor0SModelInChart
  rw [(extChartAt I a).left_inv hx, tensor0SModelAt_apply]
  congr 1
  funext i
  exact (trivializationAt E (TangentSpace I) a).symmL_continuousLinearMapAt he (v i)

private def oneNumeratorCoefficients (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (p : MetricUnitTangent g) (y : SFiber) :
    SFiber [⋀^Fin 3]→L[ℝ] ℝ :=
  (trivializationAt (SFiber [⋀^Fin 3]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin 3) SFiber (TangentSpace SModel)
      ℝ (Bundle.Trivial (MetricUnitTangent g) ℝ)) p
      ⟨(extChartAt SModel p).symm y, oneNumerator g o ((extChartAt SModel p).symm y)⟩).2

private theorem oneNumeratorCoefficients_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (p : MetricUnitTangent g) {y : SFiber}
    (hy : y ∈ (extChartAt SModel p).target)
    (hb : base ((extChartAt SModel p).symm y) ∈ (extChartAt I (base p)).source)
    (U W Z : SFiber) :
    let F := projectionChart g p
    let A := tensor0SModelInChart 4 (base p) (fun x => volumeCurvatureTensor g o x) ∘ F
    let s := tautologicalSectionChart g p
    let η := tautologicalCovariantDerivativeChart g p
    let f := fderiv ℝ F
    oneNumeratorCoefficients g o p y ![U,W,Z] =
      A y ![s y,η y U,f y W,f y Z] + A y ![s y,η y W,f y Z,f y U] +
        A y ![s y,η y Z,f y U,f y W] := by
  intro F A s η f
  let q := (extChartAt SModel p).symm y
  let e := trivializationAt SFiber (TangentSpace SModel) p
  have hq : q ∈ (chartAt SFiber p).source := by
    simpa only [extChartAt_source] using (extChartAt SModel p).map_target hy
  have hη (R : SFiber) : η y R = trivToE (I := I) (base p) (base q)
      (tautologicalCovariantDerivative g q (e.symmL ℝ q R)) := by
    have h := tautologicalCovariantDerivativeChart_apply g p hy R
    have he : e.symmL ℝ q R = mfderiv SModel SModel (extChartAt SModel p).symm y
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm R) := by
      rw [TangentBundle.symmL_trivializationAt hq, ModelWithCorners.range_eq_univ,
        mfderivWithin_univ, (extChartAt SModel p).right_inv hy]
      rfl
    erw [← he] at h
    exact h
  have hf (R : SFiber) : f y R = trivToE (I := I) (base p) (base q)
      (mfderiv SModel I (projection g) q (e.symmL ℝ q R)) :=
    sphere_projectionChart_fderiv g p hy hb R
  have hterm (R S T : SFiber) :
      A y ![s y,η y R,f y S,f y T] =
        volumeCurvatureTensor g o (base q)
          ![vec q,tautologicalCovariantDerivative g q (e.symmL ℝ q R),
            mfderiv SModel I (projection g) q (e.symmL ℝ q S),
            mfderiv SModel I (projection g) q (e.symmL ℝ q T)] := by
    have hv : ![s y,η y R,f y S,f y T] =
        fun i => trivToE (I := I) (base p) (base q)
          (![vec q,tautologicalCovariantDerivative g q (e.symmL ℝ q R),
            mfderiv SModel I (projection g) q (e.symmL ℝ q S),
            mfderiv SModel I (projection g) q (e.symmL ℝ q T)] i) := by
      funext i
      fin_cases i
      · rfl
      · exact hη R
      · exact hf S
      · exact hf T
    rw [hv]
    exact tensor_coefficients_trivialized (volumeCurvatureTensor g o) hb _
  dsimp only [oneNumeratorCoefficients]
  rw [DifferentialGeometry.continuousAlternatingMap_trivializationAt_apply]
  change oneNumerator g o q (fun i => e.symmL ℝ q (![U,W,Z] i)) = _
  have hv : (fun i => e.symmL ℝ q (![U,W,Z] i)) =
      ![e.symmL ℝ q U,e.symmL ℝ q W,e.symmL ℝ q Z] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, oneNumerator_apply, hterm, hterm, hterm]

private theorem oneNumeratorCoefficients_eventually
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (p : MetricUnitTangent g) (U W Z : SFiber) :
    let F := projectionChart g p
    let A := tensor0SModelInChart 4 (base p) (fun x => volumeCurvatureTensor g o x) ∘ F
    let s := tautologicalSectionChart g p
    let η := tautologicalCovariantDerivativeChart g p
    let f := fderiv ℝ F
    (fun y => oneNumeratorCoefficients g o p y ![U,W,Z]) =ᶠ[nhds (extChartAt SModel p p)]
      (fun y => A y ![s y,η y U,f y W,f y Z] + A y ![s y,η y W,f y Z,f y U] +
        A y ![s y,η y Z,f y U,f y W]) := by
  intro F A s η f
  let q := (extChartAt SModel p).symm
  let z := extChartAt SModel p p
  have hq : q z = p := (extChartAt SModel p).left_inv (mem_extChartAt_source p)
  have hc : ContinuousAt q z := continuousAt_extChartAt_symm' (I := SModel) (mem_extChartAt_source p)
  have hb := ((projection g).contMDiff.continuous.continuousAt.comp hc).preimage_mem_nhds
    ((isOpen_extChartAt_source (I := I) (base p)).mem_nhds
      (by change base (q z) ∈ _; rw [hq]; exact mem_extChartAt_source (base p)))
  filter_upwards [(isOpen_extChartAt_target (I := SModel) p).mem_nhds
    (mem_extChartAt_target p), hb] with y hy hby
  exact oneNumeratorCoefficients_apply g o p hy hby U W Z

omit [T2Space M] in
private theorem sphere_inverse_trivialization_center
    (g : SmoothRiemannianMetric I M) (p : MetricUnitTangent g) (U : SFiber) :
    (trivializationAt SFiber (TangentSpace SModel) p).symmL ℝ p U = U := by
  have h := (congrFun ((trivializationAt SFiber (TangentSpace SModel) p).symm_continuousLinearEquivAt_eq
    (R := ℝ) (FiberBundle.mem_baseSet_trivializationAt' p)) U).symm
  exact h.trans (centeredChartTangentEquiv_symm_apply (I := SModel) p U)

private theorem sphere_theta_center
    (g : SmoothRiemannianMetric I M) (p : MetricUnitTangent g) (U : SFiber) :
    tautologicalCovariantDerivativeChart g p (extChartAt SModel p p) U =
      tautologicalCovariantDerivative g p U := by
  have h := tautologicalCovariantDerivativeChart_apply g p (mem_extChartAt_target p) U
  have he : (trivializationAt SFiber (TangentSpace SModel) p).symmL ℝ p U =
      mfderiv SModel SModel (extChartAt SModel p).symm (extChartAt SModel p p)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt SModel p p)).symm U) := by
    rw [TangentBundle.symmL_trivializationAt (by simpa only [extChartAt_source] using (mem_extChartAt_source (I := SModel) p)),
      ModelWithCorners.range_eq_univ, mfderivWithin_univ]
    rfl
  rw [(extChartAt SModel p).left_inv (mem_extChartAt_source p)] at h
  erw [← he, sphere_inverse_trivialization_center] at h
  have ht : trivToE (I := I) (base p) (base p)
      (tautologicalCovariantDerivative g p U) = tautologicalCovariantDerivative g p U := by
    let W : TangentSpace I (base p) := tautologicalCovariantDerivative g p U
    change trivToE (I := I) (base p) (base p) W = W
    rw [trivToE_self_apply, centeredChartTangentEquiv_apply,
      tangentSpaceModelContinuousLinearEquiv_apply]
  exact h.trans ht

private theorem oneNumerator_exteriorDerivative_local
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (p : MetricUnitTangent g) (X : Fin 4 → TangentSpace SModel p) :
    DifferentialForm.exteriorDerivative (oneNumerator g o) p X =
      extDeriv (oneNumeratorCoefficients g o p) (extChartAt SModel p p) X := by
  have h := congrArg (fun L : SFiber [⋀^Fin 4]→L[ℝ] ℝ => L X)
    (DifferentialForm.exteriorDerivative_localRepresentation (oneNumerator g o)
      (mem_extChartAt_source p) BoundarylessManifold.isInteriorPoint)
  rw [DifferentialGeometry.continuousAlternatingMap_trivializationAt_apply] at h
  change DifferentialForm.exteriorDerivativeAtInterior (oneNumerator g o) p _
    (fun i => (trivializationAt SFiber (TangentSpace SModel) p).symmL ℝ p (X i)) =
      extDeriv (oneNumeratorCoefficients g o p) (extChartAt SModel p p) X at h
  have hvec : (fun i => (trivializationAt SFiber (TangentSpace SModel) p).symmL ℝ p (X i)) = X := by
    funext i
    exact sphere_inverse_trivialization_center g p (X i)
  rw [hvec] at h
  exact h

private theorem oneNumeratorCoefficients_extDeriv
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (p : MetricUnitTangent g) (X Y Z T : SFiber) :
    let z := extChartAt SModel p p
    let F := projectionChart g p
    let A0 := tensor0SModelInChart 4 (base p) (fun x => volumeCurvatureTensor g o x) ∘ F
    let s := tautologicalSectionChart g p
    let η := tautologicalCovariantDerivativeChart g p
    let C := pullbackConnectionForm (leviCivitaConnectionFormInChart g (base p)) F
    let D := fun U W => fderiv ℝ (fun y => η y W) z U + C z U (η z W)
    let K := fun U W => D U W - D W U
    extDeriv (oneNumeratorCoefficients g o p) z ![X,Y,Z,T] =
      2 * (A0 z ![η z X,η z Y,fderiv ℝ F z Z,fderiv ℝ F z T] -
        A0 z ![η z X,η z Z,fderiv ℝ F z Y,fderiv ℝ F z T] +
        A0 z ![η z X,η z T,fderiv ℝ F z Y,fderiv ℝ F z Z] +
        A0 z ![η z Y,η z Z,fderiv ℝ F z X,fderiv ℝ F z T] -
        A0 z ![η z Y,η z T,fderiv ℝ F z X,fderiv ℝ F z Z] +
        A0 z ![η z Z,η z T,fderiv ℝ F z X,fderiv ℝ F z Y]) +
      A0 z ![s z,K X Y,fderiv ℝ F z Z,fderiv ℝ F z T] -
      A0 z ![s z,K X Z,fderiv ℝ F z Y,fderiv ℝ F z T] +
      A0 z ![s z,K X T,fderiv ℝ F z Y,fderiv ℝ F z Z] +
      A0 z ![s z,K Y Z,fderiv ℝ F z X,fderiv ℝ F z T] -
      A0 z ![s z,K Y T,fderiv ℝ F z X,fderiv ℝ F z Z] +
      A0 z ![s z,K Z T,fderiv ℝ F z X,fderiv ℝ F z Y] := by
  intro z F A0 s η C D K
  let A := volumeCurvatureTensor g o (base p)
  let N := fun U => (totalNabla0SFun 4 (LeviCivita g)
    (volumeCurvatureTensor g o) (base p)).curryLeft (fderiv ℝ F z U)
  obtain ⟨hA,hcov⟩ := sphere_tensorCoefficients_covariant g (volumeCurvatureTensor g o) p
  have hreg := contDiffAt_projectionChart_and_tautologicalSectionChart g p
  have hs := hreg.2.differentiableAt (by simp)
  have hη := differentiableAt_tautologicalCovariantDerivativeChart g p
  have hf : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hreg.1.fderiv_right (m := 1) (by simp)).differentiableAt (by norm_num)
  have hB : DifferentiableAt ℝ (oneNumeratorCoefficients g o p) z :=
    ((DifferentialForm.localRep_contDiffOn (oneNumerator g o) p).contDiffAt
      ((isOpen_extChartAt_target (I := SModel) p).mem_nhds
        (mem_extChartAt_target p))).differentiableAt (by simp)
  have hsCov (U : SFiber) : η z U = fderiv ℝ s z U + C z U (s z) := by
    exact congrArg (fun L => L U) (tautologicalCovariantDerivativeChart_eventuallyEq g p).self_of_nhds
  have hAz (v : Fin 4 → E) : A0 z v = A v := by
    change tensor0SModelInChart 4 (base p) (fun x => volumeCurvatureTensor g o x)
      (extChartAt I (base p) (base ((extChartAt SModel p).symm (extChartAt SModel p p)))) v = _
    rw [(extChartAt SModel p).left_inv (mem_extChartAt_source p)]
    exact tensor_coefficients_center (volumeCurvatureTensor g o) (base p) v
  have hfirst (a b c d : E) : A0 z ![b,a,c,d] = -A0 z ![a,b,c,d] := by
    rw [hAz,hAz]
    exact volumeCurvatureTensor_skew_first g o (base p) a b c d
  have hlast (a b c d : E) : A0 z ![a,b,d,c] = -A0 z ![a,b,c,d] := by
    rw [hAz,hAz]
    exact volumeCurvatureTensor_skew_last g o (base p) a b c d
  have hNlast (U : SFiber) (a b c d : E) : N U ![a,b,d,c] = -N U ![a,b,c,d] := by
    change totalNabla0SFun 4 (LeviCivita g) (volumeCurvatureTensor g o) (base p)
      ![fderiv ℝ F z U,a,b,d,c] = -totalNabla0SFun 4 (LeviCivita g)
        (volumeCurvatureTensor g o) (base p) ![fderiv ℝ F z U,a,b,c,d]
    exact volumeCurvatureTensor_totalNabla_skew_last g o (base p) _ a b c d
  have hBianchi (v : E) (U W Z : SFiber) :
      N U ![s z,v,fderiv ℝ F z W,fderiv ℝ F z Z] +
      N W ![s z,v,fderiv ℝ F z Z,fderiv ℝ F z U] +
      N Z ![s z,v,fderiv ℝ F z U,fderiv ℝ F z W] = 0 := by
    exact volumeCurvatureTensor_second_bianchi g o (base p) (s z) v _ _ _
  have hcalc := extDeriv_cyclic_tensor hA hs hη hf hB
    (oneNumeratorCoefficients_eventually g o p) (C z) N hcov hsCov hfirst hlast hNlast
    (sphere_projection_covariant_symmetric g p) hBianchi X Y Z T
  exact hcalc

omit [T2Space M] in
private theorem sphere_projection_center
    (g : SmoothRiemannianMetric I M) (p : MetricUnitTangent g) (U : SFiber) :
    fderiv ℝ (projectionChart g p) (extChartAt SModel p p) U =
      mfderiv SModel I (projection g) p U := by
  have h := sphere_projectionChart_fderiv g p (mem_extChartAt_target p)
    (by rw [(extChartAt SModel p).left_inv (mem_extChartAt_source p)];
        exact mem_extChartAt_source (base p)) U
  rw [(extChartAt SModel p).left_inv (mem_extChartAt_source p)] at h
  erw [sphere_inverse_trivialization_center] at h
  have ht : trivToE (I := I) (base p) (base p) (mfderiv SModel I (projection g) p U) =
      mfderiv SModel I (projection g) p U := by
    let W : TangentSpace I (base p) := mfderiv SModel I (projection g) p U
    change trivToE (I := I) (base p) (base p) W = W
    rw [trivToE_self_apply, centeredChartTangentEquiv_apply,
      tangentSpaceModelContinuousLinearEquiv_apply]
  exact h.trans ht

omit [T2Space M] in
private theorem sphere_tensor_center {n : ℕ}
    (g : SmoothRiemannianMetric I M)
    (T : Tensor0SField (I := I) (M := M) (n := ∞) n) (p : MetricUnitTangent g) :
    tensor0SModelInChart n (base p) (fun x => T x)
      (projectionChart g p (extChartAt SModel p p)) = T (base p) := by
  ext v
  change tensor0SModelInChart n (base p) (fun x => T x)
    (extChartAt I (base p) (base ((extChartAt SModel p).symm (extChartAt SModel p p)))) v = _
  rw [(extChartAt SModel p).left_inv (mem_extChartAt_source p)]
  exact tensor_coefficients_center T (base p) v

omit [T2Space M] in
private theorem sphere_section_center
    (g : SmoothRiemannianMetric I M) (p : MetricUnitTangent g) :
    tautologicalSectionChart g p (extChartAt SModel p p) = vec p := by
  change trivToE (I := I) (base p) _ _ = _
  rw [(extChartAt SModel p).left_inv (mem_extChartAt_source p), trivToE_self_apply,
    centeredChartTangentEquiv_apply, tangentSpaceModelContinuousLinearEquiv_apply]

private theorem sphere_curvature_center
    (g : SmoothRiemannianMetric I M) (p : MetricUnitTangent g) (U W : SFiber) :
    let z := extChartAt SModel p p
    let F := projectionChart g p
    let η := tautologicalCovariantDerivativeChart g p
    let C := pullbackConnectionForm (leviCivitaConnectionFormInChart g (base p)) F
    (fderiv ℝ (fun y => η y W) z U + C z U (η z W)) -
      (fderiv ℝ (fun y => η y U) z W + C z W (η z U)) =
      riemannOp (cov := LeviCivita g) (base p)
        (mfderiv SModel I (projection g) p U) (mfderiv SModel I (projection g) p W) (vec p) := by
  intro z F η C
  have h := tautologicalCovariantDerivativeChart_curvature g p U W
  have hh : (fderiv ℝ (fun y => η y W) z U + C z U (η z W)) -
      (fderiv ℝ (fun y => η y U) z W + C z W (η z U)) =
      connectionFormExteriorDerivative C η z U W := by
    change (_ + _) - (_ + _) = _ - _ + _ - _
    abel
  rw [hh]
  simp only [centeredChartTangentEquiv_apply, tangentSpaceModelContinuousLinearEquiv_apply,
    centeredChartTangentEquiv_symm_apply] at h
  exact h

/-- The derivative of the actual second angular numerator consists of the
quadratic connection term and the curvature-square term. All connections and
curvatures are those produced by the supplied smooth Riemannian metric. -/
theorem exteriorDerivative_oneNumerator_apply
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (p : MetricUnitTangent g) (X Y Z T : TangentSpace SModel p) :
    let θ := tautologicalCovariantDerivative g p
    let f := mfderiv SModel I (projection g) p
    let R := fun U W => riemannOp (cov := LeviCivita g) (base p) (f U) (f W) (vec p)
    let A := volumeCurvatureTensor g o (base p)
    DifferentialForm.exteriorDerivative (oneNumerator g o) p ![X,Y,Z,T] =
      2 * (A ![θ X,θ Y,f Z,f T] - A ![θ X,θ Z,f Y,f T] +
        A ![θ X,θ T,f Y,f Z] + A ![θ Y,θ Z,f X,f T] -
        A ![θ Y,θ T,f X,f Z] + A ![θ Z,θ T,f X,f Y]) +
      A ![vec p,R X Y,f Z,f T] - A ![vec p,R X Z,f Y,f T] +
      A ![vec p,R X T,f Y,f Z] + A ![vec p,R Y Z,f X,f T] -
      A ![vec p,R Y T,f X,f Z] + A ![vec p,R Z T,f X,f Y] := by
  intro θ f R A
  let z := extChartAt SModel p p
  let F := projectionChart g p
  let A0 := tensor0SModelInChart 4 (base p) (fun x => volumeCurvatureTensor g o x) ∘ F
  let s := tautologicalSectionChart g p
  let η := tautologicalCovariantDerivativeChart g p
  let C := pullbackConnectionForm (leviCivitaConnectionFormInChart g (base p)) F
  let D := fun U W => fderiv ℝ (fun y => η y W) z U + C z U (η z W)
  let K := fun U W => D U W - D W U
  have hA : A0 z = A := sphere_tensor_center g (volumeCurvatureTensor g o) p
  have hs : s z = vec p := sphere_section_center g p
  have hη : η z = θ := by ext U; exact sphere_theta_center g p U
  have hf : fderiv ℝ F z = f := by ext U; exact sphere_projection_center g p U
  have hK : K = R := by funext U W; exact sphere_curvature_center g p U W
  have hcalc := oneNumeratorCoefficients_extDeriv g o p X Y Z T
  change extDeriv (oneNumeratorCoefficients g o p) z ![X,Y,Z,T] =
    2 * (A0 z ![η z X,η z Y,fderiv ℝ F z Z,fderiv ℝ F z T] -
      A0 z ![η z X,η z Z,fderiv ℝ F z Y,fderiv ℝ F z T] +
      A0 z ![η z X,η z T,fderiv ℝ F z Y,fderiv ℝ F z Z] +
      A0 z ![η z Y,η z Z,fderiv ℝ F z X,fderiv ℝ F z T] -
      A0 z ![η z Y,η z T,fderiv ℝ F z X,fderiv ℝ F z Z] +
      A0 z ![η z Z,η z T,fderiv ℝ F z X,fderiv ℝ F z Y]) +
    A0 z ![s z,K X Y,fderiv ℝ F z Z,fderiv ℝ F z T] -
    A0 z ![s z,K X Z,fderiv ℝ F z Y,fderiv ℝ F z T] +
    A0 z ![s z,K X T,fderiv ℝ F z Y,fderiv ℝ F z Z] +
    A0 z ![s z,K Y Z,fderiv ℝ F z X,fderiv ℝ F z T] -
    A0 z ![s z,K Y T,fderiv ℝ F z X,fderiv ℝ F z Z] +
    A0 z ![s z,K Z T,fderiv ℝ F z X,fderiv ℝ F z Y] at hcalc
  rw [hA, hs, hη, hf, hK] at hcalc
  rw [oneNumerator_exteriorDerivative_local]
  exact hcalc

end IndexTheory.AngularForm
