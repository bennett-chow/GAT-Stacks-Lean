/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedBianchiPrincipalTestIntegral

/-! # Canonical (w,u,z) convention for the exact integrated div C0 estimate

The verified cyclic adapter sends [ν,n,e_u,e_z] to [ν,e_u,e_z,n],
and (w,u,z) to (u,z,w). The final theorem consumes canonical data directly.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy

/-- The cyclic eigenvalue reindexing (w,u,z)↦(u,z,w). -/
def bianchiLowerFirstCycle : Equiv.Perm (Fin 3) where
  toFun := ![1,2,0]
  invFun := ![2,0,1]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- The corresponding ambient permutation fixes the actual normal. -/
def bianchiLowerFirstAmbientCycle : Equiv.Perm (Fin 4) where
  toFun := ![0,2,3,1]
  invFun := ![0,3,1,2]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

@[simp] theorem bianchiLowerFirstCycle_zero : bianchiLowerFirstCycle 0 = 1 := rfl
@[simp] theorem bianchiLowerFirstCycle_one : bianchiLowerFirstCycle 1 = 2 := rfl
@[simp] theorem bianchiLowerFirstCycle_two : bianchiLowerFirstCycle 2 = 0 := rfl
@[simp] theorem bianchiLowerFirstAmbientCycle_zero : bianchiLowerFirstAmbientCycle 0 = 0 := rfl
@[simp] theorem bianchiLowerFirstAmbientCycle_three : bianchiLowerFirstAmbientCycle 3 = 1 := rfl
@[simp] theorem bianchiLowerFirstAmbientCycle_succ (i : Fin 3) :
    bianchiLowerFirstAmbientCycle i.succ = (bianchiLowerFirstCycle i).succ := by
  fin_cases i <;> rfl

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The lower-first point basis is [B0,B2,B3,B1]. -/
def bianchiLowerFirstBasis {x : M}
    (basis : Module.Basis (Fin 4) ℝ (TangentSpace I x)) :
    Module.Basis (Fin 4) ℝ (TangentSpace I x) :=
  basis.reindex bianchiLowerFirstAmbientCycle.symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] in
@[simp] theorem bianchiLowerFirstBasis_apply {x : M}
    (basis : Module.Basis (Fin 4) ℝ (TangentSpace I x)) (i : Fin 4) :
    bianchiLowerFirstBasis basis i = basis (bianchiLowerFirstAmbientCycle i) := by
  simp only [bianchiLowerFirstBasis, Module.Basis.reindex_apply, Equiv.symm_symm]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- Cyclic reindexing preserves the actual physical orthonormal metric. -/
theorem bianchiLowerFirstBasis_orthonormal
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (ho : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0) (i j : Fin 4) :
    g.inner x (bianchiLowerFirstBasis basis i) (bianchiLowerFirstBasis basis j) =
      if i = j then 1 else 0 := by
  simp only [bianchiLowerFirstBasis_apply, ho, Equiv.apply_eq_iff_eq]

/-- The diagonal curvature statement is transported through the actual
zero-extended tensor, so no orientation convention is left implicit. -/
theorem bianchiLowerFirstBasis_hodge_diagonal
    (g : SmoothRiemannianMetric I M) (ν : SmoothTangentField (I := I) (M := M)) (x : M)
    (basis : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (ho : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (hν : basis 0 = ν x) (μ : Fin 3 → ℝ)
    (hd : pointwiseHorizontalHodgeMatrix g x (fun k => basis k.succ) = Matrix.diagonal μ) :
    pointwiseHorizontalHodgeMatrix g x (fun k => bianchiLowerFirstBasis basis k.succ) =
      Matrix.diagonal (fun k => μ (bianchiLowerFirstCycle k)) := by
  have ho' := bianchiLowerFirstBasis_orthonormal g x basis ho
  have hν' : bianchiLowerFirstBasis basis 0 = ν x := by simpa only
    [bianchiLowerFirstBasis_apply, bianchiLowerFirstAmbientCycle_zero] using hν
  ext i j
  rw [← signedPlaneTensor_eq_horizontalHodgeMatrix g ν x (bianchiLowerFirstBasis basis)
    ho' hν' i j]
  simp only [bianchiLowerFirstBasis_apply, bianchiLowerFirstAmbientCycle_succ]
  rw [signedPlaneTensor_eq_horizontalHodgeMatrix g ν x basis ho hν, hd]
  simp only [Matrix.diagonal_apply, Equiv.apply_eq_iff_eq]

variable [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M]

/-- The manuscript's bound C∫(a c+|da|c|dw|) for the actual test
Z=(8w/(w-b/2))P0 grad w, from natural intermediate geometric norm bounds.
All curvature tensors, derivatives and Gaussian integration are genuine;
the pointwise lower eigenspaces may tie and need not admit a smooth basis. -/
theorem bianchi_horizontal_divergence_contribution_bound_canonical
    (g : SmoothRiemannianMetric I M) (f a : C^∞⟮I, M; ℝ⟯) (T : ℝ)
    (ν n : SmoothTangentField (I := I) (M := M)) (w b α : C^∞⟮I, M; ℝ⟯)
    (μ : M → Fin 3 → ℝ) (ha : HasCompactSupport (a : M → ℝ)) (hapos : ∀ x, 0 ≤ a x)
    (hregular : ∀ x ∈ tsupport (a : M → ℝ),
      0 < normGradSqFun g f x ∧ ν x = potentialUnitNormal g f x)
    (hprincipal : ∀ x ∈ tsupport (a : M → ℝ),
      ∃ basis : Module.Basis (Fin 4) ℝ (TangentSpace I x),
        (∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0) ∧
        basis 0 = ν x ∧ basis 1 = n x ∧
        pointwiseHorizontalHodgeMatrix g x (fun k => basis k.succ) = Matrix.diagonal (μ x) ∧
        w x = μ x 0 ∧ b x = μ x 1 + μ x 2 ∧ μ x 1 ≤ μ x 2)
    (δ W₀ B₀ W₁ B₁ P₁ W₂ : ℝ) (hδ : 0 < δ)
    (hW₀ : 0 ≤ W₀) (hB₀ : 0 ≤ B₀) (hW₁ : 0 ≤ W₁) (hB₁ : 0 ≤ B₁)
    (hP₁ : 0 ≤ P₁) (hW₂ : 0 ≤ W₂)
    (hden : ∀ x ∈ tsupport (a : M → ℝ), δ ≤ w x - b x / 2)
    (hw : ∀ x ∈ tsupport (a : M → ℝ), |w x| ≤ W₀)
    (hb : ∀ x ∈ tsupport (a : M → ℝ), |b x| ≤ B₀)
    (hdw : ∀ x ∈ tsupport (a : M → ℝ), Real.sqrt (normGradSqFun g w x) ≤ W₁)
    (hdb : ∀ x ∈ tsupport (a : M → ℝ), Real.sqrt (normGradSqFun g b x) ≤ B₁)
    (hdP : ∀ x ∈ tsupport (a : M → ℝ), Real.sqrt (normSq0S g x 3
      (metricNabla0S g (bianchiLowerPlaneTensor g ν n) x)) ≤ P₁)
    (hHess : ∀ x ∈ tsupport (a : M → ℝ), Real.sqrt (normSq0S g x 2
      (metricNabla0S g (partialEval0SField (metricTensorField g)
        (bianchiTopGradient g w)) x)) ≤ W₂)
    (hα : ∀ x ∈ tsupport (a : M → ℝ),
      (α : M → ℝ) =ᶠ[𝓝 x] fun y => 8 * w y / (w y - b y / 2)) :
    let Z := bianchiHorizontalTestField g ν n w α
    let C := bianchiCenteredLowerTensor g ν n w b
    let A₀ := 8 * W₀ / δ
    let A₁ := 4 * (W₀ * B₁ + B₀ * W₁) / δ ^ 2
    |∫ x, a x * gaussianWeight (f : M → ℝ) T x * inner0S g x 1
      (covDiv0SField g C x) (partialEval0SField (metricTensorField g) Z x)
      ∂(riemannianVolumeMeasure (I := I) (M := M) g)| ≤
      (A₀ + 4 * (A₁ * W₁ + A₀ * (P₁ * W₁ + W₂))) *
        ∫ x, gaussianWeight (f : M → ℝ) T x * (μ x 2 - μ x 1) *
          (a x + Real.sqrt (normGradSqFun g a x) * Real.sqrt (normGradSqFun g w x))
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  let μ' : M → Fin 3 → ℝ := fun x i => μ x (bianchiLowerFirstCycle i)
  have hp' (x : M) (hx : x ∈ tsupport (a : M → ℝ)) :
      ∃ basis : Module.Basis (Fin 4) ℝ (TangentSpace I x),
        (∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0) ∧
        basis 0 = ν x ∧ basis 3 = n x ∧
        pointwiseHorizontalHodgeMatrix g x (fun k => basis k.succ) = Matrix.diagonal (μ' x) ∧
        w x = μ' x 2 ∧ b x = μ' x 0 + μ' x 1 ∧ μ' x 0 ≤ μ' x 1 := by
    obtain ⟨basis,ho,hν,hn,hd,hw,hb,horder⟩ := hprincipal x hx
    refine ⟨bianchiLowerFirstBasis basis,bianchiLowerFirstBasis_orthonormal g x basis ho,
      ?_,?_,bianchiLowerFirstBasis_hodge_diagonal g ν x basis ho hν (μ x) hd,?_,?_,?_⟩
    · simpa only [bianchiLowerFirstBasis_apply, bianchiLowerFirstAmbientCycle_zero] using hν
    · simpa only [bianchiLowerFirstBasis_apply, bianchiLowerFirstAmbientCycle_three] using hn
    · simpa only [μ', bianchiLowerFirstCycle_two] using hw
    · simpa only [μ', bianchiLowerFirstCycle_zero, bianchiLowerFirstCycle_one] using hb
    · simpa only [μ', bianchiLowerFirstCycle_zero, bianchiLowerFirstCycle_one] using horder
  have h := bianchi_horizontal_divergence_contribution_bound g f a T ν n w b α μ' ha hapos
    hregular hp' δ W₀ B₀ W₁ B₁ P₁ W₂ hδ hW₀ hB₀ hW₁ hB₁ hP₁ hW₂
    hden hw hb hdw hdb hdP hHess hα
  simpa only [μ', bianchiLowerFirstCycle_one, bianchiLowerFirstCycle_zero] using h

end RicciFlow.VolumeDichotomy
