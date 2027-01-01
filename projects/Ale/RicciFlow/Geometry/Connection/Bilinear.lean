/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.HomBundle.General
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Tactic.Abel

/-! # The actual induced connection on bilinear tangent tensors

Two applications of the canonical Hom connection give the type (1,2)
connection. Its product rule shows that constant coefficients in a parallel
frame imply genuine parallelness, with no metric or flatness assumption.
-/

noncomputable section
open Bundle DifferentialGeometry.HomConnectionGen
open scoped Manifold ContDiff
namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The induced connection on curried bilinear tangent tensors, using the
canonical connection on Hom bundles in both input slots. -/
def bilinear (D : CovariantDerivative I E (TangentSpace I : M → Type _)) :
    CovariantDerivative I (E →L[ℝ] E →L[ℝ] E)
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x) :=
  homBundleCovariantDerivativeGen I M E (TangentSpace I)
    (E →L[ℝ] E) (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) D
    (homBundleCovariantDerivativeGen I M E (TangentSpace I) E (TangentSpace I) D D)

/-- The actual induced derivative differentiates the output and subtracts
the two input derivatives. -/
theorem bilinear_apply
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (B : Cₛ^∞⟮I; E →L[ℝ] E →L[ℝ] E,
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)⟯)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (x : M) (v : TangentSpace I x) :
    D.bilinear B x v (X x) (Y x) =
      D (fun y => B y (X y) (Y y)) x v -
        B x (D X x v) (Y x) - B x (X x) (D Y x v) := by
  let BX : Cₛ^∞⟮I; E →L[ℝ] E,
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)⟯ :=
    ⟨fun y => B y (X y), B.contMDiff.clm_bundle_apply X.contMDiff⟩
  rw [bilinear, homBundleCovariantDerivativeGen_apply, sub_apply]
  change (homBundleCovariantDerivativeGen I M E (TangentSpace I) E (TangentSpace I)
    D D BX x v) (Y x) - _ = _
  rw [homBundleCovariantDerivativeGen_apply]
  change D (fun y => B y (X y) (Y y)) x v - B x (X x) (D Y x v) - _ = _
  abel

/-- Constant vector coefficients in an actual parallel frame give a parallel
type (1,2) tensor for the actual induced connection. -/
theorem bilinear_eq_zero_of_constant_frame_coefficients
    {ι : Type*} [Fintype ι]
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (hD : ∀ i x, D (X i) x = 0)
    (B : Cₛ^∞⟮I; E →L[ℝ] E →L[ℝ] E,
      (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x)⟯)
    (c : ι → ι → ι → ℝ)
    (hc : ∀ x i j, B x (X i x) (X j x) = ∑ k, c i j k • X k x) (x : M) :
    D.bilinear B x = 0 := by
  let A : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ →ₗ[ℝ]
      TangentSpace I x →L[ℝ] TangentSpace I x :=
    { toFun Z := D Z x
      map_add' Z W := D.isCovariantDerivativeOnUniv.add
        Z.mdifferentiableAt W.mdifferentiableAt (Set.mem_univ x)
      map_smul' a Z := D.isCovariantDerivativeOnUniv.smul_const
        a Z.mdifferentiableAt (Set.mem_univ x) }
  have hz (i j : ι) : D (fun y => B y (X i y) (X j y)) x = 0 := by
    have heq : (fun y => B y (X i y) (X j y)) =
        (∑ k, c i j k • X k : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) := by
      funext y
      rw [hc]
      change _ = (ContMDiffSection.coeAddHom I E ∞ (TangentSpace I)
        (∑ k, c i j k • X k)) y
      rw [map_sum]
      simp [Finset.sum_apply]
    rw [heq]
    change A (∑ k, c i j k • X k) = 0
    simp only [map_sum, map_smul]
    exact Finset.sum_eq_zero fun k _ => by change c i j k • D (X k) x = 0; rw [hD, smul_zero]
  let b := hframe.toBasisAt (x := x) (Set.mem_univ x)
  have hb (i : ι) : b i = X i x := IsLocalFrameOn.toBasisAt_coe ..
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.coe_injective
  apply b.ext
  intro i
  apply ContinuousLinearMap.coe_injective
  apply b.ext
  intro j
  change D.bilinear B x v (b i) (b j) = 0
  rw [hb, hb, bilinear_apply, hz, hD, hD]
  simp

end CovariantDerivative
