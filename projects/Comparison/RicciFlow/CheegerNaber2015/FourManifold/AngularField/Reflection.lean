/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ChernTransgression.StructureEquation
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.PartitionOfUnity
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! Reflection in the bisector of two smooth unit tangent fields provides a smooth
orthonormal frame adapted to a prescribed field, including when no orientation
has been chosen. -/
noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.FourManifold.Chern
open DifferentialGeometry.Integral.DivergenceTheorem Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M}
local notation "Sec" => Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯

/-- An orthonormal family of the full fiber dimension defines a four-frame. -/
def OrthonormalFourFrame.ofFields (hdim : Module.finrank ℝ E = 4) (Y : Fin 4 → Sec)
    (h : ∀ x i j, g.inner x (Y i x) (Y j x) = if i = j then 1 else 0) :
    OrthonormalFourFrame g := by
  classical
  have hi (x : M) : LinearIndependent ℝ (fun i => Y i x) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf i
    have hw := congrArg (g.inner x (Y i x)) hf
    simpa only [map_sum,map_smul,smul_eq_mul,h,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true,map_zero] using hw
  have hcard (x : M) : Fintype.card (Fin 4) = Module.finrank ℝ (TangentSpace I x) := by
    change _ = Module.finrank ℝ E
    simp [hdim]
  exact ⟨Y,fun x => basisOfLinearIndependentOfCardEqFinrank' _ (hi x) (hcard x),
    fun x i => by rw [coe_basisOfLinearIndependentOfCardEqFinrank'], h⟩

/-- Smooth reflection about the line of a given nowhere-vanishing field. -/
def lineReflection (g : SmoothRiemannianMetric I M) (U : Sec)
    (hU : ∀ x, U x ≠ 0) (Y : Sec) : Sec :=
  smoothSmul (fun x => 2 * g.inner x (U x) (Y x) / g.inner x (U x) (U x))
    ((contMDiff_const.mul (contMDiff_g_inner_of_smooth_sections g U Y)).div₀
      (contMDiff_g_inner_of_smooth_sections g U U) (fun x => (g.pos x _ (hU x)).ne')) U - Y

omit [FiniteDimensional ℝ E] in
theorem lineReflection_inner (U Y Z : Sec) (hU : ∀ x, U x ≠ 0) (x : M) :
    g.inner x (lineReflection g U hU Y x) (lineReflection g U hU Z x) =
      g.inner x (Y x) (Z x) := by
  let u := U x
  let y := Y x
  let z := Z x
  change g.inner x ((2*g.inner x u y/g.inner x u u) • u-y)
    ((2*g.inner x u z/g.inner x u u) • u-z) = g.inner x y z
  simp only [map_sub,map_smul, sub_apply,smul_apply,
    smul_eq_mul,g.symm x y u]
  have hu := (g.pos x _ (hU x)).ne'
  change g.inner x u u ≠ 0 at hu
  field_simp
  ring

omit [FiniteDimensional ℝ E] in
/-- Reflecting the first unit vector in its bisector with a second unit vector
maps the first to the second. -/
theorem lineReflection_bisector (X N : Sec) (hX : ∀ x, g.inner x (X x) (X x) = 1)
    (hN : ∀ x, g.inner x (N x) (N x) = 1) (hU : ∀ x, (X + N) x ≠ 0) :
    lineReflection g (X + N) hU X = N := by
  ext x
  let u := (X + N) x
  have hu : g.inner x u u ≠ 0 := (g.pos x _ (hU x)).ne'
  have hh : 2*g.inner x u (X x)/g.inner x u u = 1 := by
    apply (div_eq_iff hu).mpr
    change 2*g.inner x (X x+N x) (X x) = 1*g.inner x (X x+N x) (X x+N x)
    simp only [map_add, add_apply,hN,hX,g.symm x (N x) (X x)]
    ring
  change (2*g.inner x u (X x)/g.inner x u u) • u-X x = N x
  rw [hh,one_smul]
  exact add_sub_cancel_left (X x) (N x)

end DifferentialGeometry.FourManifold.Chern
