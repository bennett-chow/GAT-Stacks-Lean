/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingTransfer

/-! # Affine characters from local evaluations -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open CategoryTheory AlgebraicGeometry

/-- Recover all affine complex characters on the same points
from their local evaluations and the closed point parametrization. -/
def nativeDiscMarkingCharactersContract : Prop :=
  ∀ {M : Scheme.{0}} [JacobsonSpace M] {Y : Type*}
    (m : Y → M) (ε : ∀ y, M.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)],
    Function.Injective m → (∀ t : M, IsClosed {t} → t ∈ Set.range m) →
    ∀ (V : M.Opens) (b : ℂ →+* Γ(M, V)) (hV : ∀ t : M, t ∈ V),
      (∀ y a, ε y (M.presheaf.germ V (m y) (hV _) (b a)) = a) →
      ∀ W : M.Opens, IsAffineOpen W →
        ∃ _ : Algebra ℂ Γ(M, W), ∃ e : {v : Y // m v ∈ W} → Γ(M, W) →ₐ[ℂ] ℂ,
          Function.Bijective e ∧
          ∀ v s, e v s = ε v.val (M.presheaf.germ W (m v.val) v.property s)

private lemma characters_agree {R : Type*} [CommRing R] [Algebra ℂ R]
    (f g : R →ₐ[ℂ] ℂ) (h : RingHom.ker f.toRingHom = RingHom.ker g.toRingHom) : f = g := by
  apply AlgHom.ext
  intro r
  have hr : r - algebraMap ℂ R (g r) ∈ RingHom.ker g.toRingHom := by
    change g (r - algebraMap ℂ R (g r)) = 0
    rw [map_sub, g.commutes]
    exact sub_self _
  rw [← h] at hr
  change f (r - algebraMap ℂ R (g r)) = 0 at hr
  rw [map_sub, f.commutes] at hr
  exact sub_eq_zero.mp hr

private lemma closed_kernel_point {M : Scheme.{0}} [JacobsonSpace M]
    (W : M.Opens) (hW : IsAffineOpen W) [Algebra ℂ Γ(M, W)]
    (f : Γ(M, W) →ₐ[ℂ] ℂ) :
    ∃ t : W, IsClosed {t.val} ∧ (hW.primeIdealOf t).asIdeal = RingHom.ker f.toRingHom := by
  have hm := RingHom.ker_isMaximal_of_surjective f.toRingHom
    (fun z => ⟨algebraMap ℂ Γ(M, W) z, f.commutes z⟩)
  let P : PrimeSpectrum Γ(M, W) := ⟨_, hm.isPrime⟩
  let g : W ≃ₜ PrimeSpectrum Γ(M, W) := hW.isoSpec.hom.homeomorph
  refine ⟨g.symm P, ?_, congrArg PrimeSpectrum.asIdeal (g.apply_symm_apply P)⟩
  have hc : IsClosed {g.symm P} := by
    rw [← Set.image_singleton]
    exact g.symm.isClosedMap _ (P.isClosed_singleton_iff_isMaximal.mpr hm)
  change g.symm P ∈ (Subtype.val : W → M) ⁻¹' closedPoints M
  rw [W.isOpenEmbedding'.preimage_closedPoints]
  exact hc

/-- The kernel of evaluation is the prime of the original point.
Maximal kernels give closed points even after leaving the affine open. -/
theorem native_disc_marking_characters : nativeDiscMarkingCharactersContract := by
  intro M _ Y m ε _ hi hs V b hV hb W hW
  let i : W ⟶ V := homOfLE (show W ≤ V from fun {_} _ => hV _)
  let a := (M.presheaf.map i.op).hom.comp b
  let : Algebra ℂ Γ(M, W) := a.toAlgebra
  let S := {v : Y // m v ∈ W}
  let t : S → W := fun v => ⟨m v.val, v.property⟩
  let e : S → Γ(M, W) →ₐ[ℂ] ℂ := fun v =>
    { toRingHom := (ε v.val).comp (M.presheaf.germ W (m v.val) v.property).hom
      commutes' := fun c =>
        (congrArg (ε v.val) (M.presheaf.germ_res_apply i (m v.val) v.property (b c))).trans
          (hb v.val c) }
  have hk (v : S) : RingHom.ker (e v).toRingHom = (hW.primeIdealOf (t v)).asIdeal := by
    ext s
    change ε v.val (M.presheaf.germ W (m v.val) v.property s) = 0 ↔ _
    apply not_iff_not.mp
    rw [← ne_eq, ← isUnit_iff_ne_zero, isUnit_map_iff, ← M.mem_basicOpen _ _ v.property]
    exact (native_disc_scheme_graph (𝟙 M)).1 W hW (t v) s
  refine ⟨inferInstance, e, ⟨?_, ?_⟩, fun _ _ => rfl⟩
  · intro v w he
    have hp : hW.primeIdealOf (t v) = hW.primeIdealOf (t w) := by
      apply PrimeSpectrum.ext
      rw [← hk, ← hk, he]
    have heq := congrArg hW.fromSpec hp
    rw [hW.fromSpec_primeIdealOf, hW.fromSpec_primeIdealOf] at heq
    exact Subtype.ext (hi heq)
  intro f
  obtain ⟨x, hx, hker⟩ := closed_kernel_point W hW f
  obtain ⟨y, hy⟩ := hs _ hx
  let v : S := ⟨y, hy.symm ▸ x.property⟩
  have hv : t v = x := Subtype.ext hy
  refine ⟨v, characters_agree _ _ ?_⟩
  rw [hk, hv, hker]

end DifferentialGeometry.PDE.RicciFlow
end
