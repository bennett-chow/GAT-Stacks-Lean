import IndexTheory.Tensor.InteriorProduct
import IndexTheory.Integration.MetricVolumeForm
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import DifferentialGeometry.Bundle.Equiv

/-!
# Uniqueness of contraction with metric volume

A nonzero top form detects a vector by contraction. The proof reads each basis
coordinate from a determinant with one replaced column. Applied to the actual
metric volume, this gives uniqueness both on fibers and for smooth fields.
-/

open Bundle Manifold Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace IndexTheory

private theorem topForm_curryLeft_eq_zero_iff
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    (omegaForm : V [⋀^Fin (n + 1)]→L[ℝ] ℝ) (b : Basis (Fin (n + 1)) ℝ V)
    (hvol : omegaForm b ≠ 0) (v : V) : omegaForm.curryLeft v = 0 ↔ v = 0 := by
  classical
  constructor
  · intro hv
    apply b.forall_coord_eq_zero_iff.mp
    intro i
    let c := Function.update (fun j => b j) i v
    let σ := Equiv.swap (0 : Fin (n + 1)) i
    have hc : c ∘ σ = Matrix.vecCons v (fun j => c (σ j.succ)) := by
      funext j
      cases j using Fin.cases with
      | zero => simp [c, σ]
      | succ j => rfl
    have hp : omegaForm (c ∘ σ) = 0 := by
      rw [hc]
      change omegaForm.curryLeft v (fun j => c (σ j.succ)) = 0
      rw [hv]
      rfl
    have hz : omegaForm c = 0 := by
      calc
        omegaForm c = Equiv.Perm.sign σ • omegaForm (c ∘ σ) :=
          omegaForm.toAlternatingMap.map_congr_perm c σ
        _ = 0 := by rw [hp, smul_zero]
    have hd := congrArg (fun f => f c) (omegaForm.toAlternatingMap.eq_smul_basis_det b)
    change omegaForm c = omegaForm b * b.det c at hd
    rw [hz] at hd
    have hdet : b.det c = 0 := (mul_eq_zero.mp hd.symm).resolve_left hvol
    have hb : Basis.mk b.linearIndependent b.span_eq.ge = b := by
      apply Basis.eq_of_apply_eq
      intro j
      exact Basis.mk_apply _ _ j
    have hcoord := b.det_smul_mk_coord_eq_det_update b.linearIndependent b.span_eq.ge i
    rw [b.det_self, hb, one_smul] at hcoord
    rw [hcoord]
    exact hdet
  · rintro rfl
    exact map_zero _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Canonical contraction of a tangent vector with the oriented metric volume. -/
def metricVolumeContractionAt {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M (n + 1)) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x [⋀^Fin n]→L[ℝ] ℝ :=
  (metricVolumeFormAt g o x).curryLeft

theorem metricVolumeContractionAt_apply {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M (n + 1)) (x : M)
    (v : TangentSpace I x) (w : Fin n → TangentSpace I x) :
    metricVolumeContractionAt g o x v w = metricVolumeFormAt g o x (Matrix.vecCons v w) := rfl

theorem metricVolumeContractionAt_injective {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M (n + 1)) (x : M) :
    Function.Injective (metricVolumeContractionAt g o x) := by
  obtain ⟨b, hb, hbo⟩ := exists_pos_metricOrthonormalBasis g o x (Nat.succ_pos n)
  have hvol : metricVolumeFormAt g o x b ≠ 0 := by
    rw [metricVolumeFormAt_apply_basis g o x b hb hbo]
    exact one_ne_zero
  intro v w hvw
  apply sub_eq_zero.mp
  apply (topForm_curryLeft_eq_zero_iff (metricVolumeFormAt g o x) b hvol (v - w)).mp
  change metricVolumeContractionAt g o x (v - w) = 0
  rw [map_sub, hvw, sub_self]

theorem metricVolumeContractionAt_surjective {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M (n + 1)) (x : M) :
    Function.Surjective (metricVolumeContractionAt g o x) := by
  let L : (TangentSpace I x [⋀^Fin n]→L[ℝ] ℝ) →ₗ[ℝ]
      ((⋀[ℝ]^n (TangentSpace I x)) →ₗ[ℝ] ℝ) :=
    (exteriorPower.alternatingMapLinearEquiv :
      (TangentSpace I x [⋀^Fin n]→ₗ[ℝ] ℝ) ≃ₗ[ℝ]
        ((⋀[ℝ]^n (TangentSpace I x)) →ₗ[ℝ] ℝ)).toLinearMap.comp
      ContinuousAlternatingMap.toAlternatingMapLinear
  have hL : Function.Injective L :=
    exteriorPower.alternatingMapLinearEquiv.injective.comp
      ContinuousAlternatingMap.toAlternatingMap_injective
  let C := L.comp (metricVolumeContractionAt g o x).toLinearMap
  have hC : Function.Injective C := hL.comp (metricVolumeContractionAt_injective g o x)
  have hdim : finrank ℝ (TangentSpace I x) =
      finrank ℝ ((⋀[ℝ]^n (TangentSpace I x)) →ₗ[ℝ] ℝ) := by
    rw [Module.finrank_linearMap_self, exteriorPower.finrank_eq]
    change finrank ℝ E = (finrank ℝ E).choose n
    rw [o.dimension_eq, Nat.choose_succ_self_right]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hC
  intro α
  obtain ⟨v, hv⟩ := hsurj (L α)
  exact ⟨v, hL hv⟩

/-- Contraction with the metric volume identifies vectors and forms of degree one
below the dimension, including the one-dimensional case. -/
def metricVolumeContractionAtEquiv {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M (n + 1)) (x : M) :
    TangentSpace I x ≃L[ℝ] TangentSpace I x [⋀^Fin n]→L[ℝ] ℝ :=
  (LinearEquiv.ofBijective (metricVolumeContractionAt g o x).toLinearMap
    ⟨metricVolumeContractionAt_injective g o x,
      metricVolumeContractionAt_surjective g o x⟩).toContinuousLinearEquiv

theorem metricVolumeContractionAtEquiv_apply {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M (n + 1)) (x : M)
    (v : TangentSpace I x) :
    metricVolumeContractionAtEquiv g o x v = metricVolumeContractionAt g o x v := rfl

theorem metricVolumeContractionAtEquiv_symm_apply {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M (n + 1)) (x : M)
    (α : TangentSpace I x [⋀^Fin n]→L[ℝ] ℝ) :
    metricVolumeContractionAt g o x ((metricVolumeContractionAtEquiv g o x).symm α) = α :=
  (metricVolumeContractionAtEquiv g o x).apply_symm_apply α

/-- The contraction with metric volume determines a smooth vector field uniquely. -/
theorem interiorProduct_metricVolumeForm_injective [Nontrivial E] {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M (n + 1)) :
    Function.Injective (fun X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ =>
      interiorProduct X (metricVolumeForm g o)) := by
  intro X Y h
  apply ContMDiffSection.ext
  intro x
  apply metricVolumeContractionAt_injective g o x
  have hx := congrArg (fun α : DifferentialGeometry.DifferentialForm I M n => α x) h
  simpa only [interiorProduct_apply, metricVolumeForm_apply, metricVolumeContractionAt] using hx

/-- The smooth vector field whose contraction with the oriented metric volume is
an assigned smooth form of degree one below the dimension. Smoothness follows
from smooth inversion of the fiberwise contraction equivalence. -/
def metricVolumeContractionInv [Nontrivial E] {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M (n + 1))
    (α : DifferentialGeometry.DifferentialForm I M n) :
    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ⟨fun x => (metricVolumeContractionAtEquiv g o x).symm (α x), by
    let : CompleteSpace E := FiniteDimensional.complete ℝ E
    have hforward : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E [⋀^Fin n]→L[ℝ] ℝ)) ∞
        (fun x => (⟨x, (metricVolumeContractionAtEquiv g o x).toContinuousLinearMap⟩ :
          TotalSpace (E →L[ℝ] E [⋀^Fin n]→L[ℝ] ℝ)
            (fun x => TangentSpace I x →L[ℝ] TangentSpace I x [⋀^Fin n]→L[ℝ] ℝ))) := by
      have heq (x : M) : (metricVolumeContractionAtEquiv g o x).toContinuousLinearMap =
          (metricVolumeForm g o x).curryLeft := by
        rw [metricVolumeForm_apply]
        rfl
      simp only [heq]
      apply contMDiffOn_univ.mp
      exact ContinuousAlternatingMap.contMDiffOn_curryLeft (I := I)
        (F := E) (V := TangentSpace I) (fun x => metricVolumeForm g o x)
        (metricVolumeForm g o).contMDiff.contMDiffOn
    have hinv := hforward.clm_bundle_inverse
      (fun _ => ContinuousLinearMap.isInvertible_equiv)
    have h := hinv.clm_bundle_apply α.contMDiff
    simp only [ContinuousLinearMap.inverse_equiv] at h
    exact h.congr (fun x => by congr 1)⟩

theorem metricVolumeContractionInv_apply [Nontrivial E] {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M (n + 1))
    (α : DifferentialGeometry.DifferentialForm I M n) (x : M) :
    metricVolumeContractionInv g o α x = (metricVolumeContractionAtEquiv g o x).symm (α x) := rfl

theorem interiorProduct_metricVolumeContractionInv [Nontrivial E] {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M (n + 1))
    (α : DifferentialGeometry.DifferentialForm I M n) :
    interiorProduct (metricVolumeContractionInv g o α) (metricVolumeForm g o) = α := by
  apply ContMDiffSection.ext
  intro x
  simpa only [interiorProduct_apply, metricVolumeForm_apply, metricVolumeContractionInv_apply,
    metricVolumeContractionAt] using metricVolumeContractionAtEquiv_symm_apply g o x (α x)

theorem metricVolumeContractionInv_interiorProduct [Nontrivial E] {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M (n + 1))
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    metricVolumeContractionInv g o (interiorProduct X (metricVolumeForm g o)) = X := by
  apply interiorProduct_metricVolumeForm_injective g o
  exact interiorProduct_metricVolumeContractionInv g o _

/-- Every smooth form of degree one below the dimension is the contraction of
the actual oriented metric volume with a unique smooth vector field. -/
theorem existsUnique_interiorProduct_metricVolumeForm [Nontrivial E] {n : ℕ}
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (o : DifferentialGeometry.ManifoldOrientation I M (n + 1))
    (α : DifferentialGeometry.DifferentialForm I M n) :
    ∃! X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯,
      interiorProduct X (metricVolumeForm g o) = α := by
  refine ⟨metricVolumeContractionInv g o α,
    interiorProduct_metricVolumeContractionInv g o α, ?_⟩
  intro X hX
  apply interiorProduct_metricVolumeForm_injective g o
  exact hX.trans (interiorProduct_metricVolumeContractionInv g o α).symm

end IndexTheory
