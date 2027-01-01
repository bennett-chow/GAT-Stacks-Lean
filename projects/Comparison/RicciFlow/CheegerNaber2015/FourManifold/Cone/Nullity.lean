/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Curvature.DimensionThree.Algebra.Curvature
import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureNullityRank
import DifferentialGeometry.Geometry.Curvature.Bochner.OrthonormalFrameTrace
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic
import DifferentialGeometry.Geometry.Curvature.MetricPairing

/-! # A Ricci-flat four-dimensional curvature tensor with a null direction vanishes -/

noncomputable section
open Set Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry.FourManifold
open Geometry.Curvature Geometry.Connection Geometry.Riemannian

private theorem components_zero_of_radial_nullity (A : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h₁ : ∀ i j l m, A i j l m = -A j i l m)
    (h₂ : ∀ i j l m, A i j l m = -A i j m l)
    (hp : ∀ i j l m, A i j l m = A l m i j)
    (h₀ : ∀ i j m, A i j 0 m = 0)
    (ht : ∀ j l, ∑ i, A i j l i = 0) : ∀ i j l m, A i j l m = 0 := by
  let T (i j k l : Fin 3) := A i.succ j.succ k.succ l.succ
  have hT : AlgebraicCurvatureSymmetries3 T :=
    ⟨fun i j k l => h₁ j.succ i.succ k.succ l.succ,
     fun i j k l => h₂ i.succ j.succ l.succ k.succ,
     fun i j k l => hp k.succ l.succ i.succ j.succ⟩
  have hfirst (j l m : Fin 4) : A 0 j l m = 0 := (hp 0 j l m).trans (h₀ l m j)
  have htr (i j : Fin 3) : standardRicci3 T i j = 0 := by
    have hh := ht i.succ j.succ
    rw [Fin.sum_univ_succ,hfirst,zero_add,Fin.sum_univ_three] at hh
    unfold standardRicci3 T
    linarith only [hh,h₂ (0 : Fin 3).succ i.succ (0 : Fin 3).succ j.succ,
      h₂ (1 : Fin 3).succ i.succ (1 : Fin 3).succ j.succ,
      h₂ (2 : Fin 3).succ i.succ (2 : Fin 3).succ j.succ]
  have ht0 (i j k l : Fin 3) := standardRiemannFromRicci3D_of_algebraic_curvature_symmetries
    hT i j k l
  simp only [standardRiemannFromRicciRhs3,standardScalar3,htr,mul_zero,zero_add,
    sub_zero,zero_mul] at ht0
  intro i j k l
  cases i using Fin.cases with
  | zero => exact hfirst _ _ _
  | succ i =>
    cases j using Fin.cases with
    | zero => rw [h₁,hfirst,neg_zero]
    | succ j =>
      cases k using Fin.cases with
      | zero => exact h₀ _ _ _
      | succ k =>
        cases l using Fin.cases with
        | zero => rw [h₂,h₀,neg_zero]
        | succ l => exact ht0 i j k l

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
private theorem metric_basis_first_unit (g : SmoothRiemannianMetric I M) (x : M)
    (hd : Module.finrank ℝ E = 4) (v : TangentSpace I x) (hv : g.inner x v v = 1) :
    ∃ b : Module.Basis (Fin 4) ℝ (TangentSpace I x),
      (∀ i j, g.inner x (b i) (b j) = if i=j then 1 else 0) ∧ b 0 = v := by
  let D := (Tensor0SBundle.tangentMetricData (I := I) g x).metric
  let _ : InnerProductSpace.Core ℝ (TangentSpace I x) := D.toCore
  let _ : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (TangentSpace I x) _ _ _ D.toCore
  let _ : InnerProductSpace ℝ (TangentSpace I x) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace I x) _ _ _ D.toCore.toCore
  have hv' : inner ℝ v v = 1 := by rw [D.toCore_inner]; exact hv
  have ho : Orthonormal ℝ (({0} : Set (Fin 4)).domRestrict (fun _ => v)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have he : i = j := Subtype.ext (i.property.trans j.property.symm)
    subst j
    simpa only [Set.domRestrict_apply,ite_true] using hv'
  obtain ⟨b,hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ (TangentSpace I x) = Fintype.card (Fin 4) from hd)
  refine ⟨b.toBasis,?_,hb 0 rfl⟩
  intro i j
  have he := orthonormal_iff_ite.mp b.orthonormal i j
  rw [D.toCore_inner] at he
  exact he

private theorem clm_zero_on_basis {V W J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (B : Module.Basis J ℝ V) (T : V →L[ℝ] W)
    (h : ∀ j, T (B j) = 0) : T = 0 := by
  have hh : T.toLinearMap = 0 := B.ext h
  exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun hh v

/-- In four dimensions Ricci flatness and the presence of one unit curvature-null
direction force the full original Levi-Civita curvature operator to vanish. -/
theorem riemannOp_eq_zero_of_four_dimensional_nullity (g : SmoothRiemannianMetric I M) (x : M)
    (hd : Module.finrank ℝ E = 4) (v : TangentSpace I x) (hv : g.inner x v v = 1)
    (hnull : ∀ a b w, metricRm04StandardAt g x a b v w = 0)
    (hRic : ∀ a b, ricciTensor g x a b = 0) :
    riemannOp (LeviCivita g) x = 0 := by
  classical
  obtain ⟨B,hB,hB0⟩ := metric_basis_first_unit g x hd v hv
  let R := riemannOp (LeviCivita g) x
  let A (i j k l : Fin 4) := g.inner x (R (B i) (B j) (B k)) (B l)
  have hp (i j k l) : A i j k l = A k l i j := riemannOp_inner_pair_symm g x _ _ _ _
  have h₁ (i j k l) : A i j k l = -A j i k l := by
    dsimp only [A,R]
    rw [riemannOp_swap (LeviCivita g) x,ContinuousLinearMap.map_neg,neg_apply]
  have h₂ (i j k l) : A i j k l = -A i j l k := by rw [hp i j k l,h₁ k l i j,hp l k i j]
  have hzero (i j l) : A i j 0 l = 0 := by
    have h := hnull (B i) (B j) (B l)
    rw [metricRm04StandardAt_apply,PDE.RicciFlow.metricRm04At_inner] at h
    simpa only [A,R,hB0,metricCov,LeviCivita_eq_leviCivitaConnectionOfMetric] using h
  let e : Fin 4 ≃ Fin (Module.finrank ℝ E) := finCongr hd.symm
  have htr (i j : Fin 4) : ∑ l, A l i j l = 0 := by
    have h := ricciTensor_eq_orthonormal_trace g x (B i) (B j) (B ∘ e.symm) (by
      intro l m; simp only [Function.comp_apply,hB,EmbeddingLike.apply_eq_iff_eq])
    rw [hRic] at h
    exact (Equiv.sum_comp e.symm (fun l => A l i j l)).symm.trans h.symm
  have hall := components_zero_of_radial_nullity A h₁ h₂ hp hzero htr
  change R = 0
  apply clm_zero_on_basis B
  intro i
  apply clm_zero_on_basis B
  intro j
  apply clm_zero_on_basis B
  intro k
  let w := R (B i) (B j) (B k)
  have hw := clm_zero_on_basis B (g.inner x w) (hall i j k)
  change w = 0
  by_contra hne
  have hpos := g.pos x w hne
  have hz : g.inner x w w = 0 := DFunLike.congr_fun hw w
  linarith

end DifferentialGeometry.FourManifold
