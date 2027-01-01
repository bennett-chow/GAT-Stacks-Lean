/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeInwardVolume
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.ChartGramRegularity
import DifferentialGeometry.Geometry.Operator.Laplacian.Coordinates
import DifferentialGeometry.Geometry.Operator.Gradient.Coordinates

/-! # Separating the normal second derivative on the inward half-space -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Integral.DivergenceTheorem

/-- A normalized second-order expression. Every variable-coefficient second
derivative has a tangential outer direction, including the mixed terms. -/
structure NativeInwardOperator (n : ℕ) where
  I : Type
  J : Type
  enumI : Fintype I
  enumJ : Fintype J
  tangential : I → EuclideanSpace ℝ (Fin n)
  innerDir : I → ℝ × EuclideanSpace ℝ (Fin n)
  driftDir : J → ℝ × EuclideanSpace ℝ (Fin n)
  A : I → ℝ × EuclideanSpace ℝ (Fin n) → ℝ
  B : J → ℝ × EuclideanSpace ℝ (Fin n) → ℝ
  smoothA : ∀ i, ContDiff ℝ ∞ (A i)
  smoothB : ∀ j, ContDiff ℝ ∞ (B j)

/-- The pure normal term has constant coefficient one. -/
def nativeInwardApply {n : ℕ} (L : NativeInwardOperator n)
    (f : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (z : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ :=
  letI := L.enumI
  letI := L.enumJ
  fderiv ℝ (fderiv ℝ f) z (1, 0) (1, 0) +
    (∑ i, L.A i z * fderiv ℝ (fderiv ℝ f) z (0, L.tangential i) (L.innerDir i)) +
    ∑ j, L.B j z * fderiv ℝ f z (L.driftDir j)

/-- The leading coefficient is the actual squared norm of the gradient
of inward height. One operator works for every twice-smooth germ. -/
def nativeInwardNormalContract (n : ℕ) : Prop :=
  let X := ℝ × EuclideanSpace ℝ (Fin n)
  ∀ h : SmoothRiemannianMetric 𝓘(ℝ, X) X,
    let c := normGradSqFun h (Prod.fst : X → ℝ)
    ContDiff ℝ ∞ c ∧ (∀ z, 0 < c z) ∧
      ∃ L : NativeInwardOperator n, ∀ (f : X → ℝ) (z : X), ContDiffAt ℝ 2 f z →
        laplacian (LeviCivita h) h f z / c z = nativeInwardApply L f z

variable {n : ℕ}
local notation "Space" => ℝ × EuclideanSpace ℝ (Fin n)
local notation "Idx" => Fin (Module.finrank ℝ Space)

private lemma height_pos (h : SmoothRiemannianMetric 𝓘(ℝ, Space) Space) (z : Space) :
    0 < normGradSqFun h Prod.fst z := by
  refine lt_of_le_of_ne (normGradSqFun_nonneg _ _ _) (Ne.symm ?_)
  intro he
  have hm := normGradSqFun_eq_zero_iff.mp he
  rw [mfderiv_eq_fderiv, fderiv_fst] at hm
  have hfalse : (1 : ℝ) = 0 := congrArg (fun L : Space →L[ℝ] ℝ => L (1, 0)) hm
  exact one_ne_zero hfalse

private lemma normal_sum (h : SmoothRiemannianMetric 𝓘(ℝ, Space) Space) (z : Space) :
    normGradSqFun h Prod.fst z = ∑ i : Idx, ∑ j : Idx,
      chartInvGramOnE h 0 i j z * (chartModelBasis Space j).1 * (chartModelBasis Space i).1 := by
  have he := normGradSqFun_comp_extChartAt h (0 : Space) (x := z)
    (f := Prod.fst) (mem_univ _) (by simp)
  rw [extChartAt_model_space_eq_id] at he
  simp only [PartialEquiv.refl_coe, Function.comp_id, id_eq, fderiv_fst] at he
  exact he

private lemma coordinate_operator (h : SmoothRiemannianMetric 𝓘(ℝ, Space) Space)
    (f : Space → ℝ) (z : Space) (hf : ContDiffAt ℝ 2 f z) :
    laplacian (LeviCivita h) h f z = ∑ i : Idx, ∑ j : Idx,
      chartInvGramOnE h 0 i j z *
        (fderiv ℝ (fderiv ℝ f) z (chartModelBasis Space i) (chartModelBasis Space j) -
          ∑ k : Idx, chartChristoffel h 0 i j k z * fderiv ℝ f z (chartModelBasis Space k)) := by
  have he := laplacian_comp_extChartAt h (0 : Space) (x := z)
    (f := f) (mem_univ _) (by rw [extChartAt_model_space_eq_id]; exact hf)
  rw [extChartAt_model_space_eq_id] at he
  exact he

private lemma split_second (f : Space → ℝ) (z : Space) (hf : ContDiffAt ℝ 2 f z)
    (u v : Space) :
    let D := fderiv ℝ (fderiv ℝ f) z
    let e : Space := (1, 0)
    D u v = v.1 * u.1 * D e e + D (0, u.2) v + u.1 * D (0, v.2) e := by
  intro D e
  have hs := hf.isSymmSndFDerivAt (by simp)
  have hu : u = u.1 • e + (0, u.2) := by ext <;> simp [e]
  have hv : v = v.1 • e + (0, v.2) := by ext <;> simp [e]
  have h₁ : D u v = u.1 * D e v + D (0, u.2) v := by
    conv => lhs; rw [hu]
    rw [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul]
  have h₂ : D e v = v.1 * D e e + D (0, v.2) e := by
    rw [show D e v = D v e from hs _ _]
    conv => lhs; rw [hv]
    rw [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul]
  rw [h₁, h₂]
  ring

private lemma smooth_height (h : SmoothRiemannianMetric 𝓘(ℝ, Space) Space) :
    ContDiff ℝ ∞ (normGradSqFun h Prod.fst) :=
  contMDiff_iff_contDiff.mp (normGradSqFun_contMDiff h contDiff_fst.contMDiff)

private def normal_form (h : SmoothRiemannianMetric 𝓘(ℝ, Space) Space) :
    NativeInwardOperator n :=
  let c := normGradSqFun h Prod.fst
  let V := chartModelBasis Space
  let a := chartInvGramOnE h 0
  let b := chartChristoffel h 0
  have ha (i j : Idx) : ContDiff ℝ ∞ (a i j) := by
    have he := chartInvGramOnE_contDiffOn h 0 i j
    rw [extChartAt_model_space_eq_id] at he
    exact contDiffOn_univ.mp he
  have hb (i j k : Idx) : ContDiff ℝ ∞ (b i j k) := by
    have he := chartChristoffel_contDiffOn_interior h 0 i j k
    rw [extChartAt_model_space_eq_id, PartialEquiv.refl_target, interior_univ] at he
    exact contDiffOn_univ.mp he
  have hc := smooth_height h
  have hn (z : Space) : c z ≠ 0 := (height_pos h z).ne'
  { I := (Idx × Idx) ⊕ (Idx × Idx)
    J := Idx × Idx × Idx
    enumI := inferInstance
    enumJ := inferInstance
    tangential := Sum.elim (fun p => (V p.1).2) (fun p => (V p.2).2)
    innerDir := Sum.elim (fun p => V p.2) (fun _ => (1, 0))
    driftDir := fun p => V p.2.2
    A := Sum.elim (fun p z => a p.1 p.2 z / c z)
      (fun p z => a p.1 p.2 z * (V p.1).1 / c z)
    B := fun p z => -(a p.1 p.2.1 z * b p.1 p.2.1 p.2.2 z) / c z
    smoothA := by
      rintro (⟨i, j⟩ | ⟨i, j⟩)
      · exact (ha i j).div hc hn
      · exact ((ha i j).mul contDiff_const).div hc hn
    smoothB := by
      rintro ⟨i, j, k⟩
      exact ((ha i j).mul (hb i j k)).neg.div hc hn }

private lemma normal_algebra {ι : Type} [Fintype ι]
    (a : ι → ι → ℝ) (b : ι → ι → ι → ℝ) (r p : ι → ℝ)
    (G A : ι → ι → ℝ) (B : ι → ℝ) (c d : ℝ) (hp : 0 < c)
    (hc : c = ∑ i, ∑ j, a i j * r j * r i)
    (hg : ∀ i j, G i j = r j * r i * d + A i j + r i * B j) :
    (∑ i, ∑ j, a i j * (G i j - ∑ k, b i j k * p k)) / c =
      d + ((∑ i, ∑ j, a i j / c * A i j) + ∑ i, ∑ j, a i j * r i / c * B j) +
      ∑ i, ∑ j, ∑ k, -(a i j * b i j k) / c * p k := by
  have hd : d = ∑ i, ∑ j, a i j * r j * r i * d / c := by
    simp only [← Finset.sum_mul] at hc
    simp only [← Finset.sum_div, ← Finset.sum_mul, ← hc]
    exact (mul_div_cancel_left₀ d hp.ne').symm
  conv_rhs =>
    lhs
    lhs
    rw [hd]
  simp only [Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : (∑ k, -(a i j * b i j k) / c * p k) =
      -(a i j / c) * ∑ k, b i j k * p k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [he, hg]
  ring

/-- Divide the actual Laplacian by the squared gradient of height and split
each chart basis vector into its normal and tangential parts. -/
theorem native_inward_normal (n : ℕ) : nativeInwardNormalContract n := by
  intro h
  refine ⟨smooth_height h, height_pos h, normal_form h, ?_⟩
  intro f z hf
  let V := chartModelBasis (ℝ × EuclideanSpace ℝ (Fin n))
  let D := fderiv ℝ (fderiv ℝ f) z
  let e : ℝ × EuclideanSpace ℝ (Fin n) := (1, 0)
  have he := normal_algebra (fun i j => chartInvGramOnE h 0 i j z)
    (fun i j k => chartChristoffel h 0 i j k z) (fun i => (V i).1)
    (fun i => fderiv ℝ f z (V i)) (fun i j => D (V i) (V j))
    (fun i j => D (0, (V i).2) (V j)) (fun j => D (0, (V j).2) e)
    _ (D e e) (height_pos h z) (normal_sum h z) (fun i j => split_second f z hf (V i) (V j))
  rw [coordinate_operator h f z hf]
  dsimp only [nativeInwardApply, normal_form]
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr]
  exact he

end DifferentialGeometry.PDE.RicciFlow
end
