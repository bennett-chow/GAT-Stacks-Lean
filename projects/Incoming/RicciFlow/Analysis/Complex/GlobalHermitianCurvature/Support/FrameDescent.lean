/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.OriginalContract

/-! Uncompiled proof candidates. Every lemma below has an actual proof body;
no theorem depending on an unresolved construction is claimed as proved. -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry ComplexManifold
open scoped TensorProduct ContDiff Manifold Topology BigOperators
open DifferentialGeometry.ComplexDifferential
open GlobalHermitianTensorPower GlobalHermitianTensorMetric
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
open HermitianCurvatureGeometry

namespace HermitianCurvatureCandidates

/-- The elementary scalar identity fixes the sign of a frame weight. -/
theorem weight_change {r r' : ℝ} {a : ℂ} (hr : 0 < r) (ha : a ≠ 0)
    (he : r' = Complex.normSq a * r) :
    -Real.log r' = -Real.log r - Real.log (Complex.normSq a) := by
  rw [he, Real.log_mul (Complex.normSq_pos.mpr ha).ne' hr.ne']
  ring

/-- The actual local weight curvature is invariant under a holomorphic frame multiplier. -/
theorem model_weight_descent {n : ℕ} {U : Set (Model n)} (hU : IsOpen U)
    {r r' : Model n → ℝ} {a : Model n → ℂ}
    (hr : ContDiffOn ℝ ∞ r U) (hpos : ∀ z ∈ U, 0 < r z)
    (ha : ContDiffOn ℂ ∞ a U) (hne : ∀ z ∈ U, a z ≠ 0)
    (hchange : ∀ z ∈ U, r' z = Complex.normSq (a z) * r z)
    {z : Model n} (hz : z ∈ U) :
    ddC (fun y => -Real.log (r' y)) z = ddC (fun y => -Real.log (r y)) z := by
  let ψ := fun y => -Real.log (r y)
  have hψ : ContDiffOn ℝ ∞ ψ U := (hr.log (fun y hy => (hpos y hy).ne')).neg
  have he : (fun y => -Real.log (r' y)) =ᶠ[𝓝 z]
      (fun y => -Real.log (weightedNorm a ψ y)) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    simp only [weightedNorm, ψ, neg_neg, Real.exp_log (hpos y hy),
      hchange y hy, mul_comm]
  rw [ddC_congr he]
  have hn := ddC_smul (-1) (fun y => Real.log (weightedNorm a ψ y)) z
  have hl := ddC_log_weightedNorm hU ha hψ hz (hne z hz)
  have heq : (-1 : ℝ) • (fun y => Real.log (weightedNorm a ψ y)) =
      (fun y => -Real.log (weightedNorm a ψ y)) := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, neg_one_mul]
  rw [heq] at hn
  rw [hl] at hn
  simpa only [neg_smul, one_smul, neg_neg] using hn

/-- A coordinate-independent algebraic weight law, before any choice of norm on a tensor. -/
theorem hermitian_norm_smul {X : Type*} [TopologicalSpace X] [AddCommGroup X]
    [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
    (b : X →L[ℝ] X →L[ℝ] ℝ) (hs : ∀ v w, b v w = b w v)
    (hJ : ∀ v w, b (Complex.I • v) (Complex.I • w) = b v w)
    (a : ℂ) (v : X) : b (a • v) (a • v) = Complex.normSq a * b v v := by
  have hv := metric_I_self b hs hJ v
  have ha : a • v = a.re • v + a.im • (Complex.I • v) := by
    conv_lhs => rw [← Complex.re_add_im a]
    rw [add_smul, mul_smul]
    congr 1
    · exact (RCLike.real_smul_eq_coe_smul (K := ℂ) a.re v).symm
    · exact (RCLike.real_smul_eq_coe_smul (K := ℂ) a.im (Complex.I • v)).symm
  rw [ha]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [hs v (Complex.I • v), hv, hJ v v]
  simp only [Complex.normSq_apply]
  ring

/-- Generic one-dimensional frame coefficients: no Hilbert-model identification. -/
theorem coordinate_coeff {X : Type*} [AddCommGroup X] [Module ℂ X]
    (q : X ≃ₗ[ℂ] ℂ) (e v : X) (he : e ≠ 0) :
    v = (q v / q e) • e := by
  apply q.injective
  have hqe : q e ≠ 0 := q.map_ne_zero_iff.mpr he
  simp only [map_smul, smul_eq_mul]
  exact (div_mul_cancel₀ (q v) hqe).symm

/-- Actual logarithmic frame descent on arbitrary rank-one fibres over a model chart.
The hypotheses are the input sections' actual coordinate maps, not curvature invariance. -/
theorem local_frame_weight_descent {n : ℕ} {U : Set (Model n)} (hU : IsOpen U)
    {X : Model n → Type*} [∀ z, TopologicalSpace (X z)]
    [∀ z, AddCommGroup (X z)] [∀ z, Module ℂ (X z)] [∀ z, Module ℝ (X z)]
    [∀ z, IsScalarTower ℝ ℂ (X z)]
    (b : ∀ z, X z →L[ℝ] X z →L[ℝ] ℝ)
    (hs : ∀ z v w, b z v w = b z w v)
    (hJ : ∀ z v w, b z (Complex.I • v) (Complex.I • w) = b z v w)
    (hpos : ∀ z v, v ≠ 0 → 0 < b z v v)
    (q : ∀ z, X z ≃ₗ[ℂ] ℂ) (e f : ∀ z, X z)
    (he : ∀ z ∈ U, e z ≠ 0) (hf : ∀ z ∈ U, f z ≠ 0)
    (hes : ContDiffOn ℂ ∞ (fun z => q z (e z)) U)
    (hfs : ContDiffOn ℂ ∞ (fun z => q z (f z)) U)
    (hb : ContDiffOn ℝ ∞ (fun z => b z (e z) (e z)) U)
    {z : Model n} (hz : z ∈ U) :
    ddC (fun y => -Real.log (b y (f y) (f y))) z =
      ddC (fun y => -Real.log (b y (e y) (e y))) z := by
  let a := fun y => q y (f y) / q y (e y)
  have hqe : ∀ y ∈ U, q y (e y) ≠ 0 :=
    fun y hy => (q y).map_ne_zero_iff.mpr (he y hy)
  have ha : ContDiffOn ℂ ∞ a U := hfs.div hes hqe
  have hna : ∀ y ∈ U, a y ≠ 0 := fun y hy =>
    div_ne_zero ((q y).map_ne_zero_iff.mpr (hf y hy)) (hqe y hy)
  apply model_weight_descent hU hb (fun y hy => hpos y _ (he y hy)) ha hna _ hz
  intro y hy
  conv_lhs => rw [coordinate_coeff (q y) (e y) (f y) (he y hy)]
  exact hermitian_norm_smul (b y) (hs y) (hJ y) (a y) (e y)
end HermitianCurvatureCandidates
