/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.ScalingRootCurvature

/-! Curvature of the genuine binary Hermitian metric. -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry ComplexManifold
open scoped TensorProduct ContDiff Manifold Topology BigOperators
open DifferentialGeometry.ComplexDifferential
open GlobalHermitianTensorPower GlobalHermitianTensorMetric
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
open HermitianCurvatureGeometry
open FCapacityPotentialRicciFlowProof FCapacityReferenceVolumeRicciProof
namespace HermitianCurvatureCandidates
universe uE uM uV uW uA
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
/-- The real smooth structure inherited from the given complex manifold. -/
local instance : IsManifold 𝓘(ℝ, E) ∞ M := HermitianCurvatureGeometry.compatibleRealIsManifold
variable {V : M → Type uV} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)]
  {W : M → Type uW} [TopologicalSpace (TotalSpace ℂ W)]
  [∀ x, TopologicalSpace (W x)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℂ (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (W x)]
  [FiberBundle ℂ W] [VectorBundle ℂ ℂ W] [VectorBundle ℝ ℂ W]
  [ContMDiffVectorBundle ∞ ℂ W 𝓘(ℂ, E)]

variable {A : M → Type uA} [TopologicalSpace (TotalSpace ℂ A)]
  [∀ x, TopologicalSpace (A x)] [∀ x, AddCommGroup (A x)]
  [∀ x, Module ℂ (A x)] [∀ x, Module ℝ (A x)]
  [∀ x, IsScalarTower ℝ ℂ (A x)]
  [FiberBundle ℂ A] [VectorBundle ℂ ℂ A] [VectorBundle ℝ ℂ A]
  [ContMDiffVectorBundle ∞ ℂ A 𝓘(ℂ, E)]

variable (φ : ∀ x, (V x ⊗[ℂ] W x) ≃ₗ[ℂ] A x)
  (h : LineMetric (E := E) (V := V)) (k : LineMetric (E := E) (V := W))
  (target : LineMetric (E := E) (V := A))

/-- The ratio on the actual binary factorization uses the original frame norms. -/
def binaryFactorRatio (x : M) : ℝ :=
  let e := extendedLineCoordinate (trivializationAt ℂ V x) x
  let f := extendedLineCoordinate (trivializationAt ℂ W x) x
  target.inner x (φ x (e.symm 1 ⊗ₜ[ℂ] f.symm 1))
    (φ x (e.symm 1 ⊗ₜ[ℂ] f.symm 1)) /
      (h.inner x (e.symm 1) (e.symm 1) * k.inner x (f.symm 1) (f.symm 1))

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] [ContMDiffVectorBundle ∞ ℂ W 𝓘(ℂ, E)]
  [VectorBundle ℂ ℂ A] [ContMDiffVectorBundle ∞ ℂ A 𝓘(ℂ, E)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (W x)]
  [∀ x, IsScalarTower ℝ ℂ (A x)] in
/-- The actual binary-factor metric ratio is strictly positive. -/
theorem binaryFactorRatio_pos (x : M) : 0 < binaryFactorRatio φ h k target x := by
  let e := extendedLineCoordinate (trivializationAt ℂ V x) x
  let f := extendedLineCoordinate (trivializationAt ℂ W x) x
  have hn : e.symm 1 ⊗ₜ[ℂ] f.symm 1 ≠ 0 := by
    intro he
    have hc : (1 : ℂ) = 0 := by
      calc
        1 = binaryCoordinate e f (e.symm 1 ⊗ₜ[ℂ] f.symm 1) := by
          rw [binaryCoordinate_tmul, e.apply_symm_apply, f.apply_symm_apply, one_mul]
        _ = binaryCoordinate e f 0 := congrArg (fun u => binaryCoordinate e f u) he
        _ = 0 := (binaryCoordinate e f).map_zero
    exact one_ne_zero hc
  exact div_pos (target.pos x _ ((φ x).map_ne_zero_iff.mpr hn))
    (mul_pos (h.pos x _ (by simp)) (k.pos x _ (by simp)))

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] [ContMDiffVectorBundle ∞ ℂ W 𝓘(ℂ, E)]
  [VectorBundle ℂ ℂ A] [ContMDiffVectorBundle ∞ ℂ A 𝓘(ℂ, E)] in
/-- The original complex pairings determine the binary ratio exactly. -/
theorem binaryFactorRatio_pair (hh : IsHermitian h) (hk : IsHermitian k)
    (ht : IsHermitian target) (x : M) (v v' : V x) (w w' : W x) :
    complexPair (target.inner x) (φ x (v ⊗ₜ[ℂ] w)) (φ x (v' ⊗ₜ[ℂ] w')) =
      (binaryFactorRatio φ h k target x : ℂ) *
        (complexPair (h.inner x) v v' * complexPair (k.inner x) w w') := by
  let e := extendedLineCoordinate (trivializationAt ℂ V x) x
  let f := extendedLineCoordinate (trivializationAt ℂ W x) x
  let b := binaryCoordinate e f
  let d := (φ x).symm.trans b
  have hframe : d.symm 1 = φ x (e.symm 1 ⊗ₜ[ℂ] f.symm 1) := by
    apply d.injective
    rw [d.apply_symm_apply]
    change (1 : ℂ) = b ((φ x).symm (φ x _))
    rw [(φ x).symm_apply_apply]
    simp [b, binaryCoordinate_tmul]
  have hhq : (h.inner x (e.symm 1) (e.symm 1) : ℂ) ≠ 0 := by
    exact_mod_cast (h.pos x _ (by simp)).ne'
  have hkq : (k.inner x (f.symm 1) (f.symm 1) : ℂ) ≠ 0 := by
    exact_mod_cast (k.pos x _ (by simp)).ne'
  rw [complexPair_coordinate target ht x d, hframe]
  simp only [d, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, b,
    binaryCoordinate_tmul, complexPair_coordinate h hh x e,
    complexPair_coordinate k hk x f, star_mul]
  change _ = ((target.inner x (φ x (e.symm 1 ⊗ₜ[ℂ] f.symm 1))
    (φ x (e.symm 1 ⊗ₜ[ℂ] f.symm 1)) /
    (h.inner x (e.symm 1) (e.symm 1) * k.inner x (f.symm 1) (f.symm 1)) : ℝ) : ℂ) * _
  rw [Complex.ofReal_div, Complex.ofReal_mul]
  field_simp

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, E)] [ContMDiffVectorBundle ∞ ℂ W 𝓘(ℂ, E)]
  [VectorBundle ℂ ℂ A] [ContMDiffVectorBundle ∞ ℂ A 𝓘(ℂ, E)] in
/-- Every pair of nonzero local frames computes this same ratio. -/
theorem binaryFactorRatio_frame (hh : IsHermitian h) (hk : IsHermitian k)
    (ht : IsHermitian target) (x : M) (v : V x) (w : W x) (hv : v ≠ 0) (hw : w ≠ 0) :
    binaryFactorRatio φ h k target x =
      target.inner x (φ x (v ⊗ₜ[ℂ] w)) (φ x (v ⊗ₜ[ℂ] w)) /
        (h.inner x v v * k.inner x w w) := by
  have he := binaryFactorRatio_pair φ h k target hh hk ht x v v w w
  simp only [complexPair_diagonal target ht, complexPair_diagonal h hh,
    complexPair_diagonal k hk, ← Complex.ofReal_mul] at he
  rw [eq_div_iff (mul_pos (h.pos x v hv) (k.pos x w hw)).ne']
  exact (congrArg Complex.re he).symm
end HermitianCurvatureCandidates
