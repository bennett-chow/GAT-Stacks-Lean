/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.CoframeAtlas
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Sections

/-! # Flatness of the connection induced by a coframe atlas

Parallel local frame vectors are extended with a smooth cutoff. Their covariant
derivatives vanish near the chosen point, so the actual curvature operator
vanishes. In particular finite orthogonal transition data produces a smooth,
metric-compatible flat connection.
-/

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace FiberBundle.SmoothCoframeAtlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [IsContMDiffRiemannianBundle I ∞ F V] [ContMDiffVectorBundle ∞ F V I]
  {ι : Type*} (A : SmoothCoframeAtlas I F V ι)

omit [ContMDiffVectorBundle ∞ F V I] in
/-- Every fiber vector extends to a globally smooth section which is parallel
near the point. The extension is constructed using a cutoff of a local frame. -/
theorem exists_smooth_section_parallel_near
    (hA : A.HasLocallyConstantTransitions) (x : M) (v : V x) :
    ∃ σ : ∀ y, V y, ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% σ) ∧ σ x = v ∧
      ∀ᶠ y in 𝓝 x, A.covariantDerivative σ y = 0 := by
  obtain ⟨i, hi⟩ := A.exists_mem x
  obtain ⟨χ, _, hχ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp
      ((A.isOpen_domain i).mem_nhds hi)
  let τ : ∀ y, V y := fun y => (A.coframe i y).symm (A.coframe i x v)
  let σ : ∀ y, V y := (χ : M → ℝ) • τ
  have hs : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (T% σ) :=
    χ.contMDiff.contMDiffOn.smul_section_of_tsupport (A.isOpen_domain i) hχ (A.smooth i _)
  refine ⟨σ, hs, ?_, ?_⟩
  · change χ x • (A.coframe i x).symm (A.coframe i x v) = v
    simp
  · filter_upwards [χ.eventuallyEq_one.eventuallyEq_nhds,
      (A.isOpen_domain i).mem_nhds hi] with y hχy hy
    have ht : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% τ) y :=
      ((A.smooth i _).contMDiffAt ((A.isOpen_domain i).mem_nhds hy)).mdifferentiableAt
        (by simp)
    have heq : ∀ᶠ z in 𝓝 y, σ z = τ z := by
      filter_upwards [hχy] with z hz
      change χ z • τ z = τ z
      simp only [hz, Pi.one_apply, one_smul]
    rw [A.covariantDerivative.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      ((hs y).mdifferentiableAt (by simp)) ht univ_mem heq]
    exact A.covariantDerivative_frame_eq_zero hA i _ hy

variable [CompleteSpace E] [BoundarylessManifold I M]

/-- The curvature of the constructed smooth connection is zero. -/
theorem riemannOp_covariantDerivative_eq_zero (hA : A.HasLocallyConstantTransitions)
    (x : M) :
    letI := A.contMDiffCovariantDerivative hA
    riemannOp A.covariantDerivative x = 0 := by
  let := A.contMDiffCovariantDerivative hA
  ext u v w
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x u
  obtain ⟨Y, hY⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x v
  obtain ⟨σ, hσ, hσx, hDσ⟩ := A.exists_smooth_section_parallel_near hA x w
  have hσ' : ContMDiff I (I.prod 𝓘(ℝ, F)) ((∞ : ℕ∞ω) + 1) (T% σ) := by
    simpa using hσ
  have hz (Z : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) :
      A.covariantDerivative (fun y => A.covariantDerivative σ y (Z y)) x = 0 := by
    have heq : ∀ᶠ y in 𝓝 x, A.covariantDerivative σ y (Z y) = (0 : V y) := by
      filter_upwards [hDσ] with y hy
      rw [hy, zero_apply]
    have hd := covApply_mdifferentiableAt_local
      (cov := A.covariantDerivative) (x := x)
      (Z.contMDiff.mdifferentiableAt (by simp)) hσ'
    exact (A.covariantDerivative.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hd (mdifferentiableAt_zeroSection ..) univ_mem heq).trans
        (A.covariantDerivative.isCovariantDerivativeOnUniv.zero)
  rw [← hX, ← hY, ← hσx,
    riemannOp_apply_smooth A.covariantDerivative X.contMDiff Y.contMDiff hσ]
  change A.covariantDerivative (fun y => A.covariantDerivative σ y (Y y)) x (X x) -
      A.covariantDerivative (fun y => A.covariantDerivative σ y (X y)) x (Y x) -
      A.covariantDerivative σ x (VectorField.mlieBracket I X Y x) = 0
  rw [hz Y, hz X, hDσ.self_of_nhds]
  simp

/-- Finite orthogonal transition data yields an actual smooth flat metric
connection; all three properties refer to the same constructed connection. -/
theorem exists_flat_metric_connection_of_finite
    (K : Subgroup (F ≃ₗᵢ[ℝ] F)) (hK : (K : Set (F ≃ₗᵢ[ℝ] F)).Finite)
    (htrans : ∀ i j x, x ∈ A.domain i → x ∈ A.domain j →
      (A.coframe i x).symm.trans (A.coframe j x) ∈ K) :
    ∃ D : CovariantDerivative I F V,
      ∃ hD : CovariantDerivative.ContMDiffCovariantDerivative D ∞,
        letI := hD
        D.IsMetricCompatible ∧ (∀ x, riemannOp D x = 0) ∧
        ∀ i v x, x ∈ A.domain i → D (fun y => (A.coframe i y).symm v) x = 0 := by
  have hA := A.hasLocallyConstantTransitions_of_finite K hK htrans
  refine ⟨A.covariantDerivative, A.contMDiffCovariantDerivative hA,
    A.isMetricCompatible_covariantDerivative, ?_, ?_⟩
  · exact A.riemannOp_covariantDerivative_eq_zero hA
  · intro i v x hx
    exact A.covariantDerivative_frame_eq_zero hA i v hx

end FiberBundle.SmoothCoframeAtlas
