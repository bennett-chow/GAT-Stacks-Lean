/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Frame
import DifferentialGeometry.Geometry.Comparison.Variation.Jacobi.Coordinates
import DifferentialGeometry.Geometry.Exponential.NormalCoordinates.Frame
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Parallel transport along a locally smooth curve

An existing full parallel frame transports each prescribed initial vector on
the whole closed segment. Basis coordinates also cover zero dimension.
-/
noncomputable section
open Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.Variation
open CovariantDerivativeAlong
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Parallel transport of a prescribed initial vector exists on the entire
closed segment when the curve is C² on an open neighborhood of that segment. -/
theorem exists_parallel_transport_on_Icc_of_contMDiffOn
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) {U : Set ℝ} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ U)
    (hU : IsOpen U) (hab : a ≤ b) (hseg : Icc a b ⊆ U)
    (v₀ : TangentSpace I (γ a)) :
    ∃ P : ∀ t : ℝ, TangentSpace I (γ t), P a = v₀ ∧
      (∀ t ∈ Icc a b, DifferentiableAt ℝ (chartRepAt (I := I) γ P t) t) ∧
      (∀ t ∈ Icc a b, covDerivAlong (I := I) g γ P t = 0) := by
  classical
  obtain ⟨basis, hbasis⟩ := Tensor0SBundle.exists_orthonormal_basis (I := I) g (γ a)
  obtain ⟨F, hF0, hFdiff, hFpar, _⟩ :=
    exists_parallel_frame_on_Icc (I := I) g γ hγ hU hab hseg basis hbasis
  let P : ∀ t, TangentSpace I (γ t) := fun t => ∑ i, basis.repr v₀ i • F i t
  have hdiff (t : ℝ) (ht : t ∈ Icc a b) :
      DifferentiableAt ℝ (chartRepAt (I := I) γ P t) t := by
    change DifferentiableAt ℝ
      (chartRepAt (I := I) γ (fun u => ∑ i, basis.repr v₀ i • F i u) t) t
    rw [chartRepAt_sum]
    apply DifferentiableAt.fun_sum
    intro i _
    rw [chartRepAt_smul]
    exact (hFdiff i t ht).const_smul _
  refine ⟨P, ?_, hdiff, ?_⟩
  · change (∑ i, basis.repr v₀ i • F i a) = v₀
    simp only [hF0]
    exact basis.sum_repr v₀
  · intro t ht
    change covDerivAlong (I := I) g γ
      (fun u => ∑ i, basis.repr v₀ i • F i u) t = 0
    rw [covDerivAlong_sum]
    · simp only [covDerivAlong_smul, hFpar _ t ht, smul_zero, Finset.sum_const_zero]
    · intro i _
      rw [chartRepAt_smul]
      exact (hFdiff i t ht).const_smul _

end DifferentialGeometry.Geometry.Riemannian.Variation
end

/-! # Metric preservation for locally defined parallel fields

The curve need only be C¹ near the closed interval. The actual metric pairing
of two parallel fields is constant, including in dimension zero.
-/
noncomputable section
open Set Manifold Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.Variation
open CovariantDerivativeAlong
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Two fields parallel on a closed interval preserve their metric pairing. -/
theorem inner_parallel_fields_eq_on_Icc
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    {U : Set ℝ} {a b : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ U)
    (hU : IsOpen U) (hseg : Icc a b ⊆ U)
    (P Q : ∀ t : ℝ, TangentSpace I (γ t))
    (hPdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ (chartRepAt (I := I) γ P t) t)
    (hQdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ (chartRepAt (I := I) γ Q t) t)
    (hPpar : ∀ t ∈ Icc a b, covDerivAlong (I := I) g γ P t = 0)
    (hQpar : ∀ t ∈ Icc a b, covDerivAlong (I := I) g γ Q t = 0)
    {t : ℝ} (ht : t ∈ Icc a b) :
    g.inner (γ t) (P t) (Q t) = g.inner (γ a) (P a) (Q a) := by
  have hd (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt (fun z => g.inner (γ z) (P z) (Q z)) 0 s := by
    simpa only [hQpar s hs, map_zero] using
      parInner_deriv (I := I) le_rfl g γ P Q s
        ((hγ s (hseg hs)).contMDiffAt (hU.mem_nhds (hseg hs)))
        (hPdiff s hs) (hQdiff s hs) (hPpar s hs)
  exact constant_of_has_deriv_right_zero
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Set.mem_Icc_of_Ico hs)).hasDerivWithinAt) t ht

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The metric distance between two parallel fields is constant. -/
theorem norm_parallel_fields_sub_eq_on_Icc
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    {U : Set ℝ} {a b : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ U)
    (hU : IsOpen U) (hseg : Icc a b ⊆ U)
    (P Q : ∀ t : ℝ, TangentSpace I (γ t))
    (hPdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ (chartRepAt (I := I) γ P t) t)
    (hQdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ (chartRepAt (I := I) γ Q t) t)
    (hPpar : ∀ t ∈ Icc a b, covDerivAlong (I := I) g γ P t = 0)
    (hQpar : ∀ t ∈ Icc a b, covDerivAlong (I := I) g γ Q t = 0)
    {t : ℝ} (ht : t ∈ Icc a b) :
    Real.sqrt (g.inner (γ t) (P t - Q t) (P t - Q t)) =
      Real.sqrt (g.inner (γ a) (P a - Q a) (P a - Q a)) := by
  have hPP := inner_parallel_fields_eq_on_Icc g γ hγ hU hseg
    P P hPdiff hPdiff hPpar hPpar ht
  have hPQ := inner_parallel_fields_eq_on_Icc g γ hγ hU hseg
    P Q hPdiff hQdiff hPpar hQpar ht
  have hQP := inner_parallel_fields_eq_on_Icc g γ hγ hU hseg
    Q P hQdiff hPdiff hQpar hPpar ht
  have hQQ := inner_parallel_fields_eq_on_Icc g γ hγ hU hseg
    Q Q hQdiff hQdiff hQpar hQpar ht
  simp only [map_sub, sub_apply, hPP, hPQ, hQP, hQQ]

end DifferentialGeometry.Geometry.Riemannian.Variation
end

/-! # A single orthogonal endpoint map for local parallel transport -/
noncomputable section
open Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.Variation
open CovariantDerivativeAlong NormalCoordinates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A locally C² curve determines one orthogonal map between the endpoint
normal frames before any initial vector is prescribed. -/
theorem exists_parallel_transport_isometry_on_Icc_of_contMDiffOn
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) {U : Set ℝ} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I (2 : ℕ∞) γ U)
    (hU : IsOpen U) (hab : a ≤ b) (hseg : Icc a b ⊆ U) :
    ∃ A : E ≃ₗᵢ[ℝ] E, ∀ w : E,
      ∃ P : ∀ t : ℝ, TangentSpace I (γ t),
        P a = normalFrame g (γ a) w ∧
        (∀ t ∈ Icc a b, DifferentiableAt ℝ (chartRepAt (I := I) γ P t) t) ∧
        (∀ t ∈ Icc a b, covDerivAlong (I := I) g γ P t = 0) ∧
        P b = normalFrame g (γ b) (A w) := by
  classical
  let e := stdOrthonormalBasis ℝ E
  let Ex := normalFrame g (γ a)
  let Ey := normalFrame g (γ b)
  have hON : ∀ i j, g.inner (γ a) (Ex (e i)) (Ex (e j)) =
      if i = j then (1 : ℝ) else 0 := by
    intro i j
    rw [normalFrame_inner]
    exact e.inner_eq_ite i j
  obtain ⟨F, hF0, hFdiff, hFpar, hFON⟩ :=
    exists_parallel_frame_on_Icc g γ hγ hU hab hseg (fun i => Ex (e i)) hON
  let v := fun i => Ey.symm (F i b)
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [← normalFrame_inner g (γ b) (v i) (v j)]
    simpa only [v, Ey, ContinuousLinearEquiv.apply_symm_apply] using
      hFON b ⟨hab, le_rfl⟩ i j
  let L := e.toBasis.constr ℝ v
  have hL : Orthonormal ℝ (L ∘ e.toBasis) := by
    simpa only [L, Function.comp_def, Module.Basis.constr_basis] using hv
  let J := L.isometryOfOrthonormal e.orthonormal hL
  have hsurj : Function.Surjective J :=
    LinearMap.surjective_of_injective J.injective
  let A := LinearIsometryEquiv.ofSurjective J hsurj
  refine ⟨A, ?_⟩
  intro w
  let P : ∀ t, TangentSpace I (γ t) := fun t => ∑ i, e.toBasis.repr w i • F i t
  have hdiff (t : ℝ) (ht : t ∈ Icc a b) :
      DifferentiableAt ℝ (chartRepAt (I := I) γ P t) t := by
    change DifferentiableAt ℝ
      (chartRepAt (I := I) γ (fun u => ∑ i, e.toBasis.repr w i • F i u) t) t
    rw [chartRepAt_sum]
    apply DifferentiableAt.fun_sum
    intro i _
    rw [chartRepAt_smul]
    exact (hFdiff i t ht).const_smul _
  refine ⟨P, ?_, hdiff, ?_, ?_⟩
  · change (∑ i, e.toBasis.repr w i • F i a) = Ex w
    simp only [hF0, ← map_smul, ← map_sum]
    exact congrArg Ex (e.toBasis.sum_repr w)
  · intro t ht
    change covDerivAlong (I := I) g γ
      (fun u => ∑ i, e.toBasis.repr w i • F i u) t = 0
    rw [covDerivAlong_sum]
    · simp only [covDerivAlong_smul, hFpar _ t ht, smul_zero, Finset.sum_const_zero]
    · intro i _
      rw [chartRepAt_smul]
      exact (hFdiff i t ht).const_smul _
  · change (∑ i, e.toBasis.repr w i • F i b) = Ey (L w)
    rw [Module.Basis.constr_apply_fintype, map_sum]
    simp only [Module.Basis.equivFun_apply, map_smul, v,
      ContinuousLinearEquiv.apply_symm_apply]

end DifferentialGeometry.Geometry.Riemannian.Variation
end

/-! # Uniqueness on the actual local curve

The same initial value determines a parallel field on the closed interval;
the endpoint normal-frame isometry is therefore unique.

Source: Chow--Jiang--Naber, Chapter6,
c:reifenberg:intrinsic_full_old_mass, working revision V201.
-/

noncomputable section
open Set Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Riemannian.Variation
open CovariantDerivativeAlong NormalCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Parallel fields on a locally C1 curve agree throughout the closed interval
when their initial values agree. Neither global curve regularity nor positive
dimension is required. -/
theorem parallel_fields_eq_of_initial_eq_on_Icc
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    {U : Set ℝ} {a b : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ U)
    (hU : IsOpen U) (hseg : Icc a b ⊆ U)
    (P Q : ∀ t : ℝ, TangentSpace I (γ t))
    (hPdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ (chartRepAt (I := I) γ P t) t)
    (hQdiff : ∀ t ∈ Icc a b, DifferentiableAt ℝ (chartRepAt (I := I) γ Q t) t)
    (hPpar : ∀ t ∈ Icc a b, covDerivAlong (I := I) g γ P t = 0)
    (hQpar : ∀ t ∈ Icc a b, covDerivAlong (I := I) g γ Q t = 0)
    (hinit : P a = Q a) {t : ℝ} (ht : t ∈ Icc a b) : P t = Q t := by
  have hnorm := norm_parallel_fields_sub_eq_on_Icc g γ hγ hU hseg
    P Q hPdiff hQdiff hPpar hQpar ht
  rw [hinit, sub_self, map_zero, Real.sqrt_zero] at hnorm
  apply sub_eq_zero.mp
  by_contra hn
  exact (ne_of_gt (Real.sqrt_pos.mpr (g.pos (γ t) (P t - Q t) hn))) hnorm

end DifferentialGeometry.Geometry.Riemannian.Variation
end

noncomputable section
open Set Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.Variation
open CovariantDerivativeAlong NormalCoordinates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The isometry between endpoint normal frames is uniquely determined by its
actual parallel-field provenance on one locally C1 curve. -/
theorem parallel_transport_isometry_eq_of_local_provenance
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    {U : Set ℝ} {a b : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ U)
    (hU : IsOpen U) (hab : a ≤ b) (hseg : Icc a b ⊆ U)
    (A B : E ≃ₗᵢ[ℝ] E)
    (hA : ∀ w : E, ∃ P : ∀ t : ℝ, TangentSpace I (γ t),
      P a = normalFrame g (γ a) w ∧
      (∀ t ∈ Icc a b, DifferentiableAt ℝ (chartRepAt (I := I) γ P t) t) ∧
      (∀ t ∈ Icc a b, covDerivAlong (I := I) g γ P t = 0) ∧
      P b = normalFrame g (γ b) (A w))
    (hB : ∀ w : E, ∃ P : ∀ t : ℝ, TangentSpace I (γ t),
      P a = normalFrame g (γ a) w ∧
      (∀ t ∈ Icc a b, DifferentiableAt ℝ (chartRepAt (I := I) γ P t) t) ∧
      (∀ t ∈ Icc a b, covDerivAlong (I := I) g γ P t = 0) ∧
      P b = normalFrame g (γ b) (B w)) : A = B := by
  ext w
  obtain ⟨P, hP0, hPd, hPp, hP1⟩ := hA w
  obtain ⟨Q, hQ0, hQd, hQp, hQ1⟩ := hB w
  have h := parallel_fields_eq_of_initial_eq_on_Icc g γ hγ hU hseg
    P Q hPd hQd hPp hQp (hP0.trans hQ0.symm) (right_mem_Icc.mpr hab)
  exact (normalFrame g (γ b)).injective (hP1.symm.trans (h.trans hQ1))

end DifferentialGeometry.Geometry.Riemannian.Variation
end
