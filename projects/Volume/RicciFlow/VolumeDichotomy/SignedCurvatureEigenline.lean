/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedEigenSecondVariation
import RicciFlow.VolumeDichotomy.SignedEigenpairGerm

/-! # Top-eigenvalue second derivative along curves on the simple-top spectral patch -/
noncomputable section
open Filter DifferentialGeometry DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology BigOperators Matrix Matrix.Norms.Frobenius

namespace RicciFlow.VolumeDichotomy
/-- Near a positive rank-one matrix expressed in its principal basis, one
neighborhood gives both the analytic projector and a common lower bound for
the two gaps whenever the new matrix is also in principal coordinates. -/
theorem eventually_principal_top_gap_near_rank_one {a : ℝ} (ha : 0 < a) :
    ∀ᶠ A in 𝓝 (rankOneDiagonal a), A ∈ simpleTopProjectionDomain ∧
      ∀ μ : Fin 3 → ℝ, A = Matrix.diagonal μ → ∀ j : Fin 3, j ≠ 0 → a / 2 < μ 0 - μ j := by
  have gap (j : Fin 3) : ∀ᶠ A in 𝓝 (rankOneDiagonal a), j ≠ 0 → a / 2 < A 0 0 - A j j := by
    by_cases hj : j = 0
    · exact Eventually.of_forall fun _ h => False.elim (h hj)
    have h : Continuous (fun A : Matrix (Fin 3) (Fin 3) ℝ => A 0 0 - A j j) :=
      (continuous_id.matrix_elem 0 0).sub (continuous_id.matrix_elem j j)
    have hbase : a / 2 < rankOneDiagonal a 0 0 - rankOneDiagonal a j j := by
      fin_cases j <;> simp_all [rankOneDiagonal]
    exact (h.continuousAt.tendsto.eventually_const_lt hbase).mono fun _ hx _ => hx
  filter_upwards [isOpen_interior.mem_nhds (rankOneDiagonal_mem_simpleTopProjectionDomain ha),
    Filter.eventually_all.mpr gap] with A hA hgap
  refine ⟨hA,?_⟩
  rintro μ rfl j hj
  simpa using hgap j hj

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- For the genuine spectral top eigenvalue along a smooth curve, the
second derivative adds exactly twice the nonnegative off-diagonal gap sum.
Only the upper eigenvalue must be isolated. The projector germ supplies its
own smooth unit eigenvector and identifies its weighted transverse rotation. -/
theorem horizontal_top_eigenvalue_second_derivative
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (c : ℝ → M) (t : ℝ) (hc : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ c t)
    (b : Fin 3 → TangentSpace I (c t)) (G : PotentialSynchronousFrameAt g f (c t) b)
    (μ : Fin 3 → ℝ) (k : Fin 3)
    (hdiag : horizontalHodgeSectionalMatrix g G.horizontal (c t) = Matrix.diagonal μ)
    (hgap : ∀ j, j ≠ k → μ j < μ k)
    (hdom : horizontalHodgeSectionalMatrix g G.horizontal (c t) ∈ simpleTopProjectionDomain) :
    let A := fun s => horizontalHodgeSectionalMatrix g G.horizontal (c s)
    let K := ∑ j ∈ Finset.univ.erase k, (deriv (fun s => A s j k) t)^2 / (μ k - μ j)
    iteratedDeriv 2 (fun s => Matrix.trace (A s * topLineProjection (A s))) t =
      iteratedDeriv 2 (fun s => A s k k) t + 2*K ∧ 0 ≤ K ∧
      ∃ n : ℝ → Fin 3 → ℝ, (∀ j, ContDiffAt ℝ ∞ (fun s => n s j) t) ∧
        n t = (fun j => if j = k then 1 else 0) ∧
        (∀ᶠ s in 𝓝 t, (∑ j, (n s j)^2) = 1 ∧
          A s *ᵥ n s = Matrix.trace (A s * topLineProjection (A s)) • n s) ∧
        K = ∑ j ∈ Finset.univ.erase k, (μ k - μ j) * (deriv (fun s => n s j) t)^2 := by
  intro A K
  have hentry (i j : Fin 3) : ContDiffAt ℝ ∞ (fun s => A s i j) t := by
    have h := tensor0SField_eval_smooth_slots_contMDiffAt (metricRm04 g)
      ![G.horizontal (horizontalHodgePair i).1, G.horizontal (horizontalHodgePair i).2,
        G.horizontal (horizontalHodgePair j).2, G.horizontal (horizontalHodgePair j).1] (c t)
    exact contMDiffAt_iff_contDiffAt.mp (h.comp t hc)
  let ofCoefficients : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hcoeff : ContDiffAt ℝ ∞ (fun s i j => A s i j) t :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr (hentry i)
  have hA : ContDiffAt ℝ ∞ A t := ofCoefficients.contDiff.contDiffAt.comp t hcoeff
  obtain ⟨v,w,hv,hw,hv0,hw0,he⟩ :=
    exists_smooth_unit_top_eigenpair_germ k hA hdiag hgap hdom
  have hall : ∀ᶠ s in 𝓝 t, ∀ i, ∑ j, A s i j * v s j = w s * v s i :=
    he.mono fun _ hs i => congrFun hs.2.2 i
  have hd i j : HasDerivAt (fun s => A s i j) (deriv (fun s => A s i j) t) t :=
    ((hentry i j).differentiableAt (by simp)).hasDerivAt
  have hrot := eigenline_rotation_gap k hd
    (fun j => ((hv j).differentiableAt (by simp)).hasDerivAt)
    (hw.differentiableAt (by simp)).hasDerivAt hall hdiag hv0 hw0
  have hsum : (∑ j ∈ Finset.univ.erase k, (μ k - μ j) * (deriv (fun s => v s j) t)^2) = K := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjk := (Finset.mem_erase.mp hj).1
    rw [← hrot j hjk]
    field_simp [(sub_pos.mpr (hgap j hjk)).ne']
  have h2 := horizontal_eigenvalue_second_variation g f c t (hc.of_le (by simp)) b G v w μ k
    (fun j => (hv j).of_le (by simp)) (hw.of_le (by simp)) hall hdiag hv0 hw0
  rw [hsum] at h2
  refine ⟨?_,?_,v,hv,hv0,?_,hsum.symm⟩
  · have hwloc : (fun s => Matrix.trace (A s * topLineProjection (A s))) =ᶠ[𝓝 t] w :=
      he.mono fun _ hs => hs.1.symm
    exact (hwloc.iteratedDeriv_eq 2).trans h2
  · apply Finset.sum_nonneg
    intro j hj
    exact div_nonneg (sq_nonneg _) (sub_pos.mpr (hgap j (Finset.mem_erase.mp hj).1)).le
  · exact he.mono fun s hs => ⟨hs.2.1,hs.2.2.trans (congrArg (fun l : ℝ => l • v s) hs.1)⟩

end RicciFlow.VolumeDichotomy
