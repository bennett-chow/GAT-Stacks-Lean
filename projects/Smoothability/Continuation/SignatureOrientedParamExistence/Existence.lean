import Continuation.SignatureOrientedSimplex.OrientedBall
import Continuation.SignatureOrientedParamExistence.PositiveChart

/-! Centered positive parameters containing the whole affine model simplex. -/
noncomputable section
open Set Metric Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry

namespace IndexTheory.DeRham

private theorem norm_tauMap_le {m : ℕ} {x : Fin (m + 1) → ℝ}
    (hx : x ∈ stdSimplexAff (m + 1)) : ‖tauMap (m + 1) x‖ ≤ (m : ℝ) + 1 := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hi : x i ≤ 1 := (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2
  rw [Real.norm_eq_abs, abs_le]
  change -((m : ℝ) + 1) ≤ (((m + 1 : ℕ) : ℝ) + 1) * x i - 1 ∧
    (((m + 1 : ℕ) : ℝ) + 1) * x i - 1 ≤ (m : ℝ) + 1
  simp only [Nat.cast_add, Nat.cast_one]
  have hlo := mul_nonneg (by positivity : 0 ≤ (m : ℝ) + 1 + 1) (hx.1 i)
  have hhi := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (m : ℝ) + 1 + 1)
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) m]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- An actual affine coordinate expression on the domain of a positive parameter. -/
structure OrientedBallParam.IsAffineInChart {m : ℕ} {o : ManifoldOrientation I M (m + 1)}
    (ψ : OrientedBallParam m o) (p : M) (A : (Fin (m + 1) → ℝ) ≃L[ℝ] E) : Prop where
  mapsTo_source : MapsTo ψ.toFun ψ.domain (extChartAt I p).source
  coordinate_eq : ∀ y ∈ ψ.domain, extChartAt I p (ψ.toFun y) = A y + extChartAt I p p

/-- A centered positive parameter at an interior point. Its domain contains a closed
ball of radius m+1. This contains the full affine simplex and the unit ball. -/
theorem exists_affine_orientedBallParam_of_isInteriorPoint {m : ℕ}
    (o : ManifoldOrientation I M (m + 1)) (p : M) (hp : I.IsInteriorPoint p) :
    ∃ (ψ : OrientedBallParam m o) (A : (Fin (m + 1) → ℝ) ≃L[ℝ] E),
      ψ.toFun 0 = p ∧ Metric.closedBall (0 : Fin (m + 1) → ℝ) ((m : ℝ) + 1) ⊆ ψ.domain ∧
      ψ.IsAffineInChart p A := by
  obtain ⟨c, B, h0c, hcp, hc, hsrc, hcoord⟩ :=
    Topology.exists_centered_positive_affineChart_of_isInteriorPoint o p hp
  obtain ⟨ε, hε, hεc⟩ := Metric.mem_nhds_iff.mp (c.open_source.mem_nhds h0c)
  let a := ε / (2 * ((m : ℝ) + 2))
  have ha : 0 < a := div_pos hε (by positivity)
  let L := (LinearEquiv.smulOfNeZero ℝ (Fin (m + 1) → ℝ) a ha.ne').toContinuousLinearEquiv
  let F := L.toDiffeomorph.toPartialDiffeomorph.trans c
  have hbound : a * ((m : ℝ) + 1) < ε := by
    dsimp [a]
    rw [div_mul_eq_mul_div₀, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by linarith [Nat.cast_nonneg (α := ℝ) m]) hε
  have hbuffer : Metric.closedBall (0 : Fin (m + 1) → ℝ) ((m : ℝ) + 1) ⊆ F.source := by
    intro x hx
    refine ⟨mem_univ _, hεc ?_⟩
    change a • x ∈ Metric.ball 0 ε
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) ha.le).trans_lt hbound
  have hpos (x : Fin (m + 1) → ℝ) (hx : x ∈ F.source) :
      Orientation.map (Fin (m + 1))
        ((F.isLocalDiffeomorphAt _ _ ∞ hx).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv
        (Pi.basisFun ℝ (Fin (m + 1))).orientation = o.orientation (F x) := by
    let A : (Fin (m + 1) → ℝ) ≃L[ℝ] E :=
      (c.isLocalDiffeomorphAt _ _ ∞ hx.2).mfderivToContinuousLinearEquiv (by simp)
    have hd : ((F.isLocalDiffeomorphAt _ _ ∞ hx).mfderivToContinuousLinearEquiv
        (by simp)).toLinearEquiv = L.toLinearEquiv.trans A.toLinearEquiv := by
      ext v
      change mfderiv _ _ (c ∘ L) x v = mfderiv _ _ c (L x) (L v)
      erw [mfderiv_comp_apply (f := (L : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)))
        (g := (c : (Fin (m + 1) → ℝ) → M)) x (c.mdifferentiableAt (by simp) hx.2)
        ((L.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      change _ = mfderiv _ _ c (L x) (L v)
      rw [L.hasFDerivAt.fderiv]
      rfl
    have hL : Orientation.map (Fin (m + 1)) L.toLinearEquiv
        (Pi.basisFun ℝ (Fin (m + 1))).orientation =
        (Pi.basisFun ℝ (Fin (m + 1))).orientation := by
      apply (Orientation.map_eq_iff_det_pos _ _ (by simp)).mpr
      change 0 < LinearMap.det (a • (LinearMap.id : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)))
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
      exact pow_pos ha _
    erw [hd, DifferentialGeometry.orientation_map_trans, hL]
    exact hc (L x) hx.2
  refine ⟨{
    domain := F.source
    isOpen_domain := F.open_source
    closedBall_subset := (Metric.closedBall_subset_closedBall
      (le_add_of_nonneg_left (Nat.cast_nonneg m))).trans hbuffer
    tauMap_mem := fun x hx => hbuffer (mem_closedBall_zero_iff.mpr (norm_tauMap_le hx))
    toFun := F
    contMDiffOn := F.contMDiffOn_toFun
    injOn := F.toPartialEquiv.injOn
    isOpen_image := fun U hU hUo => F.toOpenPartialHomeomorph.isOpen_image_of_subset_source hUo hU
    orientation_eq := fun x hx => ⟨
      (F.isLocalDiffeomorphAt _ _ ∞ hx).mfderivToContinuousLinearEquiv (by simp),
      (fun _ => rfl), hpos x hx⟩
  }, L.trans B, ?_, hbuffer, ?_⟩
  · change c (L 0) = p
    rw [map_zero, hcp]
  · exact ⟨fun _ hy => hsrc hy.2, fun y hy => hcoord (L y) hy.2⟩

/-- A centered positive parameter at an interior point. Its domain contains a closed
ball of radius m+1. This contains the full affine simplex and the unit ball. -/
theorem exists_orientedBallParam_of_isInteriorPoint {m : ℕ} (o : ManifoldOrientation I M (m + 1))
    (p : M) (hp : I.IsInteriorPoint p) :
    ∃ ψ : OrientedBallParam m o, ψ.toFun 0 = p ∧
      Metric.closedBall (0 : Fin (m + 1) → ℝ) ((m : ℝ) + 1) ⊆ ψ.domain := by
  obtain ⟨ψ, _, hcenter, hball, _⟩ := exists_affine_orientedBallParam_of_isInteriorPoint o p hp
  exact ⟨ψ, hcenter, hball⟩

/-- Every point of a boundaryless oriented manifold has a centered positive parameter. -/
theorem exists_orientedBallParam [BoundarylessManifold I M] {m : ℕ}
    (o : ManifoldOrientation I M (m + 1)) (p : M) :
    ∃ ψ : OrientedBallParam m o, ψ.toFun 0 = p := by
  obtain ⟨ψ, hp, -⟩ := exists_orientedBallParam_of_isInteriorPoint o p
    BoundarylessManifold.isInteriorPoint
  exact ⟨ψ, hp⟩

end IndexTheory.DeRham
