import RicciFlow.VolumeDichotomy.SectionalEvolutionFrameCharts
import RicciFlow.VolumeDichotomy.SectionalEvolutionHodgeProduct
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype

/-! Actual horizontal frames in a local three-factor times line chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Set DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Analysis.Convex
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

private theorem basis_of_metric_orthonormal
    {V : Type*} [oldNorm : NormedAddCommGroup V] [oldSpace : NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {r : ℕ} (D : MetricFiberData V)
    (hdim : Module.finrank ℝ V = r) (b : Fin r → V)
    (hb : ∀ i j, D.inner (b i) (b j) = if i = j then 1 else 0) :
    ∃ B : Module.Basis (Fin r) ℝ V, ∀ i, B i = b i := by
  let _ : NormedAddCommGroup V := D.toNormedAddCommGroupOfTopology
  let _ : InnerProductSpace ℝ V :=
    @MetricFiberData.toInnerProductSpaceOfTopology V oldNorm.toAddCommGroup oldSpace.toModule
      _ _ (by let _ : SeminormedAddCommGroup V := oldNorm.toSeminormedAddCommGroup
              let _ : NormedSpace ℝ V := oldSpace
              infer_instance) _ _ D
  have horth : Orthonormal ℝ b := by
    rw [orthonormal_iff_ite]
    intro i j
    change D.inner (b i) (b j) = _
    exact hb i j
  let B := basisOfLinearIndependentOfCardEqFinrank' b horth.linearIndependent
    (by simpa only [Fintype.card_fin] using hdim.symm)
  refine ⟨B, ?_⟩
  intro i
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' b horth.linearIndependent _) i

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} [I.Boundaryless] [J.Boundaryless]
  {N M : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M]

omit [FiniteDimensional ℝ F] [I.Boundaryless] [J.Boundaryless] [T2Space M] in
/-- In the product-to-ambient convention of the parallel-line splitting,
an ambient orthonormal frame with first vector the actual line normal pulls
back to an orthonormal basis of the three-factor and zero line components. -/
theorem exists_horizontal_factor_basis_of_adapted_frame
    (g : SmoothRiemannianMetric I N) (G : SmoothRiemannianMetric J M)
    (hdim : Module.finrank ℝ E = 3) (O : TopologicalSpace.Opens ℝ)
    (φ : N × O → M) (hφ : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J ∞ φ)
    (hprod : localPullMetric G φ hφ = g.prod ((euclideanMetric (E := ℝ)).restrictOpen O))
    (q : N × O) (b : Fin 4 → TangentSpace J (φ q))
    (hON : ∀ i j, G.inner (φ q) (b i) (b j) = if i = j then 1 else 0)
    (hnormal : mfderiv (I.prod 𝓘(ℝ, ℝ)) J φ q (0, 1) = b 0) :
    ∃ C : Module.Basis (Fin 3) ℝ (TangentSpace I q.1),
      OrthonormalBasisAt g q.1 C ∧
      ∀ i, mfderiv (I.prod 𝓘(ℝ, ℝ)) J φ q (C i, 0) = b i.succ := by
  let e := hφ.mfderivToContinuousLinearEquiv (by simp) q
  let a : Fin 4 → TangentSpace (I.prod 𝓘(ℝ, ℝ)) q := fun i => e.symm (b i)
  have he (v : TangentSpace (I.prod 𝓘(ℝ, ℝ)) q) :
      e v = mfderiv (I.prod 𝓘(ℝ, ℝ)) J φ q v := by
    rw [← hφ.mfderivToContinuousLinearEquiv_coe (by simp)]
    rfl
  have hmetric (v w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) q) :
      (g.prod ((euclideanMetric (E := ℝ)).restrictOpen O)).inner q v w =
        G.inner (φ q) (e v) (e w) := by
    rw [← hprod, localPullMetric_inner, he, he]
  have ha (i : Fin 4) : e (a i) = b i := e.apply_symm_apply (b i)
  have ha0 : a 0 = (0, 1) := by
    apply e.injective
    rw [ha, he, hnormal]
  have hsecond (i : Fin 3) : (a i.succ).2 = 0 := by
    have hh := hON 0 i.succ
    rw [ite_eq_right (Ne.symm (Fin.succ_ne_zero i))] at hh
    rw [← ha 0, ← ha i.succ, ← hmetric, ha0,
      SmoothRiemannianMetric.prod_inner] at hh
    simp only [map_zero, zero_apply, zero_add] at hh
    have hs : (a i.succ).2 = ((a i.succ).2 : ℝ) • (1 : ℝ) := by
      simp only [smul_eq_mul, mul_one]
    rw [hs, map_smul, smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_right
      (ne_of_gt (((euclideanMetric (E := ℝ)).restrictOpen O).pos q.2
        (1 : ℝ) (by norm_num : (1 : ℝ) ≠ 0)))
  let c : Fin 3 → TangentSpace I q.1 := fun i => (a i.succ).1
  have hac (i : Fin 3) : a i.succ = (c i, 0) := Prod.ext rfl (hsecond i)
  have hcON : ∀ i j, g.inner q.1 (c i) (c j) = if i = j then 1 else 0 := by
    intro i j
    have hh := hON i.succ j.succ
    rw [← ha i.succ, ← ha j.succ, ← hmetric, hac, hac,
      SmoothRiemannianMetric.prod_inner] at hh
    simpa only [map_zero, zero_apply, add_zero, Fin.succ_inj] using hh
  obtain ⟨C, hC⟩ := basis_of_metric_orthonormal (sectionalPointMetricData g q.1) hdim c hcON
  refine ⟨C, ?_, ?_⟩
  · intro i j
    change g.inner q.1 (C i) (C j) = _
    rw [hC, hC]
    exact hcON i j
  · intro i
    rw [hC, ← hac, ← he, ha]

omit [J.Boundaryless] in
/-- The limiting horizontal minimum is the intrinsic three-factor minimum,
independently of which adapted ambient orthonormal frame was extracted. -/
theorem minimumRayleigh_adapted_frame_eq_threeFactor_least
    (g : SmoothRiemannianMetric I N) (G : SmoothRiemannianMetric J M)
    (hdim : Module.finrank ℝ E = 3) (O : TopologicalSpace.Opens ℝ)
    (φ : N × O → M) (hφ : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J ∞ φ)
    (hprod : localPullMetric G φ hφ = g.prod ((euclideanMetric (E := ℝ)).restrictOpen O))
    (q : N × O) (b : Fin 4 → TangentSpace J (φ q))
    (hON : ∀ i j, G.inner (φ q) (b i) (b j) = if i = j then 1 else 0)
    (hnormal : mfderiv (I.prod 𝓘(ℝ, ℝ)) J φ q (0, 1) = b 0) :
    minimumRayleighQuotient3
      (pointwiseHorizontalHodgeMatrix G (φ q) (fun i => b i.succ)) =
        leastCurvatureOperatorEigenvalueAt g q.1 (metricAlgebraicCurvatureTensorAt g q.1) := by
  obtain ⟨C, hC, hpush⟩ := exists_horizontal_factor_basis_of_adapted_frame
    g G hdim O φ hφ hprod q b hON hnormal
  have hm := pointwiseHorizontalHodgeMatrix_localPullMetric G φ hφ q
    (fun i => (C i, (0 : ℝ)))
  simp only [hpush] at hm
  rw [← hm, hprod, pointwiseHorizontalHodgeMatrix_product_horizontal]
  exact minimumRayleigh_pointwiseHorizontalHodgeMatrix g q.1 C hC

end RicciFlow.VolumeDichotomy
