import Continuation.SignatureRadialMetric.MetricDerivative

/-! The original chosen radial transport and its spatial extension preserve the given metric. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.Variation
open CovariantDerivativeAlong Exponential NormalCoordinates
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space (TangentBundle I M)]

theorem radialParallelTransportSection_inner_eq
    (g : SmoothRiemannianMetric I M) (p : M)
    {v : TangentSpace I p} (hv : @norm E _ v < radialRadius g p)
    (u w : TangentSpace I p) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 2) :
    g.inner (expMap g p (s • v)) (radialParallelTransportSection g p hv u s)
      (radialParallelTransportSection g p hv w s) = g.inner p u w := by
  let f : ℝ → ℝ := fun t => g.inner (expMap g p (t • v))
    (radialParallelTransportSection g p hv u t) (radialParallelTransportSection g p hv w t)
  have hd (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 2) : HasDerivAt f 0 t := by
    have hγ := (radialCurve_contMDiffAt2 g p (v : E) t
      (norm_smul_lt_expMapC2Radius_of_lt_radialRadius g p hv ⟨ht.1.le, ht.2.le⟩)).mdifferentiableAt
        (by norm_num : (2 : ℕ∞ω) ≠ 0)
    have h := hasDerivAt_inner_covDerivAlong g (γ := fun r => expMap g p (r • v)) hγ
      (radialParallelTransportSection_differentiableAt g p hv u ht)
      (radialParallelTransportSection_differentiableAt g p hv w ht)
    rw [radialParallelTransportSection_covDerivAlong g p hv u ht,
      radialParallelTransportSection_covDerivAlong g p hv w ht] at h
    simpa only [map_zero, zero_apply, add_zero] using h
  have h := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).deriv) hs
    (show (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 from ⟨by norm_num, by norm_num⟩)
  change f s = g.inner p u w
  rw [h]
  dsimp only [f]
  rw [radialParallelTransportSection_initial, radialParallelTransportSection_initial,
    radialCurve_zero]

theorem radialTransportSection_inner_eq
    (g : SmoothRiemannianMetric I M) (p : M) (u w : TangentSpace I p) (y : M)
    (hy : y ∈ radialTransportSectionDomain (I := I) g p) :
    g.inner y (radialTransportSection g p u y) (radialTransportSection g p w y) =
      g.inner p u w := by
  classical
  have hcond : y ∈ (normalChartAt (I := I) g p).source ∧
      ‖normalChartAt (I := I) g p y‖ < radialRadius (I := I) g p := by
    simpa [radialTransportSectionDomain] using hy
  let x : E := normalChartAt (I := I) g p y
  have hEq : y = expMap (I := I) g p ((1 : ℝ) • x) := by
    have hsymm : (normalChartAt (I := I) g p).symm x = y := by
      rw [show x = normalChartAt (I := I) g p y by rfl]
      exact normalChartAt_left_inv (I := I) g p hcond.1
    have htgt : x ∈ (normalChartAt (I := I) g p).symm.source := by
      rw [show x = normalChartAt (I := I) g p y by rfl]
      have hmap : normalChartAt (I := I) g p y ∈ (normalChartAt (I := I) g p).target :=
        (normalChartAt (I := I) g p).map_source hcond.1
      simpa using hmap
    have hexp : (normalChartAt (I := I) g p).symm x = expMap (I := I) g p x :=
      normalChartAt_symm_apply (I := I) g p htgt
    rw [← hsymm, hexp]
    simp
  have hval_u : radialTransportSection g p u y =
      radialParallelTransportSection (I := I) g p hcond.2 u 1 := by
    simp_rw [radialTransportSection, dite_eq_left hcond]
    with_unfolding_all rfl
  have hval_w : radialTransportSection g p w y =
      radialParallelTransportSection (I := I) g p hcond.2 w 1 := by
    simp_rw [radialTransportSection, dite_eq_left hcond]
    with_unfolding_all rfl
  have hmain := radialParallelTransportSection_inner_eq (I := I) g p hcond.2 u w (s := 1)
    ⟨by norm_num, by norm_num⟩
  rw [hval_u, hval_w]
  have hbase : g.inner y (radialParallelTransportSection (I := I) g p hcond.2 u 1)
        (radialParallelTransportSection (I := I) g p hcond.2 w 1) =
      g.inner (expMap (I := I) g p ((1 : ℝ) • x))
        (radialParallelTransportSection (I := I) g p hcond.2 u 1)
        (radialParallelTransportSection (I := I) g p hcond.2 w 1) := by
    exact congrArg (fun z : M => g.inner z (radialParallelTransportSection (I := I) g p hcond.2 u 1)
      (radialParallelTransportSection (I := I) g p hcond.2 w 1)) hEq
  rw [hbase]
  with_unfolding_all exact hmain

/-- The original inverse transport preserves the actual metric in the opposite direction. -/
theorem radialTransportInverseAt_inner_eq
    (g : SmoothRiemannianMetric I M) (p y : M)
    (hy : y ∈ radialTransportSectionDomain g p) (u w : TangentSpace I y) :
    g.inner p (radialTransportInverseAt g p y hy u) (radialTransportInverseAt g p y hy w) =
      g.inner y u w := by
  have h := radialTransportSection_inner_eq g p
    (radialTransportInverseAt g p y hy u) (radialTransportInverseAt g p y hy w) y hy
  change g.inner y
    (radialTransportLinearMapAt g p y (radialTransportInverseAt g p y hy u))
    (radialTransportLinearMapAt g p y (radialTransportInverseAt g p y hy w)) = _ at h
  rw [radialTransportInverseAt_right_inverse, radialTransportInverseAt_right_inverse] at h
  exact h.symm

end DifferentialGeometry.Geometry.Riemannian.Variation
