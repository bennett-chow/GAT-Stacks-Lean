/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.NormalNeighborhood
import RicciFlow.Geometry.Exponential.DistanceCalculus
import RicciFlow.Geometry.Metric.Family.DistanceTimeDerivative
import RicciFlow.Topology.FiberBundle.Hausdorff
import DifferentialGeometry.Geometry.Operator.Laplacian.Minimum
import RicciFlow.Geometry.Manifold.CompactChartDerivatives

/-! # Retained original logarithm neighborhoods and squared-distance identities -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison (gBall)
open DifferentialGeometry.Geometry.Operator
namespace RicciFlow.Geometry.Metric.Family
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

/-- The actual squared extended distance, used only where it is finite. -/
def normalDistanceSq (g : ℝ → SmoothRiemannianMetric I M) (q : ℝ × (M × M)) : ℝ :=
  (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2

/-- One actual smooth inverse graph on an open collar of the entire closed
slab. Every field retains the same original metric, radius, and exponential. -/
structure UniformNormalGeometry (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ) where
  /-- The scale in the exact four-radius normal neighborhood. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- An open base collar containing every time and pole on the closed slab. -/
  base : Set (ℝ × M)
  base_open : IsOpen base
  slab_subset : Icc a b ×ˢ univ ⊆ base
  /-- The actual exponential graph and its genuine smooth inverse. -/
  graph : PartialDiffeomorph (𝓘(ℝ, ℝ).prod I.tangent)
    (𝓘(ℝ, ℝ).prod (I.prod I)) (ℝ × TangentBundle I M) (ℝ × (M × M)) ∞
  source_eq : graph.source = {q | (q.1, q.2.proj) ∈ base ∧
    q.2.snd ∈ gBall (g q.1) q.2.proj (4 * radius)}
  target_eq : graph.target = {q | (q.1, q.2.1) ∈ base ∧
    q.2.2 ∈ riemannianBallOf (g q.1) q.2.1 (4 * radius)}
  graph_eq : graph.toFun = fun q => (q.1, q.2.proj, expMap (g q.1) q.2.proj q.2.snd)
  domain : ∀ q ∈ graph.source, q.2.snd ∈ expDomain (g q.1) q.2.proj
  radial_distance : ∀ q ∈ graph.source,
    riemannianEDistOf (g q.1) q.2.proj (expMap (g q.1) q.2.proj q.2.snd) =
      ENNReal.ofReal (Real.sqrt ((g q.1).inner q.2.proj q.2.snd q.2.snd))
  distance_smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
    (normalDistanceSq g) graph.target

/-- Actual open-time metric coefficients construct the entire retained graph.
Endpoint smoothness is the ordinary smoothness on its open base collar. -/
theorem exists_uniformNormalGeometry
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {a b : ℝ} (hJab : Icc a b ⊆ J) : Nonempty (UniformNormalGeometry g a b) := by
  obtain ⟨V, hV, hCV, _, r, hr, Φ, hS, hT, _, hdom, hd, hs, hΦ⟩ :=
    exists_expMap_uniform_normal_neighborhood g hJ
      (fun t _ => RiemannianMetricComplete.of_compact (g t)) hg
      (isCompact_Icc.prod isCompact_univ)
      (fun _ h => ⟨hJab h.1, h.2⟩) isOpen_univ (fun _ _ => mem_univ _)
  have hfour : 4 * (r / 4) = r := by ring
  exact ⟨⟨r / 4, by positivity, V, hV, hCV, Φ,
    by simpa only [hfour] using hS, by simpa only [hfour] using hT,
    hΦ, hdom, hd, hs⟩⟩

variable {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Every diagonal point on the base collar lies in the exact target. -/
theorem UniformNormalGeometry.diagonal_mem (d : UniformNormalGeometry g a b)
    {t : ℝ} {y : M} (hy : (t, y) ∈ d.base) : (t, y, y) ∈ d.graph.target := by
  rw [d.target_eq]
  refine ⟨hy, ?_⟩
  change riemannianEDistOf (g t) y y < ENNReal.ofReal (4 * d.radius)
  rw [riemannianEDistOf_self]
  exact ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) d.radius_pos)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Every zero vector on that same collar is in the genuine source. -/
theorem UniformNormalGeometry.zero_mem (d : UniformNormalGeometry g a b)
    {t : ℝ} {y : M} (hy : (t, y) ∈ d.base) :
    (t, (⟨y, (0 : E)⟩ : TangentBundle I M)) ∈ d.graph.source := by
  rw [d.source_eq]
  refine ⟨hy, ?_⟩
  change Real.sqrt ((g t).inner y 0 0) < 4 * d.radius
  simp only [map_zero, Real.sqrt_zero]
  exact mul_pos (by norm_num) d.radius_pos

/-- The actual logarithm vector in the original tangent model. -/
def UniformNormalGeometry.log (d : UniformNormalGeometry g a b)
    (q : ℝ × (M × M)) : TangentSpace I q.2.1 :=
  show E from (d.graph.invFun q).2.snd

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- The genuine inverse retains time and pole, and exponentiates to the
given geometric endpoint. The vector is not an assumed logarithm field. -/
theorem UniformNormalGeometry.inverse_coordinates (d : UniformNormalGeometry g a b)
    {q : ℝ × (M × M)} (hq : q ∈ d.graph.target) :
    (d.graph.invFun q).1 = q.1 ∧ (d.graph.invFun q).2.proj = q.2.1 ∧
      expMap (g q.1) q.2.1 (d.log q) = q.2.2 := by
  have he := d.graph.right_inv hq
  change d.graph.toFun (d.graph.invFun q) = q at he
  rw [d.graph_eq] at he
  have ht := congrArg Prod.fst he
  have hy := congrArg (fun z : ℝ × (M × M) => z.2.1) he
  have hx := congrArg (fun z : ℝ × (M × M) => z.2.2) he
  change (d.graph.invFun q).1 = q.1 at ht
  change (d.graph.invFun q).2.proj = q.2.1 at hy
  change expMap (g (d.graph.invFun q).1) (d.graph.invFun q).2.proj
    (show E from (d.graph.invFun q).2.snd) = q.2.2 at hx
  refine ⟨ht, hy, ?_⟩
  change expMap (g q.1) q.2.1 (show E from (d.graph.invFun q).2.snd) = _
  have hh := congrArg₂ (fun s z => expMap (g s) z
    (show E from (d.graph.invFun q).2.snd)) ht hy
  exact hh.symm.trans hx

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- The actual logarithm is jointly smooth as a vector in the original tangent bundle. -/
theorem UniformNormalGeometry.log_smooth (d : UniformNormalGeometry g a b) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) I.tangent ∞
      (fun q => (⟨q.2.1, d.log q⟩ : TangentBundle I M)) d.graph.target := by
  apply (contMDiff_snd.comp_contMDiffOn d.graph.contMDiffOn_invFun).congr
  intro q hq
  obtain ⟨_, hy, _⟩ := d.inverse_coordinates hq
  change (⟨q.2.1, (show E from (d.graph.invFun q).2.snd)⟩ : TangentBundle I M) =
    (d.graph.invFun q).2
  cases hqv : (d.graph.invFun q).2 with
  | mk z v =>
    rw [hqv] at hy
    change z = q.2.1 at hy
    change (⟨q.2.1, (show E from v)⟩ : TangentBundle I M) = ⟨z, v⟩
    cases hy
    rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- Squared distance is exactly the original metric square of the actual logarithm. -/
theorem UniformNormalGeometry.distance_sq_log (d : UniformNormalGeometry g a b)
    {q : ℝ × (M × M)} (hq : q ∈ d.graph.target) :
    normalDistanceSq g q = (g q.1).inner q.2.1 (d.log q) (d.log q) := by
  have hr := d.radial_distance (d.graph.invFun q) (d.graph.map_target hq)
  obtain ⟨ht, hy, hx⟩ := d.inverse_coordinates hq
  change riemannianEDistOf (g (d.graph.invFun q).1) (d.graph.invFun q).2.proj
    (expMap (g (d.graph.invFun q).1) (d.graph.invFun q).2.proj
      (show E from (d.graph.invFun q).2.snd)) = _ at hr
  rw [ht, hy] at hr
  change riemannianEDistOf (g q.1) q.2.1 (expMap (g q.1) q.2.1 (d.log q)) =
    ENNReal.ofReal (Real.sqrt ((g q.1).inner q.2.1 (d.log q) (d.log q))) at hr
  rw [hx] at hr
  rw [normalDistanceSq, hr, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sq_sqrt (metric_inner_self_nonneg (g q.1) q.2.1 (d.log q))]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- The true squared-distance spatial slice is smooth at every normal point. -/
theorem UniformNormalGeometry.distance_slice_smooth (d : UniformNormalGeometry g a b)
    {t : ℝ} {y x : M} (hx : (t, y, x) ∈ d.graph.target) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun z => normalDistanceSq g (t, y, z)) x := by
  have hc : ContMDiff I (𝓘(ℝ, ℝ).prod (I.prod I)) ∞
      (fun z : M => (t, y, z)) := contMDiff_const.prodMk (contMDiff_const.prodMk contMDiff_id)
  exact (d.distance_smooth.contMDiffAt (d.graph.open_target.mem_nhds hx)).comp x hc.contMDiffAt

/-- The exact eikonal law and diagonal Hessian use the same actual graph. -/
theorem UniformNormalGeometry.eikonal_hessian (d : UniformNormalGeometry g a b)
    {t : ℝ} {y : M} (hy : (t, y) ∈ d.base) :
    (∀ x : M, (t, y, x) ∈ d.graph.target → (g t).inner x
      (gradientFun (g t) (fun z => normalDistanceSq g (t, y, z)) x)
      (gradientFun (g t) (fun z => normalDistanceSq g (t, y, z)) x) =
        4 * normalDistanceSq g (t, y, x)) ∧
    (∀ v w : TangentSpace I y,
      hessFun (g t) (fun z => normalDistanceSq g (t, y, z)) y v w =
        2 * (g t).inner y v w) :=
  distance_sq_gradient_hessian_of_expMap_parameter_graph g t y
    (RiemannianMetricComplete.of_compact (g t)) d.graph d.graph_eq d.radial_distance (d.zero_mem hy)

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] in
/-- The diagonal value and actual spatial differential both vanish. -/
theorem UniformNormalGeometry.diagonal (d : UniformNormalGeometry g a b)
    {t : ℝ} {y : M} (hy : (t, y) ∈ d.base) :
    normalDistanceSq g (t, y, y) = 0 ∧
      mfderiv I 𝓘(ℝ, ℝ) (fun z => normalDistanceSq g (t, y, z)) y = 0 := by
  have hz : normalDistanceSq g (t, y, y) = 0 := by
    simp only [normalDistanceSq, riemannianEDistOf_self, ENNReal.toReal_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0)]
  refine ⟨hz, mfderiv_eq_zero_at_spatial_min ?_
    ((d.distance_slice_smooth (d.diagonal_mem hy)).mdifferentiableAt (by simp))⟩
  apply Filter.Eventually.of_forall
  intro z
  change normalDistanceSq g (t, y, y) ≤ normalDistanceSq g (t, y, z)
  rw [hz]
  exact sq_nonneg _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- The actual fixed-point time derivative exists and satisfies one quadratic
bound on the closed slab, including its two endpoint times. -/
theorem UniformNormalGeometry.time_derivative_bound (d : UniformNormalGeometry g a b)
    {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {l u : ℝ} (hlu : Icc l u ⊆ J) (hslab : Icc a b ⊆ Ioo l u) :
    ∃ C > 0, ∀ t ∈ Icc a b, ∀ y x : M,
      x ∈ riemannianBallOf (g t) y (4 * d.radius) →
      HasDerivAt (fun s => normalDistanceSq g (s, y, x))
        (deriv (fun s => normalDistanceSq g (s, y, x)) t) t ∧
      |deriv (fun s => normalDistanceSq g (s, y, x)) t| ≤ C * normalDistanceSq g (t, y, x) := by
  obtain ⟨C, hC, hb⟩ := exists_distance_sq_time_derivative_bound g hJ hg hlu
  refine ⟨C, hC, ?_⟩
  intro t ht y x hx
  have htarget : (t, y, x) ∈ d.graph.target := by
    rw [d.target_eq]
    exact ⟨d.slab_subset ⟨ht, mem_univ _⟩, hx⟩
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (I.prod I)) ∞
      (fun s : ℝ => (s, y, x)) := contMDiff_id.prodMk contMDiff_const
  have hd := ((d.distance_smooth.contMDiffAt (d.graph.open_target.mem_nhds htarget)).comp t
    hc.contMDiffAt).contDiffAt.differentiableAt (by simp)
  exact ⟨hd.hasDerivAt, hb t (hslab ht) y x (ne_top_of_lt hx) _ hd.hasDerivAt⟩

end RicciFlow.Geometry.Metric.Family
