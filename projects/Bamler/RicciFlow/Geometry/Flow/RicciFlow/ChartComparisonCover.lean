/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Exponential.NormalCoordinates.Fiber
import DifferentialGeometry.Geometry.Exponential.CompactBall
import DifferentialGeometry.Geometry.Exponential.ConjugatePoint.CurvatureBound
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Norm
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity

/-!
# The conjugate-radius exponential cover at one time

Let `(M, g)` be a Riemannian manifold (not assumed complete, compact or connected), `p ∈ M`,
`0 < r`, and `R > 0` a radius such that the closure of the metric ball `B(p, R)` is compact and
`|Rm| ≤ r⁻²` on `B(p, R)`. If `R < (π / 2) r`, then the framed exponential map
`π = framedExpMap g p : E → M` is defined on the Euclidean ball `B(0, R)` and is a local
diffeomorphism there. It is in general **not injective**: no lower bound on the injectivity
radius is assumed, so the cover may wrap many times around a collapsed region.

This is Lemma C of the W0 design for Lemma 9.19(b) (the Cheeger–Gromov chart cutoff with
collapse allowed). The ingredients are the Hopf–Rinow type existence of geodesics on a compact
closed ball, the Rauch-type nonsingularity of `d exp` below the conjugate radius
`π / (2 √κ)` for `sec ≤ κ` (DifferentialGeometry,
`injective_mfderiv_expMap_of_curvature_upper_bound`), and the radial length bound
`d(p, exp_p v) ≤ |v|`.

## Main results

- `riemannianEDistOf_expMap_le`: `d(p, exp_p v) ≤ |v|_g` on the exponential domain.
- `normalFrame_mem_expDomain_of_isCompact`: (C1) the framed ball `B(0, R)` lies in the domain of
  the exponential map when the closure of `B(p, R)` is compact.
- `riemannianEDistOf_framedExpMap_le`: (C4) `d(p, π z) ≤ |z|` on `B(0, R)`.
- `inner_riemannOp_le_of_curvDerivNorm_le`: the curvature-operator form of `|Rm| ≤ K`.
- `injective_mfderiv_expMap_of_curvDerivNorm_le`: `d exp_p` is injective on the framed ball
  `B(0, R)` (no conjugate points) when `R < (π / 2) r` and `|Rm| ≤ r⁻²` on `B(p, R)`.
- `isLocalDiffeomorphOn_framedExpMap_of_curvDerivNorm_le`: (C2) `π` is a local diffeomorphism
  on `B(0, R)` when `R < (π / 2) r` and `|Rm| ≤ r⁻²` on `B(p, R)`.
-/

noncomputable section

open Bundle Function Manifold Set
open scoped ContDiff ENNReal Manifold Topology

namespace RicciFlow.Geometry.ChartCutoff

open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open Exponential NormalCoordinates
open VolumeComparison (radialCurve)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **The radial length bound.** On the domain of the exponential map,
`d(p, exp_p v) ≤ |v|_g`: the radial geodesic `t ↦ exp_p (t v)`, `t ∈ [0, 1]`, has length
`|v|_g`. -/
theorem riemannianEDistOf_expMap_le (g : SmoothRiemannianMetric I M) (p : M)
    (v : TangentSpace I p) (hv : v ∈ expDomain g p) :
    riemannianEDistOf g p (expMap g p v) ≤ ENNReal.ofReal (Real.sqrt (g.inner p v v)) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  have hEnorm : IsMetricNorm (I := I) g :=
    fun x w => tensor0SBundle_enorm_eq_riemannianBundle_enorm g x w
  change Manifold.riemannianEDist I p (expMap g p v) ≤ _
  rw [← riemannianELength_radialPath g hEnorm p v hv]
  exact Manifold.riemannianEDist_le_pathELength
    ((contMDiffOn_extend_radialPath g p v hv).of_le (by norm_num))
    (Path.extend_zero _) (Path.extend_one _) zero_le_one

omit [I.Boundaryless] in
/-- The closed metric ball `{y | d(p, y) ≤ ρ}` is compact when it lies inside a compact set
`closure B(p, R)`, that is, when `ρ < R`. -/
theorem isCompact_closedBall_of_isCompact_closure (g : SmoothRiemannianMetric I M) (p : M)
    {ρ R : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < R)
    (hcpt : IsCompact (closure {y | riemannianEDistOf g p y < ENNReal.ofReal R})) :
    IsCompact {y | riemannianEDistOf g p y ≤ ENNReal.ofReal ρ} := by
  have hcont : Continuous fun y => riemannianEDistOf g p y :=
    continuous_riemannianEDist g p
  have hclosed : IsClosed {y | riemannianEDistOf g p y ≤ ENNReal.ofReal ρ} :=
    isClosed_le hcont continuous_const
  refine hcpt.of_isClosed_subset hclosed fun y hy => subset_closure ?_
  have hlt : ENNReal.ofReal ρ < ENNReal.ofReal R :=
    (ENNReal.ofReal_lt_ofReal_iff (hρ.trans_lt hρR)).2 hρR
  exact (show riemannianEDistOf g p y ≤ ENNReal.ofReal ρ from hy).trans_lt hlt

/-- **(C1) The framed ball lies in the exponential domain.** If the closure of the metric ball
`B(p, R)` is compact, then `normalFrame g p z ∈ expDomain g p` for every `z` with `|z| < R`.
No completeness of `g` is assumed. -/
theorem normalFrame_mem_expDomain_of_isCompact [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (p : M) {R : ℝ}
    (hcpt : IsCompact (closure {y | riemannianEDistOf g p y < ENNReal.ofReal R}))
    {z : E} (hz : ‖z‖ < R) :
    normalFrame g p z ∈ expDomain g p := by
  obtain ⟨R', hzR', hR'R⟩ := exists_between hz
  have hK := isCompact_closedBall_of_isCompact_closure g p
    ((norm_nonneg z).trans hzR'.le) hR'R hcpt
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : IsRiemannianManifold I M := ⟨fun _ _ => rfl⟩
  have hEnorm : IsMetricNorm (I := I) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm g x v
  have hcompact : IsCompact (Metric.closedEBall p (ENNReal.ofReal R')) := by
    convert hK using 1
    ext x
    rw [Metric.mem_closedEBall', IsRiemannianManifold.out (I := I) p x]
    rfl
  apply mem_expDomain_of_isCompact_closedEBall g hEnorm p _ _ hcompact
  rw [normalFrame_sqrt]
  exact hzR'

/-- **(C4) The radial distance bound in framed coordinates.** If `normalFrame g p z` lies in the
exponential domain, then `d(p, π z) ≤ |z|`. -/
theorem riemannianEDistOf_framedExpMap_le (g : SmoothRiemannianMetric I M) (p : M) {z : E}
    (hz : normalFrame g p z ∈ expDomain g p) :
    riemannianEDistOf g p (framedExpMap g p z) ≤ ENNReal.ofReal ‖z‖ := by
  rw [framedExpMap_apply]
  simpa only [normalFrame_sqrt] using
    riemannianEDistOf_expMap_le g p (normalFrame g p z) hz

/-- **The curvature-operator form of `|Rm| ≤ K`.** If the pointwise norm of the curvature tensor
is at most `K`, then `⟨R(v, w) w, v⟩ ≤ K |v|² |w|²`. -/
theorem inner_riemannOp_le_of_curvDerivNorm_le
    (g : SmoothRiemannianMetric I M) (x : M) {K : ℝ}
    (hK : CheegerGromovCompactness.curvDerivNorm 0 g x ≤ K) (v w : TangentSpace I x) :
    g.inner x
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita g) x) v w w) v ≤
      K * g.inner x v v * g.inner x w w := by
  have hv : 0 ≤ g.inner x v v := metric_inner_self_nonneg g x v
  have hw : 0 ≤ g.inner x w w := metric_inner_self_nonneg g x w
  have happly := CheegerGromovCompactness.curvZero_apply g x v w w v
  have hle := CheegerGromovCompactness.curv_apply_le g 0 x
    (DifferentialGeometry.Geometry.Curvature.vec4 v w w v)
  rw [happly] at hle
  have hprod : (∏ a : Fin (0 + 4), Real.sqrt (g.inner x
      (DifferentialGeometry.Geometry.Curvature.vec4 v w w v a)
      (DifferentialGeometry.Geometry.Curvature.vec4 v w w v a))) =
      g.inner x v v * g.inner x w w := by
    have hsv := Real.mul_self_sqrt hv
    have hsw := Real.mul_self_sqrt hw
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, DifferentialGeometry.Geometry.Curvature.vec4]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue, mul_one]
    norm_num
    calc Real.sqrt (g.inner x v v) * (Real.sqrt (g.inner x w w) *
          (Real.sqrt (g.inner x w w) * Real.sqrt (g.inner x v v))) =
        (Real.sqrt (g.inner x v v) * Real.sqrt (g.inner x v v)) *
          (Real.sqrt (g.inner x w w) * Real.sqrt (g.inner x w w)) := by ring
      _ = _ := by rw [hsv, hsw]
  rw [hprod] at hle
  have hsymm : g.inner x
      ((DifferentialGeometry.Geometry.Curvature.riemannOp
        (DifferentialGeometry.Geometry.Connection.LeviCivita g) x) v w w) v =
      g.inner x v
      ((DifferentialGeometry.Geometry.Curvature.riemannOp
        (DifferentialGeometry.Geometry.Connection.LeviCivita g) x) v w w) := g.symm x _ _
  rw [hsymm]
  calc _ ≤ |g.inner x v
        ((DifferentialGeometry.Geometry.Curvature.riemannOp
          (DifferentialGeometry.Geometry.Connection.LeviCivita g) x) v w w)| := le_abs_self _
    _ ≤ CheegerGromovCompactness.curvDerivNorm 0 g x * (g.inner x v v * g.inner x w w) := hle
    _ ≤ K * (g.inner x v v * g.inner x w w) :=
        mul_le_mul_of_nonneg_right hK (mul_nonneg hv hw)
    _ = K * g.inner x v v * g.inner x w w := by ring

/-- **Nonsingularity of `d exp` below the conjugate radius.** If the closure of `B(p, R)` is
compact, `|Rm| ≤ r⁻²` on `B(p, R)` and `R < (π / 2) r`, then `d (exp_p)` is injective at
`normalFrame g p z` for every `|z| < R`. -/
theorem injective_mfderiv_expMap_of_curvDerivNorm_le [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (p : M) {r R : ℝ} (hr : 0 < r)
    (hRπ : R < Real.pi / 2 * r)
    (hcpt : IsCompact (closure {y | riemannianEDistOf g p y < ENNReal.ofReal R}))
    (hRm : ∀ y, riemannianEDistOf g p y < ENNReal.ofReal R →
      CheegerGromovCompactness.curvDerivNorm 0 g y ≤ (r ^ 2)⁻¹)
    {z : E} (hzR : ‖z‖ < R) :
    Function.Injective (mfderiv 𝓘(ℝ, E) I
      (fun u : E => expMap g p (show TangentSpace I p from u)) (normalFrame g p z)) := by
  have hdom : ∀ w : E, ‖w‖ < R → normalFrame g p w ∈ expDomain g p :=
    fun w hw => normalFrame_mem_expDomain_of_isCompact g p hcpt hw
  have hzdom := hdom z hzR
  let x : E := normalFrame g p z
  have hκ : (r ^ 2)⁻¹ * ‖z‖ ^ 2 < (Real.pi / 2) ^ 2 := by
    have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
    have hlt : ‖z‖ / r < Real.pi / 2 := by
      rw [div_lt_iff₀ hr]
      exact hzR.trans hRπ
    have hsq : (‖z‖ / r) ^ 2 < (Real.pi / 2) ^ 2 :=
      pow_lt_pow_left₀ hlt (div_nonneg hz0 hr.le) (by norm_num)
    calc (r ^ 2)⁻¹ * ‖z‖ ^ 2 = (‖z‖ / r) ^ 2 := by
          rw [div_pow]
          ring
      _ < _ := hsq
  refine injective_mfderiv_expMap_of_curvature_upper_bound g p x hzdom hκ ?_
  intro t ht v
  have hsmul : normalFrame g p (t • z) = t • x := (normalFrame g p).map_smul t z
  have htz : ‖t • z‖ < R := by
    rw [norm_smul, Real.norm_of_nonneg ht.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2.le).trans_lt hzR
  have htdom : (show TangentSpace I p from t • x) ∈ expDomain g p := by
    rw [← hsmul]
    exact hdom _ htz
  have hspeed : g.inner (radialCurve g p x t)
      (Variation.curveVelocity (radialCurve g p x) t)
      (Variation.curveVelocity (radialCurve g p x) t) = ‖z‖ ^ 2 := by
    have h := inner_curveVelocity_expMap_smul g p x htdom
    simp only at h
    change g.inner (radialCurve g p x t)
      (Variation.curveVelocity (radialCurve g p x) t)
      (Variation.curveVelocity (radialCurve g p x) t) = g.inner p x x at h
    rw [h, normalFrame_inner, real_inner_self_eq_norm_sq]
  have hdist : riemannianEDistOf g p (radialCurve g p x t) < ENNReal.ofReal R := by
    have hle := riemannianEDistOf_expMap_le g p _ htdom
    refine (show riemannianEDistOf g p (radialCurve g p x t) ≤ _ from hle).trans_lt ?_
    have hnorm : Real.sqrt (g.inner p (t • x) (t • x)) = ‖t • z‖ := by
      rw [← hsmul, normalFrame_sqrt]
    rw [hnorm]
    exact (ENNReal.ofReal_lt_ofReal_iff ((norm_nonneg _).trans_lt htz)).2 htz
  have hbound := inner_riemannOp_le_of_curvDerivNorm_le g (radialCurve g p x t)
    (hRm _ hdist) v (Variation.curveVelocity (radialCurve g p x) t)
  rw [hspeed] at hbound
  calc _ ≤ (r ^ 2)⁻¹ * g.inner (radialCurve g p x t) v v * ‖z‖ ^ 2 := hbound
    _ = (r ^ 2)⁻¹ * ‖z‖ ^ 2 * g.inner (radialCurve g p x t) v v := by ring

/-- **(C2) The conjugate-radius cover is a local diffeomorphism.** If the closure of `B(p, R)`
is compact, `|Rm| ≤ r⁻²` on `B(p, R)` and `R < (π / 2) r`, then the framed exponential map is a
local diffeomorphism on the Euclidean ball `B(0, R)`. It need not be injective. -/
theorem isLocalDiffeomorphOn_framedExpMap_of_curvDerivNorm_le [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (p : M) {r R : ℝ} (hr : 0 < r)
    (hRπ : R < Real.pi / 2 * r)
    (hcpt : IsCompact (closure {y | riemannianEDistOf g p y < ENNReal.ofReal R}))
    (hRm : ∀ y, riemannianEDistOf g p y < ENNReal.ofReal R →
      CheegerGromovCompactness.curvDerivNorm 0 g y ≤ (r ^ 2)⁻¹) :
    IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞ (framedExpMap g p) (Metric.ball (0 : E) R) := by
  have hdom : ∀ z ∈ Metric.ball (0 : E) R, normalFrame g p z ∈ expDomain g p := by
    intro z hz
    exact normalFrame_mem_expDomain_of_isCompact g p hcpt
      (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  apply isLocalDiffeomorphOn_framedExpMap g p Metric.isOpen_ball hdom
  intro z hz
  have hzR : ‖z‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  rw [mfderiv_framedExpMap g p (hdom z hz)]
  exact (injective_mfderiv_expMap_of_curvDerivNorm_le g p hr hRπ hcpt hRm hzR).comp
    (normalFrame g p).injective

end RicciFlow.Geometry.ChartCutoff
