/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance
import DifferentialGeometry.Topology.FirstExit
import RicciFlow.Geometry.Metric.EuclideanDistance

/-! # Ball capture by a Euclidean chart under a metric lower bound

A partial diffeomorphism `F` from a Euclidean space into a Riemannian manifold,
defined on the closed ball of radius `R` with `‖v‖² ≤ L² |dF v|²` there, has
image containing the closed metric ball of radius `r < R / L` about `F 0`.
The proof is the first-exit argument of
`CanonicalNeighborhood.closedBall_subset_image_of_metric_lower_HGI`
(`RicciFlow/Geometry/Metric/Comparison/BallCaptureHGI.lean`), with the source
manifold replaced by a Euclidean space, so that the two model spaces may differ.
-/

set_option autoImplicit false
noncomputable section
open Bundle Filter MeasureTheory Set Metric DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Analysis.Manifold.Coarea.FiberChartCapture

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold J ∞ M] [T2Space M]

/-- **Ball capture by a Euclidean chart.** -/
theorem closedBall_subset_image_of_metric_lower_euclid
    (g : SmoothRiemannianMetric J M)
    (F : PartialDiffeomorph 𝓘(ℝ, E) J E M (∞ : WithTop ℕ∞))
    {R L r : ℝ} (hR : 0 < R) (hL : 0 < L) (hr : r < R / L)
    (hsource : closedBall (0 : E) R ⊆ F.source)
    (hlower : ∀ y ∈ closedBall (0 : E) R, ∀ v : E, ‖v‖ ^ 2 ≤
      L ^ 2 * g.inner (F y) (mfderiv 𝓘(ℝ, E) J F y v) (mfderiv 𝓘(ℝ, E) J F y v)) :
    riemannianClosedBallOf g (F 0) r ⊆ (F : E → M) '' closedBall (0 : E) R := by
  classical
  let h : SmoothRiemannianMetric 𝓘(ℝ, E) E := euclideanMetric (E := E)
  let B := closedBall (0 : E) R
  let U := ball (0 : E) R
  let K := (F : E → M) '' B
  have hUB : U ⊆ B := ball_subset_closedBall
  have hpU : (0 : E) ∈ U := mem_ball_self hR
  have hKcpt : IsCompact K :=
    (isCompact_closedBall (0 : E) R).image_of_continuousOn
      (F.contMDiffOn_toFun.continuousOn.mono hsource)
  have hFKopen : IsOpen ((F : E → M) '' U) :=
    F.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball (hUB.trans hsource)
  have hFKint : (F : E → M) '' U ⊆ interior K :=
    interior_maximal (Set.image_mono hUB) hFKopen
  have hKtarget : K ⊆ F.target := by
    rintro z ⟨y, hy, rfl⟩
    exact F.map_source' (hsource hy)
  intro z hz
  by_contra hzK
  have hzlt : riemannianEDistOf g (F 0) z < ENNReal.ofReal (R / L) :=
    lt_of_le_of_lt hz ((ENNReal.ofReal_lt_ofReal_iff (div_pos hR hL)).mpr hr)
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_edistOf_lt g hzlt
  obtain ⟨t, ht, hstay, hfront⟩ := exists_first_exit_frontier
    hKcpt.isClosed zero_lt_one hγ.continuousOn
    (hγ0 ▸ hFKint ⟨0, hpU, rfl⟩) (by simpa only [hγ1] using hzK)
  have hfront' : γ t ∈ K ∧ γ t ∉ interior K := by
    simpa only [frontier, hKcpt.isClosed.closure_eq, Set.mem_sdiff] using hfront
  let β : ℝ → E := (F.symm : M → E) ∘ γ
  have hβball : ∀ s ∈ Set.Icc (0 : ℝ) t, β s ∈ B := by
    intro s hs
    obtain ⟨y, hy, hFy⟩ := hstay s hs
    change (F.symm : M → E) (γ s) ∈ B
    have hleft : (F.symm : M → E) (F y) = y := F.left_inv' (hsource hy)
    rw [← hFy, hleft]
    exact hy
  have hβ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 β (Set.Icc 0 t) :=
    (F.symm.contMDiffOn_toFun.of_le (by simp)).comp
      (hγ.mono (Set.Icc_subset_Icc le_rfl ht.2)) (fun s hs => hKtarget (hstay s hs))
  have hβ0 : β 0 = 0 := by
    change (F.symm : M → E) (γ 0) = 0
    rw [hγ0]
    exact F.left_inv' (hsource (hUB hpU))
  have hexit : R ≤ ‖β t‖ := by
    apply le_of_not_gt
    intro hdist
    apply hfront'.2
    apply hFKint
    exact ⟨β t, mem_ball_zero_iff.mpr hdist, F.right_inv' (hKtarget hfront'.1)⟩
  have hspeed : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      Real.sqrt (h.inner (β s) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) β s 1)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) β s 1)) ≤
      L * Real.sqrt (g.inner (γ s) (mfderiv 𝓘(ℝ, ℝ) J γ s 1)
        (mfderiv 𝓘(ℝ, ℝ) J γ s 1)) := by
    intro s hs
    have hscc : s ∈ Set.Icc (0 : ℝ) t := ⟨hs.1.le, hs.2.le⟩
    have hstgt : γ s ∈ F.target := hKtarget (hstay s hscc)
    have hβd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) β s :=
      (hβ.contMDiffAt (Icc_mem_nhds hs.1 hs.2)).mdifferentiableAt (by norm_num)
    have hFd : MDifferentiableAt 𝓘(ℝ, E) J (F : E → M) (β s) :=
      (F.contMDiffOn_toFun.contMDiffAt
        (F.open_source.mem_nhds (hsource (hβball s hscc)))).mdifferentiableAt (by simp)
    have heq : (F : E → M) ∘ β =ᶠ[nhds s] γ := by
      have hγc : ContinuousAt γ s := hγ.continuousOn.continuousAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
      filter_upwards [hγc.preimage_mem_nhds (F.open_target.mem_nhds hstgt)] with q hq
      exact F.right_inv' hq
    have hderiv : mfderiv 𝓘(ℝ, E) J (F : E → M) (β s) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) β s 1) =
        mfderiv 𝓘(ℝ, ℝ) J γ s 1 := by
      rw [← mfderiv_comp_apply s hFd hβd, heq.mfderiv_eq]
      rfl
    have hcompval : F (β s) = γ s := F.right_inv' hstgt
    have hinnerEq :
        g.inner (F (β s)) (mfderiv 𝓘(ℝ, E) J (F : E → M) (β s)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) β s 1))
          (mfderiv 𝓘(ℝ, E) J (F : E → M) (β s) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) β s 1)) =
        g.inner (γ s) (mfderiv 𝓘(ℝ, ℝ) J γ s 1) (mfderiv 𝓘(ℝ, ℝ) J γ s 1) := by
      rw [hderiv, hcompval]
    have hbd := hlower (β s) (hβball s hscc) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) β s 1)
    rw [hinnerEq] at hbd
    have hh : h.inner (β s) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) β s 1)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) β s 1) =
        @norm E _ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) β s 1) ^ 2 := by
      change @inner ℝ E _ (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) β s 1) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) β s 1) = _
      exact real_inner_self_eq_norm_sq (show E from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) β s 1)
    rw [hh]
    calc
      _ ≤ Real.sqrt (L ^ 2 * g.inner (γ s) (mfderiv 𝓘(ℝ, ℝ) J γ s 1)
          (mfderiv 𝓘(ℝ, ℝ) J γ s 1)) := Real.sqrt_le_sqrt hbd
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL.le]
  have hlift : metricPathELength h β 0 t ≤
      ENNReal.ofReal L * metricPathELength g γ 0 t := by
    rw [metricPathELength_eq, metricPathELength_eq, ← lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
    rw [← ENNReal.ofReal_mul hL.le]
    exact ENNReal.ofReal_le_ofReal (hspeed s hs)
  have hliftlt : metricPathELength h β 0 t < ENNReal.ofReal R := by
    calc
      _ ≤ ENNReal.ofReal L * metricPathELength g γ 0 t := hlift
      _ ≤ ENNReal.ofReal L * metricPathELength g γ 0 1 :=
        mul_le_mul_right (metricPathELength_mono g γ le_rfl ht.2) _
      _ < ENNReal.ofReal L * ENNReal.ofReal (R / L) :=
        ENNReal.mul_lt_mul_right (ENNReal.ofReal_ne_zero_iff.mpr hL)
          ENNReal.ofReal_ne_top hlen
      _ = ENNReal.ofReal R := by
        rw [← ENNReal.ofReal_mul hL.le, mul_div_cancel₀ R hL.ne']
  have hdist := edistOf_le_metricPathELength h ht.1.le hβ
  rw [hβ0, RicciFlow.Geometry.riemannianEDistOf_euclideanMetric, edist_dist,
    dist_zero_left] at hdist
  have hR' : ENNReal.ofReal R ≤ ENNReal.ofReal ‖β t‖ := ENNReal.ofReal_le_ofReal hexit
  exact (not_lt_of_ge (hR'.trans hdist)) hliftlt

/-- Pointwise form: a point at distance at most `r < R / L` from `F 0` is
`F w` for some `w` of norm at most `R`. -/
theorem exists_preimage_of_edist_le
    (g : SmoothRiemannianMetric J M)
    (F : PartialDiffeomorph 𝓘(ℝ, E) J E M (∞ : WithTop ℕ∞))
    {R L r : ℝ} (hR : 0 < R) (hL : 0 < L) (hr : r < R / L)
    (hsource : closedBall (0 : E) R ⊆ F.source)
    (hlower : ∀ y ∈ closedBall (0 : E) R, ∀ v : E, ‖v‖ ^ 2 ≤
      L ^ 2 * g.inner (F y) (mfderiv 𝓘(ℝ, E) J F y v) (mfderiv 𝓘(ℝ, E) J F y v))
    {q : M} (hq : riemannianEDistOf g (F 0) q ≤ ENNReal.ofReal r) :
    ∃ w : E, ‖w‖ ≤ R ∧ F w = q := by
  obtain ⟨w, hw, hwq⟩ :=
    closedBall_subset_image_of_metric_lower_euclid g F hR hL hr hsource hlower hq
  exact ⟨w, mem_closedBall_zero_iff.mp hw, hwq⟩

end RicciFlow.Analysis.Manifold.Coarea.FiberChartCapture
