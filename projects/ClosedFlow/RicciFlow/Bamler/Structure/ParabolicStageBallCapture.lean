/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleWindowStageRowCaptureProof
import RicciFlow.Bamler.MetricFlow.SliceEDistComparison
import RicciFlow.Bamler.MetricFlow.SliceMetric
import RicciFlow.Bamler.MetricFlow.ChartRealizationProofPaper
import DifferentialGeometry.Geometry.Comparison.BallCapture

/-! # The stage capture with control (`ParabolicStageBallCaptureStatement`)

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, proof of Claim 9.24.1 (l.6232–6275).

`parabolicStageBallCapture` proves the child `ParabolicStageBallCaptureStatement` of
`LimitRowRegularScaleWindowStageRowCaptureProof.lean`.

*Proof.* Fix `R = (ρ'' + r')/2` and `L = R/ρ'' > 1`. The closed ball `B̄_{g′_0}(x′, R)` is
compact (`St.ball`, `R < r`), so eventually `g′_0 ≤ L² ι_k^* g^k_{t_k}` on it
(`St.metric_tendsto`). The composite `f_k = ι_{φ_k} ∘ toCarrier k` of the stage map with the
slice map of the stage chart into the slice manifold `R_{t_k} ∩ {dim = n_k}` is an injective local
diffeomorphism (the base time is a relatively interior chart time, as `x_{sub k}` is regular), and
the slice map is a local isometry (`inner_sliceMetric_toSliceManifold`). DifferentialGeometry's
ball capture for partial diffeomorphisms gives
`B_{g_{t_k}}(f_k x′, R/L) ⊆ f_k(B̄_{g′_0}(x′, R))`. On the slice manifold the chain distance of
`R` is the Riemannian distance (`SliceManifold.sliceEDist_eq_riemannianEDistOf`), so the regular
slice ball `B(x_{sub k}, ρ'')` lies in `f_k(B̄_{g′_0}(x′, R)) ⊆ f_k(B_{g′_0}(x′, r'))`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace RicciFlow.Bamler.Structure

/-- **The stage capture for one index.** For a parabolic stage with `0 ∈ [a, b]`, a radius
`0 < R < r`, a factor `L > 0`, and an index `k` at which `g′_0 ≤ L² ι_k^* g^k_{t_k}` on
`B̄_{g′_0}(x′, R)`, every point of the regular slice ball `B(x_{sub k}, R/L)` is a base-time
stage point `ψ_k(q)` with `q ∈ B̄_{g′_0}(x′, R)`. -/
theorem parabolicStage_capture_closedBall {I : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)} {hI : ∀ o, (P o).times.OrdConnected}
    {hIn : ∀ o, (P o).times.Nontrivial} {hcompat : RegularPartsCompatible P}
    {xs : ∀ n, (P (some n)).flow.SpaceTime} {D Tm Tp a b r : ℝ}
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r) (h0 : (0 : ℝ) ∈ Icc a b)
    {R L : ℝ} (hR : 0 < R) (hRr : R < r) (hL : 0 < L) (k : ℕ)
    (hlow : ∀ y ∈ riemannianClosedBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ R,
      ∀ w : TangentSpace (𝓡 St.dim) y, (St.limit 0).inner y w w ≤
        L ^ 2 * ((St.chart k).metric ((xs (St.sub k)).time : ℝ)).inner (St.toCarrier k y)
          (mfderiv (𝓡 St.dim) (𝓡 (St.chart k).dim) (St.toCarrier k) y w)
          (mfderiv (𝓡 St.dim) (𝓡 (St.chart k).dim) (St.toCarrier k) y w))
    {v : (P (some (St.sub k))).flow.SpaceTime}
    (hv : v ∈ regularSliceBall hI hIn hcompat (some (St.sub k)) (xs (St.sub k)) (R / L)) :
    ∃ q ∈ riemannianClosedBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ R,
      ∃ h : ((xs (St.sub k)).time : ℝ) ∈ (St.chart k).times,
        (St.chart k).toSpaceTime (St.toCarrier k q, ⟨_, h⟩) = v := by
  have : Nonempty St.domain := ⟨⟨St.center, St.center_mem⟩⟩
  let p : St.domain := ⟨St.center, St.center_mem⟩
  set t := ((xs (St.sub k)).time : ℝ) with htdef
  have ht : t ∈ (St.chart k).times := by simpa using St.times_mem k 0 h0
  have hcenter : (St.chart k).toSpaceTime (St.toCarrier k p, ⟨t, ht⟩) = xs (St.sub k) :=
    St.center_eq k ht
  have hto : t ∈ (St.chart k).openTimes :=
    (St.chart k).mem_openTimes_of_isRegularPoint (St.toCarrier k p, ⟨t, ht⟩)
      (hcenter.symm ▸ St.mem_regularPart k)
  -- the composite map into the slice manifold
  let ι := (St.chart k).toSliceManifold hto rfl
  let f : St.domain → SliceManifold (P (some (St.sub k))).flow t (St.chart k).dim :=
    ι ∘ St.toCarrier k
  have hfd : IsLocalDiffeomorph (𝓡 St.dim) (𝓡 (St.chart k).dim) ∞ f :=
    DifferentialGeometry.isLocalDiffeomorph_comp
      ((St.chart k).isLocalDiffeomorph_toSliceManifold hto rfl) (St.isLocalDiffeomorph k)
  have hfi : Function.Injective f :=
    ((St.chart k).injective_toSliceManifold hto rfl).comp (St.injective k)
  let Φ := partialDiffeomorphOfInjOnOpen f isOpen_univ (hfd.isLocalDiffeomorphOn _) hfi.injOn
  have hK : IsCompact (riemannianClosedBallOf (St.limit 0) p R) :=
    (St.ball _ (by linarith : (R + r) / 2 < r)).1.of_isClosed_subset
      (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _) fun _ hq => subset_closure
        (lt_of_le_of_lt hq ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)))
  have hlow' : ∀ y ∈ riemannianClosedBallOf (St.limit 0) p R, ∀ w : TangentSpace (𝓡 St.dim) y,
      (St.limit 0).inner y w w ≤ L ^ 2 *
        (SliceManifold.metric (P (some (St.sub k))).flow t (St.chart k).dim).inner (Φ y)
          (mfderiv (𝓡 St.dim) (𝓡 (St.chart k).dim) (Φ : St.domain → _) y w)
          (mfderiv (𝓡 St.dim) (𝓡 (St.chart k).dim) (Φ : St.domain → _) y w) := by
    intro y hy w
    have hc : mfderiv (𝓡 St.dim) (𝓡 (St.chart k).dim) (Φ : St.domain → _) y w =
        mfderiv (𝓡 (St.chart k).dim) (𝓡 (St.chart k).dim) ι (St.toCarrier k y)
          (mfderiv (𝓡 St.dim) (𝓡 (St.chart k).dim) (St.toCarrier k) y w) := by
      change mfderiv (𝓡 St.dim) (𝓡 (St.chart k).dim) (ι ∘ St.toCarrier k) y w = _
      rw [mfderiv_comp y
        (((St.chart k).isLocalDiffeomorph_toSliceManifold hto rfl
          (St.toCarrier k y)).mdifferentiableAt (by simp))
        ((St.isLocalDiffeomorph k y).mdifferentiableAt (by simp))]
      rfl
    rw [hc]
    change _ ≤ L ^ 2 * (SliceManifold.metric (P (some (St.sub k))).flow t
      (St.chart k).dim).inner (ι (St.toCarrier k y)) _ _
    rw [(St.chart k).inner_sliceMetric_toSliceManifold hto rfl]
    exact hlow y hy w
  have hcap := PartialDiffeomorph.ball_subset_image_closedBall_of_metric_lower (St.limit 0)
    (SliceManifold.metric (P (some (St.sub k))).flow t (St.chart k).dim) Φ p hR hL hK
    (fun _ _ => mem_univ _) hlow'
  -- the regular slice ball point as a slice manifold point
  rw [regularSliceBall, dite_eq_left (St.mem_regularPart k)] at hv
  obtain ⟨z, hz, rfl⟩ := hv
  have heq : ((f p : SliceManifold _ t _) : (P (some (St.sub k))).flow.regularPart) =
      ⟨xs (St.sub k), St.mem_regularPart k⟩ := Subtype.ext hcenter
  have hz2 := hz.2
  rw [← heq] at hz2
  obtain ⟨w, rfl⟩ := SliceManifold.exists_val_eq_of_sliceEDist_lt_top (hI (some (St.sub k)))
    (hIn (some (St.sub k))) (hcompat (some (St.sub k))) (f p)
    (hz2.trans ENNReal.ofReal_lt_top)
  have hz3 := (SliceManifold.sliceEDist_eq_riemannianEDistOf (hI (some (St.sub k)))
    (hIn (some (St.sub k))) (hcompat (some (St.sub k))) (f p) w).symm.trans_lt hz2
  obtain ⟨y, hy, hyw⟩ := hcap hz3
  refine ⟨y, hy, ht, ?_⟩
  rw [← hyw]
  rfl

/-- **The stage capture with control holds.** -/
theorem parabolicStageBallCapture : ParabolicStageBallCaptureStatement.{u} := by
  intro I P hI hIn hcompat xs D Tm Tp a b r St ha hb ρ'' r' hρ hρr hr'r v hv
  have h0 : (0 : ℝ) ∈ Icc a b := ⟨ha, hb⟩
  set R : ℝ := (ρ'' + r') / 2 with hRdef
  have hR : 0 < R := by rw [hRdef]; linarith
  have hRr' : R < r' := by rw [hRdef]; linarith
  set L : ℝ := R / ρ'' with hLdef
  have hL1 : 1 < L := by rw [hLdef, one_lt_div hρ]; linarith
  have hRL : R / L = ρ'' := by rw [hLdef]; field_simp
  have hK : IsCompact (riemannianClosedBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ R) :=
    (St.ball _ (by linarith : (R + r) / 2 < r)).1.of_isClosed_subset
      (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _) fun _ hq => subset_closure
        (lt_of_le_of_lt hq ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)))
  have hL2 : 1 < L ^ 2 := by nlinarith
  have hex : ∀ᶠ k in atTop, ∃ q : St.domain,
      q ∈ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r' ∧
      ∃ h : ((xs (St.sub k)).time : ℝ) ∈ (St.chart k).times,
        (St.chart k).toSpaceTime (St.toCarrier k q, ⟨_, h⟩) = v k := by
    filter_upwards [St.metric_tendsto _ hK 0 (1 - (L ^ 2)⁻¹) (by
      have := inv_lt_one_of_one_lt₀ hL2; linarith), hv] with k hk hvk
    have hlow : ∀ y ∈ riemannianClosedBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ R,
        ∀ w : TangentSpace (𝓡 St.dim) y, (St.limit 0).inner y w w ≤
          L ^ 2 * ((St.chart k).metric ((xs (St.sub k)).time : ℝ)).inner (St.toCarrier k y)
            (mfderiv (𝓡 St.dim) (𝓡 (St.chart k).dim) (St.toCarrier k) y w)
            (mfderiv (𝓡 St.dim) (𝓡 (St.chart k).dim) (St.toCarrier k) y w) := by
      intro y hy w
      have h := (inner_comparison_of_metricDerivNormSupOn_lt hK hL2 (hk 0 h0) hy w).1
      simpa only [add_zero, localPullMetric_inner] using h
    rw [← hRL] at hvk
    obtain ⟨q, hq, hrest⟩ := parabolicStage_capture_closedBall St h0 hR (by linarith) (by linarith)
      k hlow hvk
    exact ⟨q, lt_of_le_of_lt hq ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hRr'), hrest⟩
  classical
  refine ⟨fun k => if h : ∃ q : St.domain,
      q ∈ riemannianBallOf (St.limit 0) ⟨St.center, St.center_mem⟩ r' ∧
      ∃ h : ((xs (St.sub k)).time : ℝ) ∈ (St.chart k).times,
        (St.chart k).toSpaceTime (St.toCarrier k q, ⟨_, h⟩) = v k then h.choose
    else ⟨St.center, St.center_mem⟩, ?_⟩
  filter_upwards [hex] with k hk
  rw [dite_eq_left hk]
  exact hk.choose_spec

end RicciFlow.Bamler.Structure
