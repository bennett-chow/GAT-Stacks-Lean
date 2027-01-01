/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueTransitionSmoothChart
import RicciFlow.Bamler.Structure.LimitRowStarSliceBall

/-! # Uniform lower bounds for the pulled back metrics of the slices of a local map

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21(a) and Claim 9.21.1): the analytic input of the near same-time preimages
(`LimitRowGlueNearPreimageLocalStatement`).

* `le_four_mul_of_sphere`: a strict comparison `B₁(L₁ v, L₁ v) < 4 B₂(L₂ v, L₂ v)` of two
  quadratic forms on the unit sphere holds (non-strictly) everywhere.
* `LimitRowGlueLocalAtlas.NPGood A α K₂ k x`: `x = c(p, s)` in a regular chart `c` of
  dimension `dim E`, with an open `V ∋ p` such that `c(V, s) ⊆ K₂`, the slice
  `f = ψ^α_k ∘ c(·, s)` is smooth on `V` and `g'_s ≤ 4 f^* g_k(T_k + s)` on `V`.
* `LimitRowGlueLocalAtlas.exists_nhds_eventually_npGood`: for compacta `K₁ ⊆ interior K₂`,
  `K₂ ⊆ W_α`, every point of `K₁` has a neighbourhood on which `NPGood` holds for all large
  `k`. In a regular chart `c` about `x₀` (times interior since `t(x₀) < 0`) and its manifold
  chart `c'`, a compact coordinate box `Q` about `x₀` maps into `interior K₂`; by `joint_metric`
  the coordinate expressions of `(ψ^α_k)^* g_k` converge uniformly on `Q × sphere` to those of
  `g'` (continuous by `RegularChartMetricCoordContinuousStatement`, positive by
  `sliceMetricCoord_pos`), so `4 (ψ^α_k)^* g_k - g' > 0` there for large `k`
  (`eventually_pos_of_uniform_approx`), and the chain rule through `c'` gives the bound on the
  chart domain.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Function
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Analysis.Manifold.ParamLocalInverse
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

/-- **Quadratic forms compared on the sphere.** If `B₁(L₁ v, L₁ v) < 4 B₂(L₂ v, L₂ v)` for unit
`v`, then `B₁(L₁ v, L₁ v) ≤ 4 B₂(L₂ v, L₂ v)` for every `v` (both sides are `2`-homogeneous). -/
theorem le_four_mul_of_sphere {V W₁ W₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
    (L₁ : V →L[ℝ] W₁) (L₂ : V →L[ℝ] W₂) (B₁ : W₁ →L[ℝ] W₁ →L[ℝ] ℝ)
    (B₂ : W₂ →L[ℝ] W₂ →L[ℝ] ℝ)
    (h : ∀ v ∈ Metric.sphere (0 : V) 1, B₁ (L₁ v) (L₁ v) < 4 * B₂ (L₂ v) (L₂ v)) (v : V) :
    B₁ (L₁ v) (L₁ v) ≤ 4 * B₂ (L₂ v) (L₂ v) := by
  by_cases hv : v = 0
  · simp [hv]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have h1 := h _ hu
  have e1 : B₁ (L₁ (‖v‖⁻¹ • v)) (L₁ (‖v‖⁻¹ • v)) = ‖v‖⁻¹ ^ 2 * B₁ (L₁ v) (L₁ v) := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have e2 : B₂ (L₂ (‖v‖⁻¹ • v)) (L₂ (‖v‖⁻¹ • v)) = ‖v‖⁻¹ ^ 2 * B₂ (L₂ v) (L₂ v) := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [e1, e2] at h1
  have hpos : 0 < ‖v‖⁻¹ ^ 2 := by positivity
  have h2 : ‖v‖⁻¹ ^ 2 * B₁ (L₁ v) (L₁ v) < ‖v‖⁻¹ ^ 2 * (4 * B₂ (L₂ v) (L₂ v)) := by linarith
  exact (lt_of_mul_lt_mul_left h2 hpos.le).le

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Atlas

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
  {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
  {κ : ℕ → ℕ}

/-- **Good points for the local inverses of the slices.** `x = c(p, s)` in a regular chart `c`
of dimension `dim E`, with an open `V ∋ p` such that `c(V, s) ⊆ K₂`, the slice
`f = ψ^α_k ∘ c(·, s)` is smooth on `V`, and `g'_s ≤ 4 f^* g_k(T_k + s)` on `V`. -/
def LimitRowGlueLocalAtlas.NPGood (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ)
    (α : A.ι) (K₂ : Set R.flow.SpaceTime) (k : ℕ) (x : R.flow.SpaceTime) : Prop :=
  ∃ (c : R.flow.RegularChart) (s : c.times) (p : c.Carrier) (V : Set c.Carrier),
    c.toSpaceTime (p, s) = x ∧ IsOpen V ∧ p ∈ V ∧ c.dim = Module.finrank ℝ E ∧
    (∀ y ∈ V, c.toSpaceTime (y, s) ∈ K₂) ∧
    ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ (fun y => A.map α k (c.toSpaceTime (y, s))) V ∧
    ∀ y ∈ V, ∀ u : TangentSpace (𝓡 c.dim) y, (c.metric s).inner y u u ≤
      4 * ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s)).inner
        (A.map α k (c.toSpaceTime (y, s)))
        (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun y => A.map α k (c.toSpaceTime (y, s))) y u)
        (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun y => A.map α k (c.toSpaceTime (y, s))) y u)

/-- **Good points near a compact set, for large `k`.** See the module docstring. -/
theorem LimitRowGlueLocalAtlas.exists_nhds_eventually_npGood
    (A : LimitRowGlueLocalAtlas Z φ R C M a hI hIn hcompat hR κ) (α : A.ι)
    {K₁ K₂ : Set R.flow.SpaceTime} (hK₂ : IsCompact K₂) (hK₁K₂ : K₁ ⊆ interior K₂)
    (hK₂W : K₂ ⊆ A.dom α)
    (hSR : limitRowStar Z φ R C M a hI hIn hcompat ⊆ R.flow.regularPart)
    (hdim : ∀ (c : R.flow.RegularChart) (p : c.Carrier × c.times),
      c.toSpaceTime p ∈ limitRowStar Z φ R C M a hI hIn hcompat → c.dim = Module.finrank ℝ E)
    (hcont : RegularChartMetricCoordContinuousStatement.{u}) :
    ∀ x₀ ∈ K₁, ∃ O ∈ 𝓝 x₀, ∀ᶠ k in atTop, ∀ x ∈ O, A.NPGood α K₂ k x := by
  intro x₀ hx₀
  have hx₀i : x₀ ∈ interior K₂ := hK₁K₂ hx₀
  have hx₀S : x₀ ∈ limitRowStar Z φ R C M a hI hIn hcompat :=
    A.dom_subset α (hK₂W (interior_subset hx₀i))
  obtain ⟨c, hct, ⟨p₀, s₀⟩, hq⟩ := hSR hx₀S
  have htime : (s₀ : ℝ) = (x₀.time : ℝ) := by rw [← hq]; rfl
  have hs₀ : (s₀ : ℝ) < 0 := htime ▸ hx₀S.1.2
  have hctn : c.times ∈ 𝓝 (s₀ : ℝ) := by
    have hI0 : R.times ∈ 𝓝 (s₀ : ℝ) :=
      mem_of_superset (Iic_mem_nhds hs₀) fun z hz => by rw [hR]; exact hz
    rw [htime] at hI0 ⊢
    rwa [nhdsWithin_eq_nhds.2 hI0] at hct
  have hcd : c.dim = Module.finrank ℝ E := hdim c (p₀, s₀) (by rw [hq]; exact hx₀S)
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) p₀ with hc'def
  have hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ _
  have hp₀s : p₀ ∈ c'.source := mem_chart_source _ _
  set z₀ := c' p₀ with hz₀def
  have hz₀t : z₀ ∈ c'.target := c'.map_source hp₀s
  have hpre : c.toSpaceTime ⁻¹' interior K₂ ∈ 𝓝 (p₀, s₀) :=
    c.isOpenEmbedding_toSpaceTime.continuous.continuousAt.preimage_mem_nhds
      (by rw [hq]; exact isOpen_interior.mem_nhds hx₀i)
  obtain ⟨u', hu, v', hv, huv⟩ := mem_nhds_prod_iff.1 hpre
  obtain ⟨u'', hu', hu'v⟩ := (mem_nhds_subtype _ _ _).1 hv
  obtain ⟨δ, hδ, hδu⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem hu' (interior_mem_nhds.2 hctn))
  have hzn : c'.target ∩ c'.symm ⁻¹' u' ∈ 𝓝 z₀ := by
    refine inter_mem (c'.open_target.mem_nhds hz₀t) ?_
    refine (c'.continuousAt_symm hz₀t).preimage_mem_nhds ?_
    rw [hz₀def, c'.left_inv hp₀s]
    exact hu
  obtain ⟨ε, hε, hεu⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hzn
  have hQp : ∀ σ ∈ Metric.closedBall (s₀ : ℝ) δ, ∀ z ∈ Metric.closedBall z₀ ε,
      σ ∈ interior c.times ∧ z ∈ c'.target ∧
        ∀ h : σ ∈ c.times, c.toSpaceTime (c'.symm z, ⟨σ, h⟩) ∈ interior K₂ := by
    intro σ hσ z hz
    exact ⟨(hδu hσ).2, (hεu hz).1, fun h => huv ⟨(hεu hz).2, hu'v (hδu hσ).1⟩⟩
  set Q := Metric.closedBall (s₀ : ℝ) δ ×ˢ Metric.closedBall z₀ ε with hQdef
  have hQc : IsCompact Q := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  -- uniform positivity of `4 (ψ^α_k)^* g_k - g'` on the box
  have hpos : ∀ᶠ k in atTop, ∀ y ∈ Q,
      ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin c.dim)) 1,
      0 < 4 * lrstRowMetricCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (A.map α k) c c'
        (y.1, y.2, v, v) - lrstChartMetricCoord c c' (y.1, y.2, v, v) := by
    set B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1 with hB
    set S := (fun x : (ℝ × EuclideanSpace ℝ (Fin c.dim)) ×
        (EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim)) =>
        (x.1.1, x.1.2, x.2)) '' (Q ×ˢ (B ×ˢ B)) with hS
    have hSc : IsCompact S :=
      (hQc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).image
        (by fun_prop)
    have hSs : S ⊆ lrstChartRegion c c' (A.dom α) := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hQp x.1.1 hx.1.1 x.1.2 hx.1.2
      exact ⟨h1, h2, fun h => hK₂W (interior_subset (h3 h))⟩
    have hm := A.joint_metric α c c' hc' S hSc hSs 0
    refine eventually_pos_of_uniform_approx hQc
      (Φ := fun y v => 3 * lrstChartMetricCoord c c' (y.1, y.2, v, v)) ?_ ?_ ?_
    · intro ε' hε'
      obtain ⟨k0, hk0⟩ := hm (ε' / 4) (by positivity)
      refine eventually_atTop.mpr ⟨k0, fun k hk y hy v hv => ?_⟩
      have hvB := Metric.sphere_subset_closedBall hv
      have h := hk0 k hk 0 le_rfl (y.1, y.2, v, v) ⟨(y, (v, v)), ⟨hy, hvB, hvB⟩, rfl⟩
      simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
      rw [abs_le] at h ⊢
      constructor <;> linarith [h.1, h.2]
    · have h := (hcont R.flow c c' hc').mono fun q (hq : q ∈ Q ×ˢ Metric.sphere 0 1) =>
        (⟨⟨(hQp q.1.1 hq.1.1 q.1.2 hq.1.2).1, (hQp q.1.1 hq.1.1 q.1.2 hq.1.2).2.1⟩,
          mem_univ _⟩ : q ∈ (interior c.times ×ˢ c'.target) ×ˢ univ)
      exact continuousOn_const.mul h
    · intro y hy v hv
      refine mul_pos (by norm_num) (sliceMetricCoord_pos (c.metric y.1) hc'
        (hQp y.1 hy.1 y.2 hy.2).2.1 fun h0 => ?_)
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hv
      exact zero_ne_one hv
  -- the neighbourhood `O = c(V × J)`
  set V : Set c.Carrier := c'.source ∩ c' ⁻¹' Metric.ball z₀ ε with hVdef
  set J : Set c.times := Subtype.val ⁻¹' Metric.ball (s₀ : ℝ) δ with hJdef
  have hVo : IsOpen V := c'.continuousOn.isOpen_inter_preimage c'.open_source Metric.isOpen_ball
  have hJo : IsOpen J := Metric.isOpen_ball.preimage continuous_subtype_val
  refine ⟨c.toSpaceTime '' (V ×ˢ J),
    (c.isOpenEmbedding_toSpaceTime.isOpenMap _ (hVo.prod hJo)).mem_nhds
      ⟨(p₀, s₀), ⟨⟨hp₀s, Metric.mem_ball_self hε⟩, Metric.mem_ball_self hδ⟩, hq⟩, ?_⟩
  filter_upwards [hpos, A.eventually_slice_smooth α K₂ hK₂ hK₂W] with k hk hsm
  rintro _ ⟨⟨y₁, s⟩, ⟨hy₁, hs⟩, rfl⟩
  have hVK : ∀ y ∈ V, c.toSpaceTime (y, s) ∈ interior K₂ := by
    intro y hy
    have h := (hQp s (Metric.ball_subset_closedBall hs) (c' y)
      (Metric.ball_subset_closedBall hy.2)).2.2 s.2
    rw [c'.left_inv hy.1] at h
    exact h
  have hsmV : ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ (fun y => A.map α k (c.toSpaceTime (y, s))) V :=
    (hsm c s s.2).mono fun y hy => (interior_subset (hVK y hy) : c.toSpaceTime (y, s) ∈ K₂)
  refine ⟨c, s, y₁, V, rfl, hVo, hy₁, hcd, fun y hy => interior_subset (hVK y hy), hsmV, ?_⟩
  intro y hy u
  set f : c.Carrier → (Z (φ (κ k))).M := fun y => A.map α k (c.toSpaceTime (y, s)) with hfdef
  have hm := IsManifold.subset_maximalAtlas (I := 𝓡 c.dim) (n := ∞) hc'
  have hleft : c'.symm (c' y) = y := c'.left_inv hy.1
  have hsymmD : MDifferentiableAt (𝓡 c.dim) (𝓡 c.dim) c'.symm (c' y) :=
    (contMDiffAt_symm_of_mem_maximalAtlas hm (c'.map_source hy.1)).mdifferentiableAt (by simp)
  have hc'D : MDifferentiableAt (𝓡 c.dim) (𝓡 c.dim) c' y :=
    (contMDiffAt_of_mem_maximalAtlas hm hy.1).mdifferentiableAt (by simp)
  have hP₀V : c'.symm (c' y) ∈ V := by rw [hleft]; exact hy
  have hfP : MDifferentiableAt (𝓡 c.dim) 𝓘(ℝ, E) f (c'.symm (c' y)) :=
    (hsmV.contMDiffAt (hVo.mem_nhds hP₀V)).mdifferentiableAt (by simp)
  -- the chain rules through the chart `c'`
  have hid : mfderiv (𝓡 c.dim) (𝓡 c.dim) (c'.symm ∘ c') y =
      mfderiv (𝓡 c.dim) (𝓡 c.dim) id y :=
    Filter.EventuallyEq.mfderiv_eq ((c'.eventually_left_inverse hy.1).mono fun q hq => hq)
  have e₁ : mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm (c' y)
      (mfderiv (𝓡 c.dim) (𝓡 c.dim) c' y u) = u := by
    have h := congrArg (fun T => T u) (mfderiv_comp y hsymmD hc'D)
    rw [hid, mfderiv_id] at h
    exact h.symm
  have hchain : mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (lrstSliceRead (A.map α k) c c' s s.2) (c' y) =
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f (c'.symm (c' y))).comp
        (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm (c' y)) :=
    mfderiv_comp (c' y) hfP hsymmD
  have e₂ : mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (lrstSliceRead (A.map α k) c c' s s.2) (c' y)
      (mfderiv (𝓡 c.dim) (𝓡 c.dim) c' y u) =
      mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f (c'.symm (c' y))
        (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm (c' y) (mfderiv (𝓡 c.dim) (𝓡 c.dim) c' y u)) :=
    congrArg (fun T => T (mfderiv (𝓡 c.dim) (𝓡 c.dim) c' y u)) hchain
  -- the sphere comparison at the coordinate point `c' y`
  have hQy : ((s : ℝ), c' y) ∈ Q :=
    ⟨Metric.ball_subset_closedBall hs, Metric.ball_subset_closedBall hy.2⟩
  have hsph : ∀ v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin c.dim)) 1,
      (c.metric s).inner (c'.symm (c' y)) (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm (c' y) v)
          (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm (c' y) v) <
        4 * ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s)).inner
          (lrstSliceRead (A.map α k) c c' s s.2 (c' y))
          (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (lrstSliceRead (A.map α k) c c' s s.2) (c' y) v)
          (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (lrstSliceRead (A.map α k) c c' s s.2) (c' y) v) := by
    intro v hv
    have h := hk ((s : ℝ), c' y) hQy v hv
    simp only [lrstRowMetricCoord, lrstChartMetricCoord, s.2, ↓reduceDIte] at h
    have h' : 0 < 4 * ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s)).inner
          (lrstSliceRead (A.map α k) c c' s s.2 (c' y))
          (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (lrstSliceRead (A.map α k) c c' s s.2) (c' y) v)
          (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (lrstSliceRead (A.map α k) c c' s s.2) (c' y) v) -
        (c.metric s).inner (c'.symm (c' y)) (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm (c' y) v)
          (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm (c' y) v) := h
    linarith
  have hall := le_four_mul_of_sphere (V := EuclideanSpace ℝ (Fin c.dim))
    (W₁ := EuclideanSpace ℝ (Fin c.dim)) (W₂ := E)
    (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm (c' y))
    (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (lrstSliceRead (A.map α k) c c' s s.2) (c' y))
    ((c.metric s).inner (c'.symm (c' y)))
    (((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s)).inner
      (lrstSliceRead (A.map α k) c c' s s.2 (c' y))) hsph
    (mfderiv (𝓡 c.dim) (𝓡 c.dim) c' y u)
  -- transport to the point `y`
  let Q₁ : c.Carrier → EuclideanSpace ℝ (Fin c.dim) → ℝ := fun P w => (c.metric s).inner P w w
  let G₂ : E → ℝ := fun w =>
    ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s)).inner (f (c'.symm (c' y))) w w
  let Q₂ : c.Carrier → EuclideanSpace ℝ (Fin c.dim) → ℝ := fun P w =>
    ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s)).inner (f P)
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f P w) (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f P w)
  have hfin : Q₁ (c'.symm (c' y)) u ≤ 4 * Q₂ (c'.symm (c' y)) u := by
    calc Q₁ (c'.symm (c' y)) u
        = Q₁ (c'.symm (c' y))
            (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm (c' y) (mfderiv (𝓡 c.dim) (𝓡 c.dim) c' y u)) :=
          (congrArg (Q₁ (c'.symm (c' y))) e₁).symm
      _ ≤ 4 * G₂ (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (lrstSliceRead (A.map α k) c c' s s.2) (c' y)
            (mfderiv (𝓡 c.dim) (𝓡 c.dim) c' y u)) := hall
      _ = 4 * G₂ (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f (c'.symm (c' y))
            (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm (c' y)
              (mfderiv (𝓡 c.dim) (𝓡 c.dim) c' y u))) := congrArg (fun w => 4 * G₂ w) e₂
      _ = 4 * G₂ (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f (c'.symm (c' y)) u) :=
          congrArg (fun w => 4 * G₂ (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f (c'.symm (c' y)) w)) e₁
      _ = 4 * Q₂ (c'.symm (c' y)) u := rfl
  rw [hleft] at hfin
  exact hfin

end Atlas

end RicciFlow.Bamler.Structure
