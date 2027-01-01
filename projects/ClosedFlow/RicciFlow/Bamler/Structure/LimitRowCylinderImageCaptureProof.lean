/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowCylinderImageCaptureChildren
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsSlice

/-! # Child 9a-1a: capture of a large row ball at one chart time

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31(a) at
order `0`; journal Theorem 9.21(a)).

`limitRowChartBallCapture` proves `LimitRowChartBallCaptureStatement`
(`LimitRowCylinderImageCaptureChildren.lean`).

*Proof.* Write `f_k = ψ_k(c(·, t₀))`.

* `LimitRowSpacetimeMapsAlong'.exists_open_slice_lower`: every point `z` of the chart carrier has
  an open neighbourhood `O` on which, for large `k`, `c(y, t₀) ∈ U_k` and
  `g_c(t₀) ≤ 2 f_k^* g_k(T_k + t₀)`. In the chart `c' = chartAt z`, on a closed coordinate ball
  `K_b` the coefficients of `g_c(t₀)` are `≥ μ` on unit vectors (`exists_coercive_of_pos_on`),
  and by `slice_metric` at order `0` those of `f_k^* g_k` are within `μ / 2` of them; homogeneity
  (`le_mul_norm_sq_of_sphere`) and the chain rule through `c'⁻¹` give the bound on tangent vectors.
* `exists_open_eventually_of_isCompact`: finitely many such `O` cover the compact closed ball
  `K₀ = B̄_{g_c(t₀)}(q, r₀)`, giving one open `V ⊇ K₀`.
* On `V` the map `f_k` is smooth (`slice_smooth`), has injective differential, so is a local
  diffeomorphism (`dim c = dim E`, `dim_eq`), and is injective (`injOn`);
  `ball_subset_image_of_metric_lower_on_opens` with `L = √2` captures the ball of radius
  `r₀ / √2 ≥ r₀ / 2`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **From local to uniform on a compact set, with an open neighbourhood**: if every point of a
compact `K` has an open neighbourhood on which `P k` eventually holds, then some open `V ⊇ K`
has `P k` on it eventually. -/
theorem exists_open_eventually_of_isCompact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {P : ℕ → X → Prop}
    (hloc : ∀ z ∈ K, ∃ O : Set X, IsOpen O ∧ z ∈ O ∧ ∀ᶠ k in atTop, ∀ y ∈ O, P k y) :
    ∃ V : Set X, IsOpen V ∧ K ⊆ V ∧ ∀ᶠ k in atTop, ∀ y ∈ V, P k y := by
  refine hK.induction_on
    (p := fun S => ∃ V : Set X, IsOpen V ∧ S ⊆ V ∧ ∀ᶠ k in atTop, ∀ y ∈ V, P k y)
    ⟨∅, isOpen_empty, empty_subset _, Eventually.of_forall fun _ _ h => h.elim⟩
    (fun s t hst ⟨V, hV, htV, hev⟩ => ⟨V, hV, hst.trans htV, hev⟩)
    (fun s t ⟨V, hV, hsV, hev⟩ ⟨W, hW, htW, hev'⟩ =>
      ⟨V ∪ W, hV.union hW, union_subset_union hsV htW, by
        filter_upwards [hev, hev'] with k h1 h2 y hy
        exact hy.elim (h1 y) (h2 y)⟩)
    (fun z hz => ?_)
  obtain ⟨O, hO, hzO, hev⟩ := hloc z hz
  exact ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hzO), O, hO, subset_rfl, hev⟩

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))}
  {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {κ : ℕ → ℕ}

/-- **The slices of the glued maps are eventually `g_c / 2`-expanding near a point** (Theorem
9.31(a) at order `0`; see the module docstring). -/
theorem LimitRowSpacetimeMapsAlong'.exists_open_slice_lower
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat κ) (c : R.flow.RegularChart)
    {t₀ : ℝ} (ht₀ : t₀ ∈ c.times)
    (hstar : ∀ q' : c.Carrier,
      c.toSpaceTime (q', ⟨t₀, ht₀⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat)
    (z : c.Carrier) :
    ∃ O : Set c.Carrier, IsOpen O ∧ z ∈ O ∧ ∀ᶠ k in atTop, ∀ y ∈ O,
      c.toSpaceTime (y, ⟨t₀, ht₀⟩) ∈ D.domain k ∧ ∀ v : TangentSpace (𝓡 c.dim) y,
        (c.metric t₀).inner y v v ≤
          2 * ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + t₀)).inner
            (D.map k (c.toSpaceTime (y, ⟨t₀, ht₀⟩)))
            (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun y' => D.map k (c.toSpaceTime (y', ⟨t₀, ht₀⟩))) y v)
            (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun y' => D.map k (c.toSpaceTime (y', ⟨t₀, ht₀⟩))) y
              v) := by
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) z with hc'def
  have hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ z
  have hzs : z ∈ c'.source := mem_chart_source _ z
  obtain ⟨ε, hε, hεt⟩ := Metric.isOpen_iff.1 c'.open_target (c' z) (c'.map_source hzs)
  set Kb := Metric.closedBall (c' z) (ε / 2) with hKb
  have hKbc : IsCompact Kb := isCompact_closedBall _ _
  have hKbt : Kb ⊆ c'.target := (Metric.closedBall_subset_ball (by linarith)).trans hεt
  have hcs : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  have hmd : c'.MDifferentiable (𝓡 c.dim) (𝓡 c.dim) := mdifferentiable_of_mem_atlas hc'
  -- coercivity of the limit coefficients on `K_b`
  obtain ⟨μ, hμ, hcoer⟩ := exists_coercive_of_pos_on hKbc
    (B := pullbackMetricCoefficients (c.metric t₀) c'.symm)
    ((contDiffOn_pullback_metric_coefficients _ c'.open_target hcs).continuousOn.mono hKbt)
    (fun z' hz' v hv => pullbackMetricCoefficients_pos (c.metric t₀)
      (hmd.symm.mfderiv_injective (hKbt hz')) hv)
  -- `C⁰` convergence of the slice coefficients
  obtain ⟨k₀, hk₀⟩ := D.slice_metric c t₀ ht₀ c' hc' Kb hKbt hKbc (fun _ _ => hstar _) 0
    (μ / 2) (half_pos hμ)
  -- the chart image of `K_b` is a compact subset of `ℛ*`
  have hιc : Continuous fun y : c.Carrier => c.toSpaceTime (y, ⟨t₀, ht₀⟩) :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
  set T := (fun z' => c.toSpaceTime (c'.symm z', ⟨t₀, ht₀⟩)) '' Kb with hT
  have hTc : IsCompact T :=
    hKbc.image_of_continuousOn (hιc.comp_continuousOn (c'.continuousOn_symm.mono hKbt))
  have hTs : T ⊆ limitRowStar Z φ R C M a hI hIn hcompat := by
    rintro _ ⟨z', -, rfl⟩
    exact hstar _
  refine ⟨c'.source ∩ c' ⁻¹' Metric.ball (c' z) (ε / 2),
    c'.continuousOn.isOpen_inter_preimage c'.open_source Metric.isOpen_ball,
    ⟨hzs, Metric.mem_ball_self (half_pos hε)⟩, ?_⟩
  filter_upwards [eventually_ge_atTop k₀, D.exhausts T hTc hTs] with k hk hkT
  intro y hy
  obtain ⟨z', hz', rfl⟩ : ∃ z' ∈ Kb, c'.symm z' = y :=
    ⟨c' y, Metric.ball_subset_closedBall hy.2, c'.left_inv hy.1⟩
  have hdom : c.toSpaceTime (c'.symm z', ⟨t₀, ht₀⟩) ∈ D.domain k := hkT ⟨z', hz', rfl⟩
  refine ⟨hdom, ?_⟩
  set g := (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + t₀) with hg
  set f : c.Carrier → (Z (φ (κ k))).M := fun y' => D.map k (c.toSpaceTime (y', ⟨t₀, ht₀⟩))
    with hf
  have hWo : IsOpen {y' : c.Carrier | c.toSpaceTime (y', ⟨t₀, ht₀⟩) ∈ D.domain k} :=
    (D.domain_open k).preimage hιc
  have hfd : MDifferentiableAt (𝓡 c.dim) 𝓘(ℝ, E) f (c'.symm z') :=
    ((D.slice_smooth c k t₀ ht₀).contMDiffAt (hWo.mem_nhds hdom)).mdifferentiableAt (by simp)
  have hsd : MDifferentiableAt (𝓡 c.dim) (𝓡 c.dim) c'.symm z' :=
    hmd.symm.mdifferentiableAt (by rw [c'.symm_source]; exact hKbt hz')
  -- the coordinate comparison on unit vectors, then on all vectors
  set Pr := pullbackMetricCoefficients g (f ∘ c'.symm) z' with hPr
  set Ps := pullbackMetricCoefficients (c.metric t₀) c'.symm z' with hPs
  have hunit : ∀ u : EuclideanSpace ℝ (Fin c.dim), ‖u‖ = 1 → 0 ≤ (2 • Pr - Ps) u u := by
    intro u hu
    have hu1 : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1 :=
      mem_closedBall_zero_iff.2 hu.le
    have hb := hk₀ k hk 0 le_rfl (z', u, u) ⟨hz', hu1, hu1⟩
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hb
    change |Pr u u - Ps u u| ≤ μ / 2 at hb
    have hc := hcoer z' hz' u hu
    simp only [sub_apply, two_smul, add_apply]
    linarith [(abs_le.1 hb).1]
  have hall : ∀ u, Ps u u ≤ 2 * Pr u u := by
    intro u
    have h := le_mul_norm_sq_of_sphere hunit u
    simp only [zero_mul, sub_apply, two_smul, add_apply] at h
    linarith
  -- transfer to tangent vectors through `c'⁻¹`
  intro v
  obtain ⟨u, rfl⟩ := (hmd.symm.mfderiv_bijective (x := z')
    (by rw [c'.symm_source]; exact hKbt hz')).2 v
  have hcomp : mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (f ∘ c'.symm) z' =
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f (c'.symm z')).comp
        (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm z') := mfderiv_comp z' hfd hsd
  have h1 : Ps u u = (c.metric t₀).inner (c'.symm z')
      (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm z' u) (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm z' u) :=
    rfl
  have h2 : Pr u u = g.inner (f (c'.symm z'))
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f (c'.symm z') (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm z' u))
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f (c'.symm z') (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm z' u)) := by
    change g.inner (f (c'.symm z')) (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (f ∘ c'.symm) z' u)
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (f ∘ c'.symm) z' u) = _
    rw [hcomp]
    rfl
  have h3 := hall u
  rw [h1, h2] at h3
  exact h3

omit [NeZero (Module.finrank ℝ E)] in
/-- **Child 9a-1a: capture of a large row ball at one chart time** (see the module
docstring). -/
theorem limitRowChartBallCapture : LimitRowChartBallCaptureStatement.{u} E := by
  intro _ Y Z htol φ R C hZ a M hlt hS hI hIn hcompat D c t₀ ht₀ hstar q r₀ hr₀ hK₀c
  set K₀ := riemannianClosedBallOf (c.metric t₀) q r₀ with hK₀
  have hd : c.dim = Module.finrank ℝ E := D.dim_eq c (q, ⟨t₀, ht₀⟩) (hstar q)
  obtain ⟨V, hVo, hK₀V, hev⟩ := exists_open_eventually_of_isCompact hK₀c
    fun z _ => D.exists_open_slice_lower c ht₀ hstar z
  have hιc : Continuous fun y : c.Carrier => c.toSpaceTime (y, ⟨t₀, ht₀⟩) :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
  filter_upwards [hev] with k hk
  intro y hy
  set g := (Z (φ k)).S.base.metric ((Z (φ k)).T + t₀) with hg
  set f : c.Carrier → (Z (φ k)).M := fun y' => D.map k (c.toSpaceTime (y', ⟨t₀, ht₀⟩))
    with hf
  have hWo : IsOpen {y' : c.Carrier | c.toSpaceTime (y', ⟨t₀, ht₀⟩) ∈ D.domain k} :=
    (D.domain_open k).preimage hιc
  have hloc : ∀ y' ∈ V, IsLocalDiffeomorphAt (𝓡 c.dim) 𝓘(ℝ, E) ∞ f y' := by
    intro y' hy'
    obtain ⟨hdom, hlow⟩ := hk y' hy'
    have hinjd : Function.Injective (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f y') := by
      intro u₁ u₂ h12
      by_contra hne
      have hne' : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
      have hp := (c.metric t₀).pos y' (u₁ - u₂) hne'
      have hl : (c.metric t₀).inner y' (u₁ - u₂) (u₁ - u₂) ≤
          2 * g.inner (f y') (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f y' (u₁ - u₂))
            (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f y' (u₁ - u₂)) := hlow (u₁ - u₂)
      have h0 : mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f y' (u₁ - u₂) = 0 := by
        rw [map_sub, h12, sub_self]
      rw [h0] at hl
      simp only [map_zero, mul_zero] at hl
      linarith
    have hdim : Module.finrank ℝ (TangentSpace (𝓡 c.dim) y') =
        Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) (f y')) := by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)) = Module.finrank ℝ E
      rw [finrank_euclideanSpace_fin, hd]
    refine
      DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
      hWo hdom (D.slice_smooth c k t₀ ht₀)
      ⟨((mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f y' : TangentSpace (𝓡 c.dim) y' →ₗ[ℝ]
        TangentSpace 𝓘(ℝ, E) (f y')).linearEquivOfInjective hinjd
          hdim).toContinuousLinearEquiv, ?_⟩
    ext v
    rfl
  let U : TopologicalSpace.Opens c.Carrier := ⟨V, hVo⟩
  let f' : U → (Z (φ k)).M := fun z => f z
  have hf' : IsLocalDiffeomorph (𝓡 c.dim) 𝓘(ℝ, E) ∞ f' :=
    DifferentialGeometry.isLocalDiffeomorph_restrict_open U (fun z => hloc z.val z.2)
  have hinj' : Function.Injective f' := by
    intro z₁ z₂ h12
    have hxx := D.injOn k _ (hk _ z₁.2).1 _ (hk _ z₂.2).1 rfl h12
    have hpp := c.isOpenEmbedding_toSpaceTime.injective hxx
    exact Subtype.ext (congrArg Prod.fst hpp)
  have hqK : q ∈ K₀ := by
    change riemannianEDistOf (c.metric t₀) q q ≤ ENNReal.ofReal r₀
    rw [riemannianEDistOf_self]
    exact zero_le
  have hL : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hcap := ball_subset_image_of_metric_lower_on_opens g (c.metric t₀) U f' hf' hinj'
    ⟨q, hK₀V hqK⟩ hr₀ hL hK₀c hK₀V (fun z _ v => by
      rw [Real.sq_sqrt zero_le_two,
        show mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f' z = mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f z.val from
          DifferentialGeometry.mfderiv_restrict_open f U z]
      exact (hk z.val z.2).2 v)
  have hrr : r₀ / 2 ≤ r₀ / Real.sqrt 2 := by
    refine div_le_div_of_nonneg_left hr₀.le hL ?_
    nlinarith [Real.sq_sqrt (zero_le_two : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  obtain ⟨z, hz, hzy⟩ := hcap
    (show y ∈ riemannianBallOf g (f' ⟨q, hK₀V hqK⟩) (r₀ / Real.sqrt 2) from
      hy.trans_le (ENNReal.ofReal_le_ofReal hrr))
  exact ⟨z.val, hz, hzy⟩

end RicciFlow.Bamler.Structure
