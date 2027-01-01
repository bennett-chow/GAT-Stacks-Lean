/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550KernelWeakTranslationChildren
import RicciFlow.Bamler.Structure.LimitRowCylinderImageCaptureProof

/-! # Theorem 15.50 (iv): regularity and bounds of the row transplants

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.50
(`Thm_limit_from_strong_splitting`, TeX line 5331), proof, TeX lines 5352–5383.
`thm1550RowTransplantRegularity` proves the frozen child
`Thm1550RowTransplantRegularityStatement` (`Thm1550KernelWeakTranslationChildren.lean`).

*Generic part.* Let `m : N → P` be smooth and injective on an open `U ⊇ supp w` and a local
diffeomorphism at the points of `supp w`, `w` smooth with compact support. Then the transplant
`e = w ∘ m⁻¹` (`thm1550Transplant`, extended by `0`) equals `w ∘ m⁻¹_loc` near `m(supp w)` and
vanishes on the open complement of the compact `m(supp w)`, so it is smooth
(`thm1550Transplant_contMDiff`). If moreover `g ≤ 2 m^* g'` on `supp w` and `|∇w|²_g ≤ G`, then
`|∇e|²_{g'} ≤ 2 G` (`thm1550Transplant_gradient_le`): with `X = ∇e = dm Y`,
`|X|² = de(X) = dw(Y) = ⟨∇w, Y⟩` and `0 ≤ |∇w - Y/2|² ≤ G - |X|² + |X|²/2`.

*Rows.* For a compact `K` of a chart slice in `ℛ*`, the `C⁰` part of `slice_metric` gives an
open `V ⊇ K` on which, eventually, the slice map lies in the domain, `g∞ ≤ 2 ψ^* g_k` (as in
`LimitRowSpacetimeMapsAlong'.exists_open_slice_lower`), so it is smooth, injective (`injOn`) and
a local diffeomorphism (`dim_eq`, inverse function theorem). Domination: `density_lower` at
`σ = 0` on the compact `c₁(supp w, s₁)` gives `K_k ≥ c > 0` on `m₁(supp w)`, and off it the
transplant vanishes and `K_k > 0` (kernel positivity, the band eventually contains `T_k + s₁`).
An empty chart `c₁` makes the transplant `0` (`Λ = 0`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Generic transplants -/

section Generic

/-- On the injectivity domain, the transplant of `w` (vanishing off `S`) is `w ∘ m⁻¹`. -/
theorem thm1550Transplant_apply_of_injOn {N P : Type*} {m : N → P} {U S : Set N} {w : N → ℝ}
    (hinj : InjOn m U) (hSU : S ⊆ U) (hw0 : ∀ q ∉ S, w q = 0) {q : N} (hq : q ∈ U) :
    thm1550Transplant m S w (m q) = w q := by
  unfold thm1550Transplant
  split_ifs with h
  · rw [hinj (hSU h.choose_spec.1) hq h.choose_spec.2]
  · by_contra hne
    exact h ⟨q, by_contra fun hqS => hne (hw0 q hqS).symm, rfl⟩

/-- Off `m(S)` the transplant vanishes. -/
theorem thm1550Transplant_eq_zero_of_notMem {N P : Type*} {m : N → P} {S : Set N} {w : N → ℝ}
    {x : P} (hx : x ∉ m '' S) : thm1550Transplant m S w x = 0 := by
  unfold thm1550Transplant
  split_ifs with h
  · exact absurd ⟨h.choose, h.choose_spec.1, h.choose_spec.2⟩ hx
  · rfl

variable {d : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
  [IsManifold (𝓡 d) ∞ N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace E P] [IsManifold 𝓘(ℝ, E) ∞ P]

omit [FiniteDimensional ℝ E] [IsManifold (𝓡 d) ∞ N] [IsManifold 𝓘(ℝ, E) ∞ P] in
/-- Near `m q`, `q` in the injectivity domain, the transplant is `w` composed with a local
inverse of `m`. -/
theorem thm1550Transplant_eventuallyEq {m : N → P} {U : Set N} {w : N → ℝ}
    (hU : IsOpen U) (hinj : InjOn m U) (hwU : tsupport w ⊆ U) {q : N} (hq : q ∈ U)
    (hloc : IsLocalDiffeomorphAt (𝓡 d) 𝓘(ℝ, E) ∞ m q) :
    thm1550Transplant m (tsupport w) w =ᶠ[𝓝 (m q)] w ∘ hloc.localInverse := by
  have hopen : IsOpen (hloc.localInverse.source ∩ hloc.localInverse ⁻¹' U) :=
    hloc.contMDiffOn_localInverse.continuousOn.isOpen_inter_preimage
      hloc.localInverse.open_source hU
  have hmem : m q ∈ hloc.localInverse.source ∩ hloc.localInverse ⁻¹' U := by
    refine ⟨hloc.localInverse_mem_source, ?_⟩
    change hloc.localInverse (m q) ∈ U
    rw [hloc.localInverse_left_inv hloc.localInverse_mem_target]
    exact hq
  filter_upwards [hopen.mem_nhds hmem] with y hy
  have h1 := hloc.localInverse_right_inv hy.1
  calc thm1550Transplant m (tsupport w) w y
      = thm1550Transplant m (tsupport w) w (m (hloc.localInverse y)) := by rw [h1]
    _ = w (hloc.localInverse y) := thm1550Transplant_apply_of_injOn hinj hwU
          (fun _ h => image_eq_zero_of_notMem_tsupport h) hy.2

omit [FiniteDimensional ℝ E] [IsManifold (𝓡 d) ∞ N] [IsManifold 𝓘(ℝ, E) ∞ P] in
/-- **The transplant is smooth.** -/
theorem thm1550Transplant_contMDiff [T2Space P] {m : N → P} {U : Set N} {w : N → ℝ}
    (hU : IsOpen U) (hm : ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ m U) (hinj : InjOn m U)
    (hloc : ∀ q ∈ tsupport w, IsLocalDiffeomorphAt (𝓡 d) 𝓘(ℝ, E) ∞ m q)
    (hw : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ w) (hwc : HasCompactSupport w) (hwU : tsupport w ⊆ U) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (thm1550Transplant m (tsupport w) w) := by
  have hcl : IsClosed (m '' tsupport w) :=
    (IsCompact.image_of_continuousOn hwc (hm.continuousOn.mono hwU)).isClosed
  intro z
  by_cases hz : z ∈ m '' tsupport w
  · obtain ⟨q, hq, rfl⟩ := hz
    have hl := hloc q hq
    exact (hw.contMDiffAt.comp (m q) hl.contMDiffAt_localInverse).congr_of_eventuallyEq
      (thm1550Transplant_eventuallyEq hU hinj hwU (hwU hq) hl)
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds hz] with y hy
    exact thm1550Transplant_eq_zero_of_notMem hy

/-- **The gradient of the transplant.** If `g ≤ 2 m^* g'` on `supp w` and `|∇w|²_g ≤ G` there,
then `|∇e|²_{g'} ≤ 2 G` everywhere. -/
theorem thm1550Transplant_gradient_le [T2Space P] (g : SmoothRiemannianMetric (𝓡 d) N)
    (g' : SmoothRiemannianMetric 𝓘(ℝ, E) P) {m : N → P} {U : Set N} {w : N → ℝ} {G : ℝ}
    (hU : IsOpen U) (hm : ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ m U) (hinj : InjOn m U)
    (hloc : ∀ q ∈ tsupport w, IsLocalDiffeomorphAt (𝓡 d) 𝓘(ℝ, E) ∞ m q)
    (hw : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ w) (hwc : HasCompactSupport w) (hwU : tsupport w ⊆ U)
    (hlow : ∀ q ∈ tsupport w, ∀ Y : TangentSpace (𝓡 d) q, g.inner q Y Y ≤
      2 * g'.inner (m q) (mfderiv (𝓡 d) 𝓘(ℝ, E) m q Y) (mfderiv (𝓡 d) 𝓘(ℝ, E) m q Y))
    (hG0 : 0 ≤ G)
    (hG : ∀ q ∈ tsupport w, g.inner q (gradientFun g w q) (gradientFun g w q) ≤ G) (z : P) :
    g'.inner z (gradientFun g' (thm1550Transplant m (tsupport w) w) z)
      (gradientFun g' (thm1550Transplant m (tsupport w) w) z) ≤ 2 * G := by
  set e := thm1550Transplant m (tsupport w) w with he
  have hcl : IsClosed (m '' tsupport w) :=
    (IsCompact.image_of_continuousOn hwc (hm.continuousOn.mono hwU)).isClosed
  by_cases hz : z ∈ m '' tsupport w
  · obtain ⟨q, hq, rfl⟩ := hz
    have hl := hloc q hq
    have hed : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ e :=
      thm1550Transplant_contMDiff hU hm hinj hloc hw hwc hwU
    set X := gradientFun g' e (m q) with hX
    obtain ⟨Y, hY⟩ : ∃ Y : TangentSpace (𝓡 d) q, mfderiv (𝓡 d) 𝓘(ℝ, E) m q Y = X :=
      ⟨(hl.mfderivToContinuousLinearEquiv (by simp)).symm X,
        (hl.mfderivToContinuousLinearEquiv (by simp)).apply_symm_apply X⟩
    -- `e ∘ m = w` near `q`
    have heq : e ∘ m =ᶠ[𝓝 q] w := by
      filter_upwards [hU.mem_nhds (hwU hq)] with y hy
      exact thm1550Transplant_apply_of_injOn hinj hwU
        (fun _ h => image_eq_zero_of_notMem_tsupport h) hy
    have hmv : mvfderiv (𝓡 d) (e ∘ m) q = mvfderiv (𝓡 d) w q := by
      unfold mvfderiv
      rw [heq.mfderiv_eq, heq.eq_of_nhds]
      rfl
    have hA : g'.inner (m q) X X = g.inner q (gradientFun g w q) Y := by
      rw [inner_gradientFun g w q Y, ← hmv, ← hY,
        MDifferentiableAt.mvfderiv_comp_apply ((hed (m q)).mdifferentiableAt (by simp))
          (hl.mdifferentiableAt (by simp)), hY, hX, inner_gradientFun]
    have hb := hlow q hq Y
    rw [hY, hA] at hb
    have h0 := metric_inner_self_nonneg g q (gradientFun g w q - (1 / 2 : ℝ) • Y)
    simp only [map_sub, map_smul, sub_apply, smul_apply,
      smul_eq_mul] at h0
    rw [g.symm q Y (gradientFun g w q)] at h0
    have hGq := hG q hq
    rw [hA]
    nlinarith
  · have hz0 : e =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [hcl.isOpen_compl.mem_nhds hz] with y hy
      exact thm1550Transplant_eq_zero_of_notMem hy
    rw [gradientFun_eq_zero_of_mfderiv_eq_zero g' e
      (by rw [hz0.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero])]
    simp only [map_zero]
    linarith

end Generic

/-! ## The slice maps near a compact set -/

section Rows

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))}
  {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}

/-- Every point of a chart slice in `ℛ*` has an open neighbourhood on which, eventually, the
slice map lies in the domain and `g∞ ≤ 2 ψ_k^* g_k` (the argument of
`LimitRowSpacetimeMapsAlong'.exists_open_slice_lower`, for `LimitRowSpacetimeMaps`). -/
private theorem thm1550RTR_exists_open_slice_lower
    (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat) (c : R.flow.RegularChart)
    {t₀ : ℝ} (ht₀ : t₀ ∈ c.times)
    (hstar : ∀ q' : c.Carrier,
      c.toSpaceTime (q', ⟨t₀, ht₀⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat)
    (z : c.Carrier) :
    ∃ O : Set c.Carrier, IsOpen O ∧ z ∈ O ∧ ∀ᶠ k in atTop, ∀ y ∈ O,
      c.toSpaceTime (y, ⟨t₀, ht₀⟩) ∈ D.domain k ∧ ∀ v : TangentSpace (𝓡 c.dim) y,
        (c.metric t₀).inner y v v ≤
          2 * ((Z (φ k)).S.base.metric ((Z (φ k)).T + t₀)).inner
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
  set g := (Z (φ k)).S.base.metric ((Z (φ k)).T + t₀) with hg
  set f : c.Carrier → (Z (φ k)).M := fun y' => D.map k (c.toSpaceTime (y', ⟨t₀, ht₀⟩))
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


/-- On an open neighbourhood `V` of a compact `K` of a chart slice in `ℛ*`, the slice maps are
eventually smooth, injective, local diffeomorphisms with `g∞ ≤ 2 ψ_k^* g_k`. -/
theorem thm1550RTR_eventually_embedding
    (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat) (c : R.flow.RegularChart)
    {s : ℝ} (hs : s ∈ c.times)
    (hstar : ∀ q' : c.Carrier,
      c.toSpaceTime (q', ⟨s, hs⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat)
    {K : Set c.Carrier} (hK : IsCompact K) :
    ∃ V : Set c.Carrier, IsOpen V ∧ K ⊆ V ∧ ∀ᶠ k in atTop,
      ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ (thm1550SliceMap D k c hs) V ∧
      InjOn (thm1550SliceMap D k c hs) V ∧
      (∀ q ∈ V, IsLocalDiffeomorphAt (𝓡 c.dim) 𝓘(ℝ, E) ∞ (thm1550SliceMap D k c hs) q) ∧
      ∀ q ∈ V, ∀ Y : TangentSpace (𝓡 c.dim) q, (c.metric s).inner q Y Y ≤
        2 * ((Z (φ k)).S.base.metric ((Z (φ k)).T + s)).inner (thm1550SliceMap D k c hs q)
          (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (thm1550SliceMap D k c hs) q Y)
          (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (thm1550SliceMap D k c hs) q Y) := by
  obtain ⟨V, hVo, hKV, hev⟩ := exists_open_eventually_of_isCompact hK
    fun z _ => thm1550RTR_exists_open_slice_lower D c hs hstar z
  refine ⟨V, hVo, hKV, ?_⟩
  have hιc : Continuous fun y : c.Carrier => c.toSpaceTime (y, ⟨s, hs⟩) :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
  filter_upwards [hev] with k hk
  set f : c.Carrier → (Z (φ k)).M := thm1550SliceMap D k c hs with hf
  have hWo : IsOpen {y' : c.Carrier | c.toSpaceTime (y', ⟨s, hs⟩) ∈ D.domain k} :=
    (D.domain_open k).preimage hιc
  have hsm : ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ f
      {y' : c.Carrier | c.toSpaceTime (y', ⟨s, hs⟩) ∈ D.domain k} :=
    D.slice_smooth c k s hs
  refine ⟨hsm.mono fun y hy => (hk y hy).1, ?_, ?_, fun q hq => (hk q hq).2⟩
  · intro z₁ h₁ z₂ h₂ h12
    have hxx := D.injOn k _ (hk _ h₁).1 _ (hk _ h₂).1 rfl h12
    exact congrArg Prod.fst (c.isOpenEmbedding_toSpaceTime.injective hxx)
  · intro y' hy'
    obtain ⟨hdom, hlow⟩ := hk y' hy'
    have hd : c.dim = Module.finrank ℝ E := D.dim_eq c (y', ⟨s, hs⟩) (hstar y')
    have hinjd : Function.Injective (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f y') := by
      intro u₁ u₂ h12
      by_contra hne
      have hne' : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
      have hp := (c.metric s).pos y' (u₁ - u₂) hne'
      have hl := hlow (u₁ - u₂)
      have h0 : mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f y' (u₁ - u₂) = 0 := by
        rw [map_sub, h12, sub_self]
      change (c.metric s).inner y' (u₁ - u₂) (u₁ - u₂) ≤ 2 * _ at hl
      rw [show mfderiv (𝓡 c.dim) 𝓘(ℝ, E)
          (fun y'' => D.map k (c.toSpaceTime (y'', ⟨s, hs⟩))) y' (u₁ - u₂) = 0 from h0] at hl
      simp only [map_zero, mul_zero] at hl
      linarith
    have hdim : Module.finrank ℝ (TangentSpace (𝓡 c.dim) y') =
        Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) (f y')) := by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)) = Module.finrank ℝ E
      rw [finrank_euclideanSpace_fin, hd]
    refine
      DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
      hWo hdom hsm
      ⟨((mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f y' : TangentSpace (𝓡 c.dim) y' →ₗ[ℝ]
        TangentSpace 𝓘(ℝ, E) (f y')).linearEquivOfInjective hinjd
          hdim).toContinuousLinearEquiv, ?_⟩
    ext v
    rfl

end Rows

/-! ## The child -/

/-- **`Thm1550RowTransplantRegularityStatement`** (see the module docstring). -/
theorem thm1550RowTransplantRegularity : Thm1550RowTransplantRegularityStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M _ hS hI hIn hcompat D ξ hξ c₁ c₀ s₁ s₀ h₁ h₀ h01 hpts₁ hpts₀
    w v hw hwc hv hvc
  have hstar := thm1550Reg_subset_limitRowStar (limitRowRegularStar E) hlim hZ hS hI hIn hcompat
  have hξt := hξ.tendsto_atTop
  obtain ⟨V₁, hV₁o, hwV₁, hev₁⟩ :=
    thm1550RTR_eventually_embedding D c₁ h₁ (fun q => hstar (hpts₁ q)) hwc
  obtain ⟨V₀, hV₀o, hvV₀, hev₀⟩ :=
    thm1550RTR_eventually_embedding D c₀ h₀ (fun q => hstar (hpts₀ q)) hvc
  -- the gradient floor of `v`
  obtain ⟨Gv, hGv0, hGv⟩ : ∃ G : ℝ, 0 ≤ G ∧ ∀ q ∈ tsupport v,
      (c₀.metric s₀).inner q (gradientFun (c₀.metric s₀) v q)
        (gradientFun (c₀.metric s₀) v q) ≤ G := by
    let X : ContMDiffSection (𝓡 c₀.dim) (EuclideanSpace ℝ (Fin c₀.dim)) ∞
        (TangentSpace (𝓡 c₀.dim) : c₀.Carrier → Type _) :=
      ⟨fun q => gradientFun (c₀.metric s₀) v q, gradientFun_smooth (c₀.metric s₀) hv⟩
    have hc := (contMDiff_metric_inner (c₀.metric s₀) X X).continuous
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn hvc hc.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun q hq => ?_⟩
    have h := hC q hq
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans (h.trans (le_max_left _ _))
  -- the domination of the transplants of `w`
  obtain ⟨Λ, hΛ, hdom⟩ : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ᶠ j in atTop, ∀ x,
      |thm1550Transplant (thm1550SliceMap D (ξ j) c₁ h₁) (tsupport w) w x| ≤
        Λ * (Z (φ (ξ j))).K (Z (φ (ξ j))).p (Z (φ (ξ j))).T x ((Z (φ (ξ j))).T + s₁) := by
    rcases isEmpty_or_nonempty c₁.Carrier with hE | ⟨⟨q₁⟩⟩
    · refine ⟨0, le_rfl, Eventually.of_forall fun j x => ?_⟩
      rw [thm1550Transplant_eq_zero_of_notMem (fun h => hE.false h.choose)]
      simp
    have hs₁0 : s₁ < 0 := (hpts₁ q₁).2.2
    set K₁ := (fun q => c₁.toSpaceTime (q, ⟨s₁, h₁⟩)) '' tsupport w with hK₁
    have hιc : Continuous fun y : c₁.Carrier => c₁.toSpaceTime (y, ⟨s₁, h₁⟩) :=
      c₁.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
    have hK₁c : IsCompact K₁ := hwc.image hιc
    have hK₁s : K₁ ⊆ limitRowStar Z φ R C M a hI hIn hcompat := by
      rintro _ ⟨q, -, rfl⟩
      exact hstar (hpts₁ q)
    obtain ⟨η, hη, cK, hcK, hev⟩ := D.density_lower K₁ hK₁c hK₁s
    obtain ⟨Cw, hCw⟩ := hw.continuous.bounded_above_of_compact_support hwc
    refine ⟨max Cw 0 / cK, div_nonneg (le_max_right _ _) hcK.le, ?_⟩
    -- eventually `T + s₁` lies in the kernel window, so the kernel is positive there
    obtain ⟨e₀, he₀, hes₀, -, -⟩ := thm1550KWT_exists_band h01 hs₁0 one_pos
    have hlimX : Tendsto (fun j => (Z (φ (ξ j))).tolerance) atTop (𝓝 0) :=
      hlim.comp (hZ.1.comp hξ).tendsto_atTop
    filter_upwards [hξt.eventually hev₁, hξt.eventually hev,
      hlimX.eventually (ge_mem_nhds he₀.1)] with j ⟨_, hinj, _, _⟩ hden htol
    have hpos := (Z (φ (ξ j))).tolerance_mem.1
    have hinv : e₀⁻¹ ≤ (Z (φ (ξ j))).tolerance⁻¹ := inv_anti₀ hpos htol
    have hb : splittingStart (Z (φ (ξ j))).T (Z (φ (ξ j))).tolerance 1 ≤
        (Z (φ (ξ j))).T + s₁ := by
      simp only [splittingStart, one_pow, mul_one]
      linarith
    have hKpos : ∀ x, 0 < (Z (φ (ξ j))).K (Z (φ (ξ j))).p (Z (φ (ξ j))).T x
        ((Z (φ (ξ j))).T + s₁) := fun x =>
      ((Z (φ (ξ j))).kernel _ _ (by linarith)
        ((Icc_subset_Icc_left hb).trans (Z (φ (ξ j))).window)).positive _ _ le_rfl
        (by linarith) le_rfl _ _
    intro x
    by_cases hx : x ∈ thm1550SliceMap D (ξ j) c₁ h₁ '' tsupport w
    · obtain ⟨q, hq, rfl⟩ := hx
      rw [thm1550Transplant_apply_of_injOn hinj hwV₁
        (fun _ h => image_eq_zero_of_notMem_tsupport h) (hwV₁ hq)]
      have hc := hden 0 ⟨by linarith, hη.le⟩ (c₁.toSpaceTime (q, ⟨s₁, h₁⟩)) ⟨q, hq, rfl⟩
      simp only [RegularChart.toSpaceTime_time, add_zero] at hc
      have hw' : |w q| ≤ max Cw 0 := by
        rw [← Real.norm_eq_abs]
        exact (hCw q).trans (le_max_left _ _)
      calc |w q| ≤ max Cw 0 := hw'
        _ = max Cw 0 / cK * cK := by field_simp
        _ ≤ max Cw 0 / cK * (Z (φ (ξ j))).K (Z (φ (ξ j))).p (Z (φ (ξ j))).T
            (thm1550SliceMap D (ξ j) c₁ h₁ q) ((Z (φ (ξ j))).T + s₁) :=
          mul_le_mul_of_nonneg_left hc (div_nonneg (le_max_right _ _) hcK.le)
    · rw [thm1550Transplant_eq_zero_of_notMem hx, abs_zero]
      exact mul_nonneg (div_nonneg (le_max_right _ _) hcK.le) (hKpos x).le
  refine ⟨Λ, Real.sqrt (2 * Gv), hΛ, Real.sqrt_nonneg _, ?_⟩
  filter_upwards [hξt.eventually hev₁, hξt.eventually hev₀, hdom] with j
    ⟨hsm₁, hinj₁, hloc₁, _⟩ ⟨hsm₀, hinj₀, hloc₀, hlow₀⟩ hdj
  refine ⟨thm1550Transplant_contMDiff hV₁o hsm₁ hinj₁ (fun q hq => hloc₁ q (hwV₁ hq)) hw hwc
      hwV₁,
    thm1550Transplant_contMDiff hV₀o hsm₀ hinj₀ (fun q hq => hloc₀ q (hvV₀ hq)) hv hvc hvV₀,
    hdj, fun z => ?_⟩
  rw [Real.sq_sqrt (by positivity), mul_comm]
  have h := thm1550Transplant_gradient_le (c₀.metric s₀)
    ((Z (φ (ξ j))).S.base.metric ((Z (φ (ξ j))).T + s₀)) hV₀o hsm₀ hinj₀
    (fun q hq => hloc₀ q (hvV₀ hq)) hv hvc hvV₀ (fun q hq Y => hlow₀ q (hvV₀ hq) Y) hGv0 hGv z
  linarith

end RicciFlow.Bamler.Structure
