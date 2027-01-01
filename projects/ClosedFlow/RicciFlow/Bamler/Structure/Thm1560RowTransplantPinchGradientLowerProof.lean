/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowTransplantPinchGradientProof
import RicciFlow.Bamler.Structure.Thm1560RowTransplantDisplacementPrimeChain
import RicciFlow.Bamler.Structure.LimitRowGlueFloorsTimeShift

/-! # Theorem 15.60, the pinch of the row slices: (P3a), the lower metric bound

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.60 (`Thm_limit_from_static`),
proof, TeX lines 5470–5479. `thm1560RowTransplantPinchGradientLower` proves the frozen child
(P3a) `Thm1560RowTransplantPinchGradientLowerStatement E`
(`Thm1560RowTransplantPinchGradientProof`): for `Ψ = Ψ^β_{k,s₀}` there is `λ > 0` with
`g_{s₀} ≤ λ Ψ^* g_k(T_k + σ)` on `supp v`, for large `k` and every `σ` of the window.

*Proof.* `λ = 2 e^{2Kδ}`, `K = n² (r / 2)⁻²`.

* At `σ = s₀`: `g_{s₀} ≤ 2 Ψ^* g_k(T_k + s₀)` on `supp v` for large `k`, the `C⁰` part of
  `slice_metric` on chart balls (`thm1560PGL_exists_open_slice_lower`, the argument of
  `thm1550RTR_exists_open_slice_lower` on the open `W_β`), uniform on the compact `supp v`
  (`thm1560PGL_eventually_slice_lower`).
* Curvature along the static worldline of `Ψ(p)`: take a compact `L₀` with
  `supp v ⊆ int L₀` and `c₀(L₀ × window) ⊆ W_β`; `radius_lower` on `K = c₀(L₀ × window)` gives
  `r > 0` below the curvature radius at `(ψ^β_k x, T_k + t(x))`, `x ∈ K`. By the displacement
  of the slices (`thm1560LocalChartsDisplacement`, with `O = univ × int L₀`), for every window
  time `τ` the point `Ψ(p)` is `Ψ^β_{k,τ}(q')` with `q' ∈ L₀`, so `|Rm| ≤ (r / 2)⁻²` at
  `(Ψ(p), T_k + τ)` (`thm1560PGL_rm_le_of_radius`), and `|Ric| ≤ K` there.
* `∂_t g = -2 Ric` at the fixed point `Ψ(p)` over the slab `T_k + window`
  (`metric_inner_le_exp_of_local_ricci_norm`): `g_k(T_k + s₀) ≤ e^{2Kδ} g_k(T_k + σ)` there.

The slab lies in the row's time domain since the window times are in `(a, 0)` (`W_β ⊆ ℛ*`) and
`shiftStart < a`. The Ricci-flat binder is not used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Generic lemmas -/

/-- **A local eventual property on a compact set.** If every point of a compact `L` has a
neighbourhood on which `P k` holds for large `k`, then `P k` holds on `L` for large `k`. -/
theorem thm1560PGL_eventually_on_compact {X : Type*} [TopologicalSpace X] {L : Set X}
    (hL : IsCompact L) {P : ℕ → X → Prop}
    (h : ∀ z ∈ L, ∃ O ∈ 𝓝 z, ∀ᶠ k in atTop, ∀ y ∈ O, P k y) :
    ∀ᶠ k in atTop, ∀ y ∈ L, P k y := by
  refine hL.induction_on (p := fun S => ∀ᶠ k in atTop, ∀ y ∈ S, P k y) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ y hy => absurd hy (notMem_empty y)
  · intro S T hST hT
    filter_upwards [hT] with k hk y hy
    exact hk y (hST hy)
  · intro S T hS hT
    filter_upwards [hS, hT] with k h1 h2 y hy
    rcases hy with hy | hy
    exacts [h1 y hy, h2 y hy]
  · intro z hz
    obtain ⟨O, hO, hev⟩ := h z hz
    exact ⟨O, mem_nhdsWithin_of_mem_nhds hO, hev⟩

/-- **The curvature at the centre of a curvature radius.** If `r ≤ r_Rm(x, t)`, `r > 0`, at a
time `t` of the domain, then `|Rm|(x, t) ≤ (r / 2)⁻²`. -/
theorem thm1560PGL_rm_le_of_radius {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) {x : M} {t r : ℝ} (hr : 0 < r)
    (ht : t ∈ D.carrier) (h : ENNReal.ofReal r ≤ curvatureRadius S x t) :
    Real.sqrt (normSq0S (S.base.metric t) x 4 (S.base.rm04 t x)) ≤ (r / 2)⁻¹ ^ 2 := by
  have h2 : IsCurvatureRadius S x t (r / 2) := isCurvatureRadius_of_lt S (half_pos hr)
    (lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hr).2 (half_lt_self hr)) h)
  refine h2.2 t ht (by rw [sub_self, abs_zero]; positivity) x ?_
  change riemannianEDistOf (S.base.metric t) x x < _
  rw [riemannianEDistOf_self]
  exact ENNReal.ofReal_pos.2 (half_pos hr)

/-! ## The slice at `s₀` -/

section Rows

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
    (Iic (0 : ℝ))}
  {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {hR : R.times = Iic 0}
  {κ : ℕ → ℕ}

/-- Every point `z` of a chart slice in `W_α` has an open neighbourhood on which, eventually,
`g_s ≤ 2 Ψ^* g_k(T_k + s)`, `Ψ = ψ^α_k c(·, s)` (the argument of
`thm1550RTR_exists_open_slice_lower`, on the open `W_α`). -/
theorem thm1560PGL_exists_open_slice_lower
    (A : LimitRowLocalChartsAlong Z φ R C M a hI hIn hcompat hR κ) (α : A.ι)
    (c : R.flow.RegularChart) {s : ℝ} (hs : s ∈ c.times) {z : c.Carrier}
    (hz : c.toSpaceTime (z, ⟨s, hs⟩) ∈ A.dom α) :
    ∃ O : Set c.Carrier, IsOpen O ∧ z ∈ O ∧ ∀ᶠ k in atTop, ∀ y ∈ O,
      ∀ W : TangentSpace (𝓡 c.dim) y, (c.metric s).inner y W W ≤
        2 * ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s)).inner
          (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c s y)
          (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c s) y W)
          (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c s) y
            W) := by
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) z with hc'def
  have hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ z
  have hzs : z ∈ c'.source := mem_chart_source _ z
  have hιc : Continuous fun y : c.Carrier => c.toSpaceTime (y, ⟨s, hs⟩) :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)
  have hGo : IsOpen {y : c.Carrier | c.toSpaceTime (y, ⟨s, hs⟩) ∈ A.dom α} :=
    (A.dom_open α).preimage hιc
  have hVo : IsOpen (c'.target ∩ c'.symm ⁻¹' {y | c.toSpaceTime (y, ⟨s, hs⟩) ∈ A.dom α}) :=
    c'.continuousOn_symm.isOpen_inter_preimage c'.open_target hGo
  have hzV : c' z ∈ c'.target ∩ c'.symm ⁻¹' {y | c.toSpaceTime (y, ⟨s, hs⟩) ∈ A.dom α} := by
    refine ⟨c'.map_source hzs, ?_⟩
    change c.toSpaceTime (c'.symm (c' z), ⟨s, hs⟩) ∈ A.dom α
    rw [c'.left_inv hzs]
    exact hz
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hVo (c' z) hzV
  set Kb := Metric.closedBall (c' z) (ε / 2) with hKb
  have hKbc : IsCompact Kb := isCompact_closedBall _ _
  have hKbV : Kb ⊆ c'.target ∩ c'.symm ⁻¹' {y | c.toSpaceTime (y, ⟨s, hs⟩) ∈ A.dom α} :=
    (Metric.closedBall_subset_ball (by linarith)).trans hεV
  have hKbt : Kb ⊆ c'.target := fun z' hz' => (hKbV hz').1
  have hcs : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  have hmd : c'.MDifferentiable (𝓡 c.dim) (𝓡 c.dim) := mdifferentiable_of_mem_atlas hc'
  -- coercivity of the limit coefficients on `K_b`
  obtain ⟨μ, hμ, hcoer⟩ := exists_coercive_of_pos_on hKbc
    (B := pullbackMetricCoefficients (c.metric s) c'.symm)
    ((contDiffOn_pullback_metric_coefficients _ c'.open_target hcs).continuousOn.mono hKbt)
    (fun z' hz' v hv => pullbackMetricCoefficients_pos (c.metric s)
      (hmd.symm.mfderiv_injective (hKbt hz')) hv)
  -- `C⁰` convergence of the slice coefficients
  obtain ⟨k₀, hk₀⟩ := A.slice_metric α c s hs c' hc' Kb hKbt hKbc
    (fun z' hz' => (hKbV hz').2) 0 (μ / 2) (half_pos hμ)
  refine ⟨c'.source ∩ c' ⁻¹' Metric.ball (c' z) (ε / 2),
    c'.continuousOn.isOpen_inter_preimage c'.open_source Metric.isOpen_ball,
    ⟨hzs, Metric.mem_ball_self (half_pos hε)⟩, ?_⟩
  filter_upwards [eventually_ge_atTop k₀, A.eventually_slice_smooth α] with k hk hsm
  intro y hy
  obtain ⟨z', hz', rfl⟩ : ∃ z' ∈ Kb, c'.symm z' = y :=
    ⟨c' y, Metric.ball_subset_closedBall hy.2, c'.left_inv hy.1⟩
  set g := (Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s) with hg
  set f : c.Carrier → (Z (φ (κ k))).M := fun y' => A.map α k (c.toSpaceTime (y', ⟨s, hs⟩))
    with hf
  have hfeq : thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c s = f :=
    funext (thm1560RowSliceMap_of_mem _ _ c hs)
  rw [hfeq]
  have hfd : MDifferentiableAt (𝓡 c.dim) 𝓘(ℝ, E) f (c'.symm z') :=
    ((hsm c s hs).contMDiffAt (hGo.mem_nhds (hKbV hz').2)).mdifferentiableAt (by simp)
  have hsd : MDifferentiableAt (𝓡 c.dim) (𝓡 c.dim) c'.symm z' :=
    hmd.symm.mdifferentiableAt (by rw [c'.symm_source]; exact hKbt hz')
  -- the coordinate comparison on unit vectors, then on all vectors
  set Pr := pullbackMetricCoefficients g (f ∘ c'.symm) z' with hPr
  set Ps := pullbackMetricCoefficients (c.metric s) c'.symm z' with hPs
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
  have h1 : Ps u u = (c.metric s).inner (c'.symm z')
      (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm z' u) (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm z' u) :=
    rfl
  have h2 : Pr u u = g.inner (f (c'.symm z'))
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f (c'.symm z') (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm z' u))
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) f (c'.symm z')
        (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm z' u)) := by
    change g.inner (f (c'.symm z')) (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (f ∘ c'.symm) z' u)
      (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (f ∘ c'.symm) z' u) = _
    rw [hcomp]
    rfl
  have h3 := hall u
  rw [h1, h2] at h3
  exact h3

/-- **`g_s ≤ 2 Ψ^* g_k(T_k + s)` on a compact `L`** with `c(L, s) ⊆ W_α`, for large `k`, `Ψ` the
`s`-slice of `ψ^α_k` (`thm1560PGL_exists_open_slice_lower` and compactness). -/
theorem thm1560PGL_eventually_slice_lower
    (A : LimitRowLocalChartsAlong Z φ R C M a hI hIn hcompat hR κ) (α : A.ι)
    (c : R.flow.RegularChart) {s : ℝ} (hs : s ∈ c.times) {L : Set c.Carrier} (hL : IsCompact L)
    (hLd : ∀ q ∈ L, c.toSpaceTime (q, ⟨s, hs⟩) ∈ A.dom α) :
    ∀ᶠ k in atTop, ∀ y ∈ L, ∀ W : TangentSpace (𝓡 c.dim) y, (c.metric s).inner y W W ≤
        2 * ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + s)).inner
          (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c s y)
          (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c s) y W)
          (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (thm1560RowSliceMap (Z (φ (κ k))) (A.map α k) c s) y
            W) := by
  refine thm1560PGL_eventually_on_compact hL fun z hz => ?_
  obtain ⟨O, hO, hzO, hev⟩ := thm1560PGL_exists_open_slice_lower A α c hs (hLd z hz)
  exact ⟨O, hO.mem_nhds hzO, hev⟩

end Rows

/-! ## (P3a) -/

/-- **(P3a), proved: the `s₀`-slice is uniformly expanding for the metrics of the window**
(see the module docstring). -/
theorem thm1560RowTransplantPinchGradientLower :
    Thm1560RowTransplantPinchGradientLowerStatement.{u} E := by
  intro _ Y Z hlim _ φ R C hZ a M hlt _ hI hIn hcompat κ hκ A _ α β c₁ c₀ s₁ s₀ _ v _ hvc L δ
    _ hδ htimes _ hWβ
  -- an empty support is trivial
  rcases (tsupport v).eq_empty_or_nonempty with hv0 | ⟨p₀, hp₀⟩
  · refine ⟨1, one_pos, Eventually.of_forall fun k σ _ p hp => ?_⟩
    rw [hv0] at hp
    exact absurd hp (notMem_empty p)
  have hs₀ : s₀ ∈ Icc (s₀ - δ) (s₀ + δ) := ⟨by linarith, by linarith⟩
  have hint : ∀ t ∈ Icc (s₀ - δ) (s₀ + δ), t ∈ interior c₀.times := fun t ht => (htimes t ht).1
  have hT₀ : Icc (s₀ - δ) (s₀ + δ) ⊆ c₀.times := fun σ hσ => interior_subset (hint σ hσ)
  -- the window times lie in `(a, 0)`
  have hwin : ∀ σ ∈ Icc (s₀ - δ) (s₀ + δ), a < σ ∧ σ < 0 := by
    intro σ hσ
    obtain ⟨hsw, -⟩ := A.dom_subset β (hWβ σ hσ (hT₀ hσ) p₀ hp₀)
    simpa only [RegularChart.toSpaceTime_time, mem_Ioo] using hsw
  have hlo := (hwin (s₀ - δ) ⟨le_rfl, by linarith⟩).1
  have hhi := (hwin (s₀ + δ) ⟨by linarith, le_rfl⟩).2
  -- a compact tube `L₀ ⊇ supp v` in `W_β`
  obtain ⟨U, hUo, hvU, hUdom⟩ :=
    regularChart_exists_open_tube c₀ (A.dom_open β) hvc.isCompact hT₀ hWβ
  have : LocallyCompactSpace c₀.Carrier :=
    Manifold.locallyCompact_of_finiteDimensional (𝓡 c₀.dim)
  obtain ⟨L₀, hL₀c, hvL₀, hL₀U⟩ := exists_compact_between hvc.isCompact hUo hvU
  -- the compact `K = c₀(L₀ × window) ⊆ W_β` and its curvature-radius floor
  set Tw : Set c₀.times := {t | (t : ℝ) ∈ Icc (s₀ - δ) (s₀ + δ)} with hTw
  have hTwc : IsCompact Tw := by
    rw [Subtype.isCompact_iff]
    have himg : ((↑) : c₀.times → ℝ) '' Tw = Icc (s₀ - δ) (s₀ + δ) := by
      ext t
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact hs
      · intro ht
        exact ⟨⟨t, hT₀ ht⟩, ht, rfl⟩
    rw [himg]
    exact isCompact_Icc
  set K := c₀.toSpaceTime '' (L₀ ×ˢ Tw) with hK
  have hKc : IsCompact K :=
    (hL₀c.prod hTwc).image c₀.isOpenEmbedding_toSpaceTime.continuous
  have hKd : K ⊆ A.dom β := by
    rintro _ ⟨⟨q, t⟩, ⟨hq, ht⟩, rfl⟩
    exact hUdom t ht t.2 q (hL₀U hq)
  obtain ⟨r, hr, hrk⟩ := A.radius_lower β K hKc hKd
  -- the displacement of the slices
  have hdim : (tsupport v).Nonempty → c₀.dim = Module.finrank ℝ E := by
    rintro ⟨q, -⟩
    have hsi := hint s₀ hs₀
    exact limitRow_chart_dim_eq hlim hZ c₀ q (interior_subset hsi) hsi
      (lt_zero_of_mem_interior_times c₀ hsi)
  have hD := thm1560LocalChartsDisplacement Y Z φ R C M a hI hIn hcompat hZ.2.1 κ A β c₀
    (tsupport v) (s₀ - δ) (s₀ + δ) hvc.isCompact hdim hint hWβ (univ ×ˢ interior L₀)
    (isOpen_univ.prod isOpen_interior) fun q hq => ⟨trivial, hvL₀ hq⟩
  -- the slice at `s₀`
  have hS := thm1560PGL_eventually_slice_lower A β c₀ (hT₀ hs₀) hvc.isCompact
    fun q hq => hWβ s₀ hs₀ (hT₀ hs₀) q hq
  -- the constants
  set Kc : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 * (r / 2)⁻¹ ^ 2 with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  refine ⟨2 * Real.exp (2 * Kc * δ), by positivity, ?_⟩
  have hκM : ∀ᶠ k in atTop, M ≤ κ k := hκ.tendsto_atTop.eventually_ge_atTop M
  filter_upwards [hrk, hD, hS, hκM] with k hkr hkD hkS hkM
  intro σ hσ p hp W
  set X := Z (φ (κ k)) with hX
  -- the slab of times
  have hXlt : X.shiftStart < a := by
    have h := hlt (κ k - M)
    rwa [Nat.sub_add_cancel hkM] at h
  rw [LimitRow.shiftStart_eq] at hXlt
  have hslab : Icc (X.T + (s₀ - δ)) (X.T + (s₀ + δ)) ⊆ X.D.carrier := by
    refine (Icc_subset_Icc ?_ ?_).trans X.window
    · linarith
    · linarith
  have hreg : Ioo (X.T + (s₀ - δ)) (X.T + (s₀ + δ)) ⊆ X.D.regular := by
    refine (Ioo_subset_Ioo ?_ ?_).trans X.regularSlab
    · linarith
    · linarith
  set Ψ := thm1560RowSliceMap X (A.map β k) c₀ s₀ with hΨ
  -- `|Ric| ≤ K` along the static worldline of `Ψ p`
  have hRic : ∀ τ ∈ Icc (X.T + (s₀ - δ)) (X.T + (s₀ + δ)), ∀ z ∈ ({Ψ p} : Set X.M),
      Real.sqrt (normSq0S (X.S.base.metric τ) z 2 (X.S.ricciAt τ z)) ≤ Kc := by
    intro τ hτ z hz
    rw [mem_singleton_iff] at hz
    rw [hz]
    have hτ' : τ - X.T ∈ Icc (s₀ - δ) (s₀ + δ) :=
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    obtain ⟨q', ⟨-, hq'⟩, hm⟩ := hkD s₀ hs₀ (τ - X.T) hτ' p hp
    have hx : c₀.toSpaceTime (q', ⟨τ - X.T, hT₀ hτ'⟩) ∈ K :=
      ⟨(q', ⟨τ - X.T, hT₀ hτ'⟩), ⟨interior_subset hq', hτ'⟩, rfl⟩
    have hrad := hkr _ hx
    simp only [RegularChart.toSpaceTime_time] at hrad
    rw [← thm1560RowSliceMap_of_mem X (A.map β k) c₀ (hT₀ hτ') q', hm,
      show X.T + (τ - X.T) = τ by ring] at hrad
    have hc := thm1560PGL_rm_le_of_radius X.S hr (hslab hτ) hrad
    have hcd := curvDerivNorm_le_of_sqrt_rm04 X.S τ _ _ hc
    have hric := RicciFlow.Geometry.ChartCutoff.sqrt_normSq0S_ricciAt_le_curvDerivNorm
      X.S.base.metric X.D τ (Ψ p)
    exact hric.trans (mul_le_mul_of_nonneg_left hcd (by positivity))
  -- `g_k(T_k + s₀) ≤ e^{2Kδ} g_k(T_k + σ)` at `Ψ p`
  have hcmp := metric_inner_le_exp_of_local_ricci_norm X.S X.isSolutionOn hslab hreg hRic
    (s := X.T + s₀) (t := X.T + σ) ⟨by linarith, by linarith⟩
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ (mem_singleton (Ψ p))
    (mfderiv (𝓡 c₀.dim) 𝓘(ℝ, E) Ψ p W)
  have hexp : Real.exp (2 * Kc * |X.T + s₀ - (X.T + σ)|) ≤ Real.exp (2 * Kc * δ) := by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [show X.T + s₀ - (X.T + σ) = s₀ - σ by ring, abs_le]
    constructor <;> linarith [hσ.1, hσ.2]
  have h0 := hkS p hp W
  have hnn := metric_inner_self_nonneg (X.S.base.metric (X.T + σ)) (Ψ p)
    (mfderiv (𝓡 c₀.dim) 𝓘(ℝ, E) Ψ p W)
  calc (c₀.metric s₀).inner p W W
      ≤ 2 * (X.S.base.metric (X.T + s₀)).inner (Ψ p) (mfderiv (𝓡 c₀.dim) 𝓘(ℝ, E) Ψ p W)
          (mfderiv (𝓡 c₀.dim) 𝓘(ℝ, E) Ψ p W) := h0
    _ ≤ 2 * (Real.exp (2 * Kc * δ) * (X.S.base.metric (X.T + σ)).inner (Ψ p)
          (mfderiv (𝓡 c₀.dim) 𝓘(ℝ, E) Ψ p W) (mfderiv (𝓡 c₀.dim) 𝓘(ℝ, E) Ψ p W)) := by
        refine mul_le_mul_of_nonneg_left (hcmp.trans ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_right hexp hnn
    _ = 2 * Real.exp (2 * Kc * δ) * (X.S.base.metric (X.T + σ)).inner (Ψ p)
          (mfderiv (𝓡 c₀.dim) 𝓘(ℝ, E) Ψ p W) (mfderiv (𝓡 c₀.dim) 𝓘(ℝ, E) Ψ p W) := by ring

end RicciFlow.Bamler.Structure
