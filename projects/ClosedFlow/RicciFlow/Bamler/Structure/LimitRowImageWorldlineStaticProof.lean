/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowImageWorldlineCloseProof
import RicciFlow.Bamler.Structure.LimitRowGlueWorldlineChartField
import RicciFlow.Analysis.Manifold.PullbackSegmentDistance

/-! # The image worldline is nearly static

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31, journal
9.21(b): `ψ_k^* ∂_t → ∂_t`).

`limitRowImageWorldlineStatic` proves the frozen `LimitRowImageWorldlineStaticStatement`
(`LimitRowImageWorldlineCloseProof.lean`), and `limitRowImageWorldlineClose` the frozen
`LimitRowImageWorldlineCloseStatement` through `limitRowImageWorldlineClose_of_children` and
`limitRowImageWorldlineFloor_of_static`.

*Proof.* Read `ψ_k` through `c` and a chart `c'` of its carrier at `q`, `z₀ = c' q`:
`Ψ_k(σ, z) = ψ_k c(c'⁻¹ z, σ)`. The segment `[t', t] × {z₀}` lies in the open chart region of
`ℛ*`, hence so does its `4ε`-thickening. Finitely many coordinate balls `B(w, ε / 4)`,
`w ∈ [t', t] × {z₀}`, cover the segment. For every `δ > 0` and large `k` the proved chart field
(`limitRowGlueWorldlineChartField`) gives on each `B̄(w, ε)` a Lipschitz field `X_k` with
`|X_k| ≤ δ` and `dΨ_k(1, X_k) = 0`; its integral curves (Picard–Lindelöf) move `z` by at most
`δ ε / 3` in time `ε / 4` and keep `Ψ_k` constant. Iterating `N ≈ 4 (t - t') / ε` such steps
backwards from `(t, z₀)` gives, for every `s ∈ [t', t]`, some `z_s` with
`|z_s - z₀| ≤ N δ ε / 3` and `Ψ_k(s, z_s) = ψ_k c(q, t)`. By `joint_metric` at order `0` the
pulled back row metrics are bounded by `Λ` on `[t', t] × B̄(z₀, ε)`, so the image of the segment
`[z₀, z_s]` at time `s` gives `d_{g_k(T_k + s)}(ψ_k c(q, s), ψ_k c(q, t)) ≤ √Λ N δ ε / 3 < r`
for `δ` small. No Grönwall step is needed: the image of `c(q, t)` is exactly a chart point at
every time.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Worldlines of a small field, with a displacement bound -/

section Worldline
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {N : Type*} [TopologicalSpace N] [ChartedSpace HM N]
  [IsManifold I 1 N]

/-- Picard–Lindelöf, keeping the solution in the ball. -/
private theorem iws_picard_stay_ball {f : ℝ → F → F} {tmin tmax : ℝ} {t₀ : Icc tmin tmax}
    {x₀ x : F} {a r L K : ℝ≥0} (hf : IsPicardLindelof f t₀ x₀ a r L K)
    (hx : x ∈ Metric.closedBall x₀ r) :
    ∃ α : ℝ → F, α t₀ = x ∧
      (∀ t ∈ Icc tmin tmax, HasDerivWithinAt α (f t (α t)) (Icc tmin tmax) t) ∧
      ∀ t, α t ∈ Metric.closedBall x₀ a := by
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hf hx
  refine ⟨α.compProj, by rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀],
    fun t ht => ?_, fun t => α.compProj_mem_closedBall hf.mul_max_le⟩
  apply ODE.hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
    α.continuous_compProj.continuousOn (fun _ _ => α.compProj_mem_closedBall hf.mul_max_le)
    x ht |>.congr_of_mem _ ht
  intro t' ht'
  nth_rw 1 [← hα]
  rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

/-- **Worldlines of a small field, with displacement.** If `X` is Lipschitz with `|X| ≤ δ ≤ 1 / 2`
on `B̄(w, ε)` and `Ψ` is differentiable there with `dΨ(1, X) = 0`, then for `q ∈ B(w, ε / 2)` and
`|σ| ≤ ε / 4` some `z'` with `|z' - q.2| ≤ δ ε / 3` has `(q.1 + σ, z') ∈ B̄(w, ε)` and
`Ψ(q.1 + σ, z') = Ψ q`. -/
theorem iws_worldline_of_small_field {Ψ : ℝ × F → N} {X : ℝ × F → F} {K : ℝ≥0}
    {w : ℝ × F} {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hXL : LipschitzOnWith K X (Metric.closedBall w ε))
    (hX : ∀ p ∈ Metric.closedBall w ε, ‖X p‖ ≤ δ ∧
      MDifferentiableAt 𝓘(ℝ, ℝ × F) I Ψ p ∧ mfderiv 𝓘(ℝ, ℝ × F) I Ψ p (1, X p) = 0)
    {q : ℝ × F} (hq : q ∈ Metric.ball w (ε / 2)) {σ : ℝ} (hσ : |σ| ≤ ε / 4) :
    ∃ z' : F, (q.1 + σ, z') ∈ Metric.closedBall w ε ∧ dist z' q.2 ≤ δ * (ε / 3) ∧
      Ψ (q.1 + σ, z') = Ψ q := by
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq] at hq
  obtain ⟨hq1, hq2⟩ := hq
  have hq1' := abs_lt.1 hq1
  have hmem : ∀ t ∈ Icc (-(ε / 3)) (ε / 3), ∀ x ∈ Metric.closedBall q.2 (ε / 4),
      ((q.1 + t, x) : ℝ × F) ∈ Metric.closedBall w ε := by
    intro t ht x hx
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le]
    rw [Metric.mem_closedBall] at hx
    refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    linarith [dist_triangle x q.2 w.2]
  have hsub : Metric.closedBall q.2 (δ * (ε / 3)) ⊆ Metric.closedBall q.2 (ε / 4) :=
    Metric.closedBall_subset_closedBall (by nlinarith)
  let f : ℝ → F → F := fun t x => X (q.1 + t, x)
  have hpl : IsPicardLindelof f (tmin := -(ε / 3)) (tmax := ε / 3)
      ⟨0, by constructor <;> linarith⟩ q.2 ⟨δ * (ε / 3), by positivity⟩ 0 ⟨δ, hδ0⟩ K :=
    { lipschitzOnWith := fun t ht x hx y hy => by
        calc edist (f t x) (f t y) = edist (X (q.1 + t, x)) (X (q.1 + t, y)) := rfl
          _ ≤ K * edist ((q.1 + t, x) : ℝ × F) (q.1 + t, y) :=
            hXL (hmem t ht x (hsub hx)) (hmem t ht y (hsub hy))
          _ = K * edist x y := by
            rw [Prod.edist_eq, edist_self, max_eq_right zero_le]
      continuousOn := fun x hx => by
        refine hXL.continuousOn.comp (by fun_prop) fun t ht => hmem t ht x (hsub hx)
      norm_le := fun t ht x hx => (hX _ (hmem t ht x (hsub hx))).1
      mul_max_le := by
        change δ * max (ε / 3 - 0) (0 - -(ε / 3)) ≤ δ * (ε / 3) - 0
        simp only [sub_zero, zero_sub, neg_neg, max_self, le_refl] }
  obtain ⟨α, hα0, hαd, hαs⟩ :=
    iws_picard_stay_ball hpl (x := q.2) (Metric.mem_closedBall_self le_rfl)
  have hα0' : α 0 = q.2 := hα0
  have hαs' : ∀ t, α t ∈ Metric.closedBall q.2 (δ * (ε / 3)) := hαs
  let γ : ℝ → ℝ × F := fun t => (q.1 + t, α t)
  have hγmem : ∀ t ∈ Ioo (-(ε / 3)) (ε / 3), γ t ∈ Metric.closedBall w ε :=
    fun t ht => hmem t (Ioo_subset_Icc_self ht) _ (hsub (hαs' t))
  have hγd : ∀ t ∈ Ioo (-(ε / 3)) (ε / 3), HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × F) γ t
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ), X (γ t))) := by
    intro t ht
    have h1 : HasDerivAt α (X (γ t)) t :=
      (hαd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have h2 : HasDerivAt γ ((1 : ℝ), X (γ t)) t :=
      ((hasDerivAt_id t).const_add q.1).prodMk h1
    exact hasMFDerivAt_iff_hasFDerivAt.2 h2.hasFDerivAt
  have hcomp : ∀ t ∈ Ioo (-(ε / 3)) (ε / 3), HasMFDerivAt 𝓘(ℝ, ℝ) I (Ψ ∘ γ) t
      ((mfderiv 𝓘(ℝ, ℝ × F) I Ψ (γ t)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((1 : ℝ), X (γ t)))) :=
    fun t ht => (hX _ (hγmem t ht)).2.1.hasMFDerivAt.comp t (hγd t ht)
  have hzero : ∀ t ∈ Ioo (-(ε / 3)) (ε / 3), mfderiv 𝓘(ℝ, ℝ) I (Ψ ∘ γ) t = 0 := by
    intro t ht
    rw [(hcomp t ht).mfderiv]
    refine ContinuousLinearMap.ext_ring ?_
    change mfderiv 𝓘(ℝ, ℝ × F) I Ψ (γ t) ((1 : ℝ) • ((1 : ℝ), X (γ t))) = 0
    rw [one_smul]
    exact (hX _ (hγmem t ht)).2.2
  have hσ' := abs_le.1 hσ
  have hσU : σ ∈ Ioo (-(ε / 3)) (ε / 3) := ⟨by linarith, by linarith⟩
  have h0U : (0 : ℝ) ∈ Ioo (-(ε / 3)) (ε / 3) := ⟨by linarith, by linarith⟩
  have heq := curve_eq_of_mfderiv_eq_zero (I := I) (f := Ψ ∘ γ) isOpen_Ioo isPreconnected_Ioo
    (fun t ht => (hcomp t ht).mdifferentiableAt) hzero hσU h0U
  refine ⟨α σ, hmem σ ⟨by linarith, by linarith⟩ _ (hsub (hαs' σ)),
    Metric.mem_closedBall.1 (hαs' σ), ?_⟩
  simpa only [Function.comp_apply, γ, add_zero, hα0', Prod.mk.eta] using heq

end Worldline

/-! ## Reads and the gluing core -/

/-- The space-time read at a chart time. -/
theorem iws_read {Iτ : Set ℝ} {Fl : MetricFlow.{u} Iτ} {N : Type*} (ψ : Fl.SpaceTime → N)
    (d : N) (c : Fl.RegularChart)
    (c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))) {s : ℝ}
    (hs : s ∈ c.times) (z : EuclideanSpace ℝ (Fin c.dim)) :
    lrstRead ψ d c c' (s, z) = ψ (c.toSpaceTime (c'.symm z, ⟨s, hs⟩)) := by
  simp only [lrstRead, lrstSliceRead, hs, ↓reduceDIte]

/-- The glued maps `D` along the whole sequence are the maps of a gluing core along `id`. -/
private theorem iws_exists_core [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R C) {a : ℝ} {M : ℕ}
    (hlt : ∀ k, (Z (φ (k + M))).shiftStart < a)
    (hS : Setting (limitRowWindow Z φ R M a) (limitRowWindowCorrespondence Z φ R C M a)
      (∅ ∩ Ioo a 0) (bamlerHn (Module.finrank ℝ E)))
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat id) :
    ∃ G : LimitRowGlueMapsCore Z φ R C M a hI hIn hcompat hZ.2.1 id, G.map = D.map := by
  have hSo : IsOpen (limitRowStar Z φ R C M a hI hIn hcompat) :=
    isOpen_limitRowStar hZ.2.1 hS hI hIn hcompat
  exact ⟨{ domain := D.domain
           map := D.map
           domain_open := D.domain_open
           domain_mono := D.domain_mono
           domain_subset := D.domain_subset
           exhausts := D.exhausts
           injOn := D.injOn
           slice_smooth := D.slice_smooth
           slice_metric := D.slice_metric
           joint_smooth := D.joint_smooth
           joint_metric := D.joint_metric
           time_vector := D.time_vector
           density_joint := fun c c' hc' =>
            (D.density_joint c c' hc').congr (isOpen_lrstChartRegion₀ c c' hSo)
              (fun _ _ _ => rfl) fun q hq => by
                have hq1 : q.1 ∈ c.times := interior_subset hq.1
                simp only [lrstChartFun, hq1, ↓reduceDIte]
                exact (limitRowAlongWholeTestsDensityEq (E := E) _ Z hlim φ R C hZ a M hlt hS
                  hI hIn hcompat id strictMono_id D _ (hq.2.2 hq1)).symm
           kernel_pairs := D.kernel_pairs }, rfl⟩

/-! ## The image worldline is nearly static -/

/-- **The image worldline is nearly static** (the frozen
`LimitRowImageWorldlineStaticStatement`); see the module docstring. -/
theorem limitRowImageWorldlineStatic : LimitRowImageWorldlineStaticStatement.{u} E := by
  intro _ Y Z htol φ R C hZ a M hlt hS hI hIn hcompat D c q t t' ht ht' htt' hint hstar r hr
  classical
  set Star := limitRowStar Z φ R C M a hI hIn hcompat with hStar
  have hSo : IsOpen Star := isOpen_limitRowStar hZ.2.1 hS hI hIn hcompat
  obtain ⟨G, hG⟩ := iws_exists_core htol hZ hlt hS D
  -- the chart of the carrier at `q`
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) q with hc'def
  have hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ q
  set z₀ : EuclideanSpace ℝ (Fin c.dim) := c' q with hz₀def
  have hz₀ : c'.symm z₀ = q := c'.left_inv (mem_chart_source _ q)
  have hz₀t : z₀ ∈ c'.target := c'.map_source (mem_chart_source _ q)
  -- the coordinate segment and a thickening inside the chart region of `ℛ*`
  set Kseg : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) := Icc t' t ×ˢ {z₀} with hKseg
  have hKsegc : IsCompact Kseg := isCompact_Icc.prod isCompact_singleton
  have hKsegW : Kseg ⊆ lrstChartRegion₀ c c' Star := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩
    have hz' : z = z₀ := hz
    rw [hz']
    refine ⟨hint hs, hz₀t, fun h => ?_⟩
    rw [hz₀]
    exact hstar s h hs
  obtain ⟨δ₀, hδ₀, hthick⟩ :=
    hKsegc.exists_thickening_subset_open (isOpen_lrstChartRegion₀ c c' hSo) hKsegW
  set ε : ℝ := δ₀ / 4 with hεdef
  have hε : 0 < ε := by positivity
  have hballK : ∀ w ∈ Kseg, Metric.ball w (2 * ε) ⊆ lrstChartRegion₀ c c' Star :=
    fun w hw => (Metric.ball_subset_thickening hw _).trans
      ((Metric.thickening_mono (by linarith) _).trans hthick)
  have hsegK : ∀ s ∈ Icc t' t, ((s, z₀) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈ Kseg :=
    fun s hs => ⟨hs, mem_singleton _⟩
  -- the compact tube `K_b = [t', t] × B̄(z₀, ε)`
  set Kb : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) := Icc t' t ×ˢ Metric.closedBall z₀ ε
    with hKb
  have hKbc : IsCompact Kb := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKbs : Kb ⊆ lrstChartRegion₀ c c' Star := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    refine hballK _ (hsegK s hs) ?_
    rw [Metric.mem_ball, Prod.dist_eq, dist_self]
    exact max_lt (by linarith) (lt_of_le_of_lt (Metric.mem_closedBall.1 hy) (by linarith))
  -- a slab of chart times around `[t', t]`
  have hmemt : ∀ s ∈ Icc t' t, ∀ σ : ℝ, |σ| < 2 * ε → s + σ ∈ c.times := by
    intro s hs σ hσ
    have hb : ((s + σ, z₀) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈ Metric.ball (s, z₀) (2 * ε) := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq,
        show s + σ - s = σ by ring]
      exact max_lt hσ (by linarith)
    exact interior_subset (hballK _ (hsegK s hs) hb).1
  set lo : ℝ := t' - ε with hlo
  set hi : ℝ := t + ε with hhi
  have hlot : lo ∈ c.times := by
    have h := hmemt t' ⟨le_rfl, htt'⟩ (-ε) (by rw [abs_neg, abs_of_pos hε]; linarith)
    rwa [← sub_eq_add_neg] at h
  have hhit : hi ∈ c.times := hmemt t ⟨htt', le_rfl⟩ ε (by rw [abs_of_pos hε]; linarith)
  have hslab : Icc lo hi ⊆ c.times := c.ordConnected_times.out hlot hhit
  have hlohi : lo < hi := by linarith
  have hSol := c.isRicciFlowOn.isSolutionOn_closed hlohi hslab
  have hcs : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  have hP : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      pullbackMetricCoefficients (c.metric q.1) c'.symm q.2) (Ioo lo hi ×ˢ c'.target) :=
    ChartScalar.contDiffOn_joint_pullbackMetricCoefficients hSol.smoothMetric isOpen_Ioo
      (fun t ht => ht) c'.open_target hcs
  have hKbP : Kb ⊆ Ioo lo hi ×ˢ c'.target := by
    rintro ⟨s, y⟩ hp
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, (hKbs hp).2.1⟩
  -- a bound for the limit chart metrics on `K_b`
  obtain ⟨Λ₀, hΛ₀⟩ := hKbc.exists_bound_of_continuousOn (hP.continuousOn.mono hKbP)
  have hz₀K : ((t, z₀) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈ Kb :=
    ⟨⟨htt', le_rfl⟩, Metric.mem_closedBall_self hε.le⟩
  have hΛ₀0 : 0 ≤ Λ₀ := (norm_nonneg _).trans (hΛ₀ _ hz₀K)
  have hlim1 : ∀ p ∈ Kb, ∀ u : EuclideanSpace ℝ (Fin c.dim), ‖u‖ ≤ 1 →
      pullbackMetricCoefficients (c.metric p.1) c'.symm p.2 u u ≤ Λ₀ := by
    intro p hp u hu
    set P := pullbackMetricCoefficients (c.metric p.1) c'.symm p.2 with hPdef
    have h1 : ‖P u u‖ ≤ ‖P‖ * ‖u‖ * ‖u‖ := P.le_opNorm₂ u u
    have h3 : 0 ≤ ‖P‖ := norm_nonneg _
    have h4 : 0 ≤ ‖u‖ := norm_nonneg _
    have h6 : ‖u‖ * ‖u‖ ≤ 1 := by nlinarith
    have h5 : ‖P‖ * ‖u‖ * ‖u‖ ≤ ‖P‖ := by
      rw [mul_assoc]
      exact mul_le_of_le_one_right h3 h6
    have h7 : ‖P u u‖ ≤ Λ₀ := h1.trans (h5.trans (hΛ₀ p hp))
    rw [Real.norm_eq_abs] at h7
    exact (le_abs_self _).trans h7
  -- `C⁰` convergence of the pulled back row metrics on `K_b × B̄ × B̄`
  set S4 : Set (ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim)) :=
    (fun p : (ℝ × EuclideanSpace ℝ (Fin c.dim)) ×
        (EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim)) =>
      (p.1.1, p.1.2, p.2.1, p.2.2)) ''
      (Kb ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1)) with hS4
  have hS4c : IsCompact S4 :=
    (hKbc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).image
      (by fun_prop)
  have hS4s : S4 ⊆ lrstChartRegion c c' Star := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(hKbs hp.1).1, (hKbs hp.1).2.1, (hKbs hp.1).2.2⟩
  obtain ⟨k₀, hk₀⟩ := D.joint_metric c c' hc' S4 hS4c hS4s 0 1 one_pos
  set Λ : ℝ := Λ₀ + 1 with hΛ
  have hΛ0 : 0 ≤ Λ := by linarith
  have hupper : ∀ k, k₀ ≤ k → ∀ p ∈ Kb, ∀ hp : p.1 ∈ c.times,
      ∀ v : EuclideanSpace ℝ (Fin c.dim), pullbackMetricCoefficients
        ((Z (φ k)).S.base.metric ((Z (φ k)).T + p.1))
        (lrstSliceRead (D.map k) c c' p.1 hp) p.2 v v ≤ Λ * ‖v‖ ^ 2 := by
    intro k hk p hp hp1 v
    refine RicciFlow.Analysis.Manifold.bilin_apply_self_le_of_unit _ (fun u hu => ?_) v
    have hu1 : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1 :=
      mem_closedBall_zero_iff.2 hu
    have hm : ((p.1, p.2, u, u) : ℝ × EuclideanSpace ℝ (Fin c.dim) ×
        EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim)) ∈ S4 :=
      ⟨((p.1, p.2), (u, u)), ⟨hp, hu1, hu1⟩, rfl⟩
    have hb := hk₀ k hk 0 le_rfl _ hm
    simp only [CheegerGromovCompactness.mapDerivNorm, norm_iteratedFDeriv_zero,
      Real.norm_eq_abs] at hb
    have hb' : |pullbackMetricCoefficients ((Z (φ k)).S.base.metric ((Z (φ k)).T + p.1))
        (lrstSliceRead (D.map k) c c' p.1 hp1) p.2 u u -
        pullbackMetricCoefficients (c.metric p.1) c'.symm p.2 u u| ≤ 1 := by
      convert hb using 3
      · simp only [lrstRowMetricCoord, hp1, ↓reduceDIte]
        rfl
      · rfl
    linarith [(abs_le.1 hb').2, hlim1 p hp u hu]
  -- the compact chart image of `K_b`
  set d₀ : R.flow.SpaceTime := c.toSpaceTime (q, ⟨t, ht⟩) with hd₀
  set Lr := lrstRead (fun y : R.flow.SpaceTime => y) d₀ c c' '' Kb with hLrdef
  have hrc : ContinuousOn (lrstRead (fun y : R.flow.SpaceTime => y) d₀ c c') Kb :=
    (continuousOn_lrstRead_id c c' d₀).mono fun p hp =>
      ⟨interior_subset (hKbs hp).1, (hKbs hp).2.1⟩
  have hLrc : IsCompact Lr := hKbc.image_of_continuousOn hrc
  have hLrs : Lr ⊆ Star := by
    rintro _ ⟨p, hp, rfl⟩
    exact ((mem_lrstChartRegion₀_iff c c' d₀ _ p).1 (hKbs hp)).2.2
  have hLr : ∀ p ∈ Kb, ∀ h : p.1 ∈ c.times, c.toSpaceTime (c'.symm p.2, ⟨p.1, h⟩) ∈ Lr :=
    fun p hp h => ⟨p, hp, by simp only [lrstRead, h, ↓reduceDIte, lrstSliceRead]⟩
  -- finitely many centres
  obtain ⟨T, hTK, hcover⟩ := hKsegc.elim_nhds_subcover (fun w => Metric.ball w (ε / 4))
    (fun w _ => Metric.ball_mem_nhds w (by positivity))
  -- the number of steps and the field size
  obtain ⟨N, hN⟩ := exists_nat_ge ((t - t') / (ε / 4))
  have hN' : t - t' ≤ N * (ε / 4) := (div_le_iff₀ (by positivity)).1 hN
  obtain ⟨δ', hδ'0, hδ'1, hδ'N, hδ'r⟩ : ∃ δ' : ℝ, 0 < δ' ∧ δ' < 1 / 2 ∧
      (N : ℝ) * δ' < 1 / 2 ∧ Real.sqrt Λ * ((N : ℝ) * (δ' * (ε / 3))) < r := by
    have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), x < 1 / 2 ∧ (N : ℝ) * x < 1 / 2 ∧
        Real.sqrt Λ * ((N : ℝ) * (x * (ε / 3))) < r := by
      refine (eventually_lt_nhds (by norm_num)).and (Filter.Eventually.and ?_ ?_)
      · exact (by fun_prop : Continuous fun x : ℝ => (N : ℝ) * x).continuousAt.eventually_lt
          continuousAt_const (by norm_num)
      · exact (by fun_prop : Continuous fun x : ℝ =>
          Real.sqrt Λ * ((N : ℝ) * (x * (ε / 3)))).continuousAt.eventually_lt
          continuousAt_const (by simpa using hr)
    obtain ⟨x, hx, hx0⟩ :=
      ((h1.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
    exact ⟨x, hx0, hx⟩
  set D' : ℝ := δ' * (ε / 3) with hD'
  have hD'0 : 0 ≤ D' := by positivity
  have hND' : (N : ℝ) * D' < ε / 6 := by
    rw [hD']
    nlinarith [mul_pos (sub_pos.2 hδ'N) hε]
  -- the eventual fields on the finitely many balls
  have hballT : ∀ w ∈ T, Metric.ball w (2 * ε) ⊆ lrstChartRegion₀ c c' Star :=
    fun w hw => hballK w (hTK w hw)
  have hFev := (Filter.eventually_all_finset T).2 fun w hw =>
    limitRowGlueWorldlineChartField (E := E) Y Z htol φ R C hZ a M hlt hS hI hIn hcompat id
      strictMono_id G c c' hc' w ε hε (hballT w hw) δ' hδ'0
  filter_upwards [hFev, eventually_ge_atTop k₀, D.exhausts Lr hLrc hLrs] with k hkF hk0 hkdom
  set Ψ := lrstRead (G.map k) (Z (φ k)).p c c' with hΨ
  have hwl : ∀ w ∈ T, ∀ p ∈ Metric.ball w (ε / 2), ∀ σ : ℝ, |σ| ≤ ε / 4 →
      ∃ z', (p.1 + σ, z') ∈ Metric.closedBall w ε ∧ dist z' p.2 ≤ D' ∧
        Ψ (p.1 + σ, z') = Ψ p := by
    intro w hw p hp σ hσ
    obtain ⟨X, K, hXL, hX⟩ := hkF w hw
    exact iws_worldline_of_small_field hε hδ'0.le hδ'1.le hXL hX hp hσ
  -- iterating the worldline steps backwards from `(t, z₀)`
  have hind : ∀ n : ℕ, n ≤ N → ∀ s ∈ Icc t' t, t - s ≤ n * (ε / 4) →
      ∃ z, dist z z₀ ≤ n * D' ∧ Ψ (s, z) = Ψ (t, z₀) := by
    intro n
    induction n with
    | zero =>
      intro _ s hs hts
      have hst : s = t := by push_cast at hts; linarith [hs.2]
      exact ⟨z₀, by simp, by rw [hst]⟩
    | succ n ih =>
      intro hn s hs hts
      set s₁ := min (s + ε / 4) t with hs₁
      have hs₁t : s₁ ≤ t := min_le_right _ _
      have hss₁ : s ≤ s₁ := le_min (by linarith) hs.2
      have hs₁s : s₁ ≤ s + ε / 4 := min_le_left _ _
      have hs₁mem : s₁ ∈ Icc t' t := ⟨hs.1.trans hss₁, hs₁t⟩
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hts₁ : t - s₁ ≤ n * (ε / 4) := by
        rcases min_cases (s + ε / 4) t with ⟨h, _⟩ | ⟨h, _⟩
        · rw [hs₁, h]
          push_cast at hts
          linarith
        · rw [hs₁, h, sub_self]
          positivity
      obtain ⟨z₁, hz₁, hΨ₁⟩ := ih (by omega) s₁ hs₁mem hts₁
      obtain ⟨w, hwT, hw⟩ := mem_iUnion₂.1 (hcover (hsegK s₁ hs₁mem))
      have hnN : (n : ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
      have hnD : (n : ℝ) * D' < ε / 4 := by
        have := mul_le_mul_of_nonneg_right hnN hD'0
        linarith
      have hq' : ((s₁, z₁) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈ Metric.ball w (ε / 2) := by
        rw [Metric.mem_ball]
        have h1 : dist ((s₁, z₁) : ℝ × EuclideanSpace ℝ (Fin c.dim)) (s₁, z₀) = dist z₁ z₀ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
        have h2 : dist ((s₁, z₀) : ℝ × EuclideanSpace ℝ (Fin c.dim)) w < ε / 4 := hw
        linarith [dist_triangle ((s₁, z₁) : ℝ × EuclideanSpace ℝ (Fin c.dim)) (s₁, z₀) w]
      obtain ⟨z', -, hz', hΨ'⟩ := hwl w hwT (s₁, z₁) hq' (s - s₁)
        (by rw [abs_le]; constructor <;> linarith)
      refine ⟨z', ?_, ?_⟩
      · calc dist z' z₀ ≤ dist z' z₁ + dist z₁ z₀ := dist_triangle _ _ _
          _ ≤ D' + n * D' := add_le_add hz' hz₁
          _ = ((n + 1 : ℕ) : ℝ) * D' := by push_cast; ring
      · have hs1 : s₁ + (s - s₁) = s := by ring
        simp only [hs1] at hΨ'
        rw [hΨ', hΨ₁]
  intro s hs hsI
  obtain ⟨zs, hzs, hΨs⟩ := hind N le_rfl s hsI (by linarith [hsI.1])
  rw [hΨ, iws_read _ _ c c' hs, iws_read _ _ c c' ht, hz₀, hG] at hΨs
  rw [← hΨs, ← hz₀]
  -- the segment `[z₀, z_s]` at time `s`
  have hzsN : dist zs z₀ < ε := by linarith
  have hsub : Metric.closedBall z₀ (dist zs z₀) ⊆ Metric.ball z₀ ε :=
    Metric.closedBall_subset_ball hzsN
  have hsegB : segment ℝ z₀ zs ⊆ Metric.closedBall z₀ (dist zs z₀) :=
    (convex_closedBall z₀ _).segment_subset (Metric.mem_closedBall_self dist_nonneg)
      (Metric.mem_closedBall.2 le_rfl)
  have hzK : ∀ z ∈ Metric.ball z₀ ε, ((s, z) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈ Kb :=
    fun z hz => ⟨hsI, Metric.ball_subset_closedBall hz⟩
  have hfs : ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ (lrstSliceRead (D.map k) c c' s hs)
      (Metric.ball z₀ ε) :=
    (D.slice_smooth c k s hs).comp (hcs.mono fun z hz => (hKbs (hzK z hz)).2.1)
      fun z hz => hkdom (hLr _ (hzK z hz) hs)
  have hseg := RicciFlow.Analysis.Manifold.riemannianEDistOf_le_of_pullbackMetric_segment
    ((Z (φ k)).S.base.metric ((Z (φ k)).T + s)) (f := lrstSliceRead (D.map k) c c' s hs)
    Metric.isOpen_ball (hfs.of_le (by exact_mod_cast le_top)) (hsegB.trans hsub) hΛ0
    (fun y hy => hupper k hk0 (s, y) (hzK y (hsub (hsegB hy))) hs (zs - z₀))
  refine lt_of_le_of_lt hseg ((ENNReal.ofReal_lt_ofReal_iff hr).2 ?_)
  have hn : ‖zs - z₀‖ ≤ N * D' := by rw [← dist_eq_norm]; exact hzs
  calc Real.sqrt Λ * ‖zs - z₀‖ ≤ Real.sqrt Λ * (N * D') :=
        mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)
    _ < r := hδ'r

/-- **Closeness to the image worldline** (the frozen `LimitRowImageWorldlineCloseStatement`),
from the static child and the floor over it. -/
theorem limitRowImageWorldlineClose : LimitRowImageWorldlineCloseStatement.{u} E :=
  limitRowImageWorldlineClose_of_children limitRowImageWorldlineStatic
    (limitRowImageWorldlineFloor_of_static limitRowImageWorldlineStatic)

end RicciFlow.Bamler.Structure
