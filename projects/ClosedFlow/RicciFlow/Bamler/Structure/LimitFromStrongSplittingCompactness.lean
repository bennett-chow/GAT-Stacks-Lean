/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitFromStrongSplitting
import DifferentialGeometry.Analysis.Calculus.Compactness.CountableFiniteJet.Indexed

/-! # The compactness step of `Thm_limit_from_strong_splitting`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem
`Thm_limit_from_strong_splitting` (line 5331): "after passing to a subsequence, the
coordinates `yⁱ` converge in `C^∞_loc` to smooth `y∞`". The source proof: the Gaussian
moments of Prop 12.21 and the density floor give local `L²` bounds, the curvature-radius
floor gives interior parabolic estimates, and Arzelà–Ascoli with a diagonal argument
gives the limit.

## Main results

* `StrongSplittingSliceCoordinateBoundStatement E k` (**child**, the interior
  estimates): in every atlas chart of `N` and on every compact subset of its target, the
  chart expressions of the coordinates at time `T + t` are eventually bounded in `C^r`,
  for every `r`.
* `exists_coordinateLimit_of_bounds` (proved): on a σ-compact manifold, a countable
  family of sequences of functions whose chart expressions are eventually smooth and
  eventually bounded in every `C^r` on compact subsets of every atlas chart target has a
  subsequence converging, in every atlas chart, in `C^∞` on compacts to smooth limits.
  The proof is a countable diagonal extraction over a countable cover by chart balls
  (pointwise limits), then the subsequence principle chart by chart.
* `strongSplittingSliceCompactness_of_children` (proved):
  `StrongSplittingSliceCompactnessStatement E k` over the child.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Generic: `C^∞` compactness on a manifold -/

section Generic

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ H] in
/-- `C^p` convergence on `K` gives pointwise convergence on `K`. -/
theorem tendsto_of_mapCPConvergenceOn {K : Set H} {p : ℕ} {Φ : ℕ → H → ℝ} {Φinf : H → ℝ}
    (h : MapCPConvergenceOn K p Φ Φinf) {x : H} (hx : x ∈ K) :
    Tendsto (fun k => Φ k x) atTop (𝓝 (Φinf x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k0, hk0⟩ := h (ε / 2) (by positivity)
  refine ⟨k0, fun k hk => ?_⟩
  have hb := hk0 k hk 0 (Nat.zero_le p) x hx
  rw [mapDerivNorm, norm_iteratedFDeriv_zero] at hb
  rw [dist_eq_norm]
  exact lt_of_le_of_lt hb (by linarith)

omit [FiniteDimensional ℝ H] in
/-- `C^p` convergence on `K` only sees the limit near `K`. -/
theorem mapCPConvergenceOn_congr_nhds {K : Set H} {p : ℕ} {Φ : ℕ → H → ℝ}
    {Φinf Ψ : H → ℝ} (h : MapCPConvergenceOn K p Φ Φinf)
    (hΨ : ∀ x ∈ K, Φinf =ᶠ[𝓝 x] Ψ) : MapCPConvergenceOn K p Φ Ψ := by
  intro ε hε
  obtain ⟨k0, hk0⟩ := h ε hε
  refine ⟨k0, fun k hk r hr x hx => ?_⟩
  have heq : (fun y => Φ k y - Φinf y) =ᶠ[𝓝 x] (fun y => Φ k y - Ψ y) :=
    (hΨ x hx).mono fun y hy => by simp only [hy]
  have := hk0 k hk r hr x hx
  rwa [mapDerivNorm, (heq.iteratedFDeriv ℝ r).eq_of_nhds] at this

/-- One sequence on one open set: a `C^p` convergent subsequence. -/
theorem exists_local_cP_subseq {V : Set H} (hV : IsOpen V) (p : ℕ) (f : ℕ → H → ℝ)
    (hf : ∀ᶠ k in atTop, ContDiffOn ℝ ((p + 1 : ℕ) : ℕ∞ω) (f k) V)
    (hb : ∀ q, q ≤ p + 1 → ∀ S : Set H, IsCompact S → S ⊆ V →
      ∃ C : ℝ, ∀ᶠ k in atTop, ∀ x ∈ S, ‖iteratedFDeriv ℝ q (f k) x‖ ≤ C) :
    ∃ (ρ : ℕ → ℕ) (G : H → ℝ), StrictMono ρ ∧ ContDiffOn ℝ (p : ℕ∞ω) G V ∧
      ∀ S : Set H, IsCompact S → S ⊆ V → MapCPConvergenceOn S p (fun k => f (ρ k)) G := by
  obtain ⟨ρ, G, hρ, hG⟩ :=
    exists_countable_indexed_finite_order_subsequence_of_eventual_regularity
      (ι := Unit) (fun _ => H) (fun _ => ℝ) (fun _ => V) (fun _ => hV) (fun _ => p)
      (fun _ => f) (fun _ => hf) (fun _ => hb)
  exact ⟨ρ, G (), hρ, (hG ()).1, (hG ()).2⟩

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold 𝓘(ℝ, H) ∞ N]
  [SigmaCompactSpace N]

omit [NormedSpace ℝ H] [FiniteDimensional ℝ H] [IsManifold 𝓘(ℝ, H) ∞ N]
  [SigmaCompactSpace N] in
/-- A ball around a chart point, with closure inside the chart target. -/
theorem exists_ball_closedBall_subset_target (x : N) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.closedBall (chartAt H x x) δ ⊆ (chartAt H x).target := by
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp (chartAt H x).open_target _ (mem_chart_target H x)
  exact ⟨ε / 2, by positivity,
    (Metric.closedBall_subset_ball (by linarith)).trans hball⟩

/-- **Generic `C^∞` compactness on a σ-compact manifold.** -/
theorem exists_coordinateLimit_of_bounds {ι : Type*} [Countable ι] (Y : ι → ℕ → N → ℝ)
    (hsmooth : ∀ a, ∀ c ∈ atlas H N, ∀ S ⊆ c.target, IsCompact S →
      ∀ᶠ i in atTop, ∀ z ∈ S, ContDiffAt ℝ ∞ (fun w => Y a i (c.symm w)) z)
    (hbound : ∀ a, ∀ c ∈ atlas H N, ∀ S ⊆ c.target, IsCompact S → ∀ r : ℕ,
      ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ S, ‖iteratedFDeriv ℝ r (fun w => Y a i (c.symm w)) z‖ ≤ C) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ yinf : ι → N → ℝ,
      (∀ a, ContMDiff 𝓘(ℝ, H) 𝓘(ℝ, ℝ) ∞ (yinf a)) ∧
      ∀ a, ∀ c ∈ atlas H N, MapCInfConvergenceOnCompacts c.target
        (fun i z => Y a (ψ i) (c.symm z)) (fun z => yinf a (c.symm z)) := by
  classical
  -- Step 1: pointwise limits along one subsequence, from a countable cover by chart balls
  choose δ hδ hδt using fun x : N => exists_ball_closedBall_subset_target (H := H) x
  set W : N → Set N := fun x =>
    (chartAt H x).source ∩ chartAt H x ⁻¹' Metric.ball (chartAt H x x) (δ x) with hW
  have hWn : ∀ x, W x ∈ 𝓝 x := fun x =>
    ((chartAt H x).isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
      ⟨mem_chart_source H x, Metric.mem_ball_self (hδ x)⟩
  obtain ⟨P, hPc, hPcov⟩ := countable_cover_nhds hWn
  have : Countable P := hPc.to_subtype
  have hsm1 : ∀ a, ∀ x : N, ∀ᶠ i in atTop, ContDiffOn ℝ (((0 : ℕ) + 1 : ℕ) : ℕ∞ω)
      (fun w => Y a i ((chartAt H x).symm w)) (Metric.ball (chartAt H x x) (δ x)) := by
    intro a x
    filter_upwards [hsmooth a _ (chart_mem_atlas H x) _ (hδt x) (isCompact_closedBall _ _)]
      with i hi z hz
    exact ((hi z (Metric.ball_subset_closedBall hz)).of_le (by exact_mod_cast le_top))
      |>.contDiffWithinAt
  obtain ⟨ψ, lim, hψ, hlim⟩ :=
    exists_countable_indexed_finite_order_subsequence_of_eventual_regularity
      (ι := ι × P) (fun _ => H) (fun _ => ℝ)
      (fun q => Metric.ball (chartAt H (q.2 : N) (q.2 : N)) (δ q.2))
      (fun _ => Metric.isOpen_ball) (fun _ => 0)
      (fun q i w => Y q.1 i ((chartAt H (q.2 : N)).symm w))
      (fun q => hsm1 q.1 q.2)
      (fun q r _ S hS hSU => hbound q.1 _ (chart_mem_atlas H (q.2 : N)) S
        (hSU.trans (Metric.ball_subset_closedBall.trans (hδt q.2))) hS r)
  have hpt : ∀ a z, ∃ l, Tendsto (fun i => Y a (ψ i) z) atTop (𝓝 l) := by
    intro a z
    have hz : z ∈ ⋃ x ∈ P, W x := hPcov.symm ▸ mem_univ z
    obtain ⟨x, hxP, hzx⟩ := mem_iUnion₂.mp hz
    refine ⟨lim (a, ⟨x, hxP⟩) (chartAt H x z), ?_⟩
    have h := tendsto_of_mapCPConvergenceOn
      ((hlim (a, ⟨x, hxP⟩)).2 {chartAt H x z} isCompact_singleton
        (singleton_subset_iff.mpr hzx.2)) (mem_singleton _)
    simpa only [(chartAt H x).left_inv hzx.1] using h
  set yinf : ι → N → ℝ := fun a z => limUnder atTop (fun i => Y a (ψ i) z) with hyinf
  have hyt : ∀ a z, Tendsto (fun i => Y a (ψ i) z) atTop (𝓝 (yinf a z)) := fun a z =>
    tendsto_nhds_limUnder (hpt a z)
  -- Step 2: along any further subsequence, a `C^p` convergent one with limit `yinf`
  have hstep : ∀ a, ∀ c ∈ atlas H N, ∀ V : Set H, IsOpen V → ∀ S : Set H, IsCompact S →
      V ⊆ S → S ⊆ c.target → ∀ p : ℕ, ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ ContDiffOn ℝ (p : ℕ∞ω) (fun z => yinf a (c.symm z)) V ∧
        ∀ K : Set H, IsCompact K → K ⊆ V → MapCPConvergenceOn K p
          (fun k z => Y a (ψ (σ (ρ k))) (c.symm z)) (fun z => yinf a (c.symm z)) := by
    intro a c hc V hV S hS hVS hSt p σ hσ
    have hψσ : Tendsto (fun k => ψ (σ k)) atTop atTop :=
      (hψ.comp hσ).tendsto_atTop
    obtain ⟨ρ, G, hρ, hG, hconv⟩ := exists_local_cP_subseq hV p
      (fun k w => Y a (ψ (σ k)) (c.symm w))
      (by
        filter_upwards [hψσ.eventually (hsmooth a c hc S hSt hS)] with k hk z hz
        exact ((hk z (hVS hz)).of_le (by exact_mod_cast le_top)).contDiffWithinAt)
      (fun q _ K hK hKV => by
        obtain ⟨C, hC⟩ := hbound a c hc K (hKV.trans (hVS.trans hSt)) hK q
        exact ⟨C, hψσ.eventually hC⟩)
    have hGeq : ∀ z ∈ V, G z = yinf a (c.symm z) := by
      intro z hz
      refine tendsto_nhds_unique (tendsto_of_mapCPConvergenceOn
        (hconv {z} isCompact_singleton (singleton_subset_iff.mpr hz)) (mem_singleton z)) ?_
      exact (hyt a (c.symm z)).comp ((hσ.comp hρ).tendsto_atTop)
    refine ⟨ρ, hρ, hG.congr fun z hz => (hGeq z hz).symm, fun K hK hKV => ?_⟩
    refine mapCPConvergenceOn_congr_nhds (hconv K hK hKV) fun x hx => ?_
    filter_upwards [hV.mem_nhds (hKV hx)] with z hz using hGeq z hz
  -- Step 3: smoothness of the limits
  have hsmoothLim : ∀ a, ContMDiff 𝓘(ℝ, H) 𝓘(ℝ, ℝ) ∞ (yinf a) := by
    intro a z
    have hc := chart_mem_atlas H z
    have hloc : ContDiffOn ℝ ∞ (fun w => yinf a ((chartAt H z).symm w))
        (Metric.ball (chartAt H z z) (δ z)) := by
      refine contDiffOn_infty.mpr fun p => ?_
      obtain ⟨ρ, -, hp, -⟩ := hstep a _ hc _ Metric.isOpen_ball _ (isCompact_closedBall _ _)
        Metric.ball_subset_closedBall (hδt z) p id strictMono_id
      exact hp
    have hat : ContMDiffAt 𝓘(ℝ, H) 𝓘(ℝ, ℝ) ∞ (fun w => yinf a ((chartAt H z).symm w))
        (chartAt H z z) :=
      (hloc.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hδ z)))).contMDiffAt
    have hch : ContMDiffAt 𝓘(ℝ, H) 𝓘(ℝ, H) ∞ (chartAt H z) z :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
        (mem_chart_source H z)
    refine (hat.comp z hch).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt H z).open_source.mem_nhds (mem_chart_source H z)] with w hw
    simp only [Function.comp_apply, (chartAt H z).left_inv hw]
  -- Step 4: the subsequence principle in an arbitrary atlas chart
  refine ⟨ψ, hψ, yinf, hsmoothLim, fun a c hc K hK hKt p => ?_⟩
  obtain ⟨V, hV, hKV, hVt, hVc⟩ := exists_open_between_and_isCompact_closure hK c.open_target hKt
  by_contra hbad
  simp only [MapCPConvergenceOn, not_forall, not_exists, not_le] at hbad
  obtain ⟨ε, hε, hfreq⟩ := hbad
  have hfr : ∃ᶠ k in atTop, ∃ r ≤ p, ∃ x ∈ K,
      ε < mapDerivNorm r (fun z => Y a (ψ k) (c.symm z)) (fun z => yinf a (c.symm z)) x := by
    refine frequently_atTop.mpr fun k0 => ?_
    obtain ⟨k, hk, r, hr, x, hx, hlt⟩ := hfreq k0
    exact ⟨k, hk, r, hr, x, hx, hlt⟩
  obtain ⟨σ, hσ, hσbad⟩ := extraction_of_frequently_atTop hfr
  obtain ⟨ρ, hρ, -, hconv⟩ := hstep a c hc V hV _ hVc subset_closure hVt p σ hσ
  obtain ⟨k0, hk0⟩ := hconv K hK hKV (ε / 2) (by positivity)
  obtain ⟨r, hr, x, hx, hlt⟩ := hσbad (ρ k0)
  have := hk0 k0 le_rfl r hr x hx
  linarith

end Generic

/-! ## The child and the proof of the compactness statement -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (interior estimates in slice coordinates).** In every atlas chart `c` of `N`
and on every compact `K ⊆ c.target`, the chart expressions `yⁱ_a(T + t) ∘ chartᵢ ∘ c⁻¹`
of the coordinates are eventually bounded in `C^r`, for every `r`. Source
(`Thm_limit_from_strong_splitting`, "standard local derivative estimates and
`Prop_properties_splitting_map`"): the Gaussian moment bounds of Prop 12.21 bound
`∫ |yⁱ|² dν` on the window, the density floor turns these into `L²` bounds on chart
images of compacta over `[T + t - η, T + t]`, the curvature-radius floor gives interior
parabolic (Shi-type) estimates for the heat equation on backward parabolic
neighbourhoods, and the `C^∞` convergence of the coordinate metrics turns the resulting
bounds on `|∇^r yⁱ|` into bounds on the coordinate derivatives. -/
def StrongSplittingSliceCoordinateBoundStatement (k : ℕ) : Prop :=
  ∀ (Y : ℝ) (X : ℕ → LimitRow.{u} E Y) (y : ∀ i, Fin k → ℝ → (X i).M → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ t : ℝ, t < 0 →
    ∀ (d : ℕ) (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
      [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
      (g : SmoothRiemannianMetric (𝓡 d) N), d = Module.finrank ℝ E →
    ∀ L : SliceConvergence X φ t g, ∀ a : Fin k,
    ∀ c ∈ atlas (EuclideanSpace ℝ (Fin d)) N, ∀ K ⊆ c.target, IsCompact K → ∀ r : ℕ,
      ∃ C : ℝ, ∀ᶠ i in atTop, ∀ z ∈ K,
        ‖iteratedFDeriv ℝ r
          (fun w => y (φ i) a ((X (φ i)).T + t) (L.chart i (c.symm w))) z‖ ≤ C

/-- Eventually the slice time `T + t` lies in the splitting band of the row. -/
theorem LimitRow.eventually_mem_band {Y : ℝ} {X : ℕ → LimitRow.{u} E Y}
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) {t : ℝ} (ht : t < 0) :
    ∀ᶠ i in atTop, (X i).T + t ∈
      Icc (splittingStart (X i).T (X i).tolerance 1) (splittingEnd (X i).T (X i).tolerance 1) := by
  have hnt : 0 < -t := neg_pos.mpr ht
  filter_upwards [hlim.eventually (ge_mem_nhds hnt),
    hlim.eventually (ge_mem_nhds (inv_pos.mpr hnt))] with i h1 h2
  have hε := (X i).tolerance_mem.1
  have h3 : -t ≤ (X i).tolerance⁻¹ := (le_inv_comm₀ hε hnt).mp h2
  simp only [splittingStart, splittingEnd, one_pow, mul_one, mem_Icc]
  constructor <;> linarith

/-- The chart expressions of the coordinates are eventually smooth near compacta. -/
theorem SliceConvergence.eventually_contDiffAt {Y : ℝ} {X : ℕ → LimitRow.{u} E Y}
    {φ : ℕ → ℕ} {t : ℝ} {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    {g : SmoothRiemannianMetric (𝓡 d) N} (L : SliceConvergence X φ t g) {k : ℕ}
    {y : ∀ i, Fin k → ℝ → (X i).M → ℝ}
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0))
    (hy : ∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) (hφ : StrictMono φ) (ht : t < 0) (a : Fin k)
    {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin d)) N) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hSt : S ⊆ c.target) (hS : IsCompact S) :
    ∀ᶠ i in atTop, ∀ z ∈ S, ContDiffAt ℝ ∞
      (fun w => y (φ i) a ((X (φ i)).T + t) (L.chart i (c.symm w))) z := by
  have hband := LimitRow.eventually_mem_band (hlim.comp hφ.tendsto_atTop) ht
  have hexh := L.exhausts (c.symm '' S) (hS.image_of_continuousOn (c.continuousOn_symm.mono hSt))
  filter_upwards [hband, hexh] with i hb hi z hz
  have h1 : ContMDiffAt (𝓡 d) (𝓡 d) ∞ c.symm z :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc) (hSt hz)
  have h2 : ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (L.chart i) (c.symm z) :=
    (L.chart_smooth i).contMDiffAt ((L.domain_open i).mem_nhds (hi ⟨z, hz, rfl⟩))
  have h3 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y (φ i) a ((X (φ i)).T + t)) :=
    splitting_component_contMDiff ((hy (φ i)).smooth a) hb
  exact ((h3 _).comp z (h2.comp z h1)).contDiffAt

/-- **The compactness step of `Thm_limit_from_strong_splitting`, over the interior
estimates child.** -/
theorem strongSplittingSliceCompactness_of_children {k : ℕ}
    (hB : StrongSplittingSliceCoordinateBoundStatement.{u} E k) :
    StrongSplittingSliceCompactnessStatement.{u} E k := by
  intro Y X y hlim hy φ hφ t ht d N _ _ _ _ _ g hd L
  obtain ⟨ψ, hψ, yinf, hsm, hconv⟩ := exists_coordinateLimit_of_bounds
    (fun a i x => y (φ i) a ((X (φ i)).T + t) (L.chart i x))
    (fun a c hc S hSt hS => L.eventually_contDiffAt hlim hy hφ ht a hc hSt hS)
    (fun a c hc S hSt hS r => hB Y X y hlim hy φ hφ t ht d N g hd L a c hc S hSt hS r)
  exact ⟨ψ, hψ, yinf, hsm, hconv⟩

end RicciFlow.Bamler.Structure
