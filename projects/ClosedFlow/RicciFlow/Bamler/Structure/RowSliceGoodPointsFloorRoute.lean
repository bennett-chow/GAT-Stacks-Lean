/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenChartsProof
import RicciFlow.Bamler.MetricFlow.PointKernelCommonTime
import RicciFlow.Bamler.MetricFlow.OriginalKernelTransport
import RicciFlow.Bamler.Transport.IntervalOrdinaryComparison
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonTime

/-! # Good row points with a common limit are close: the curvature-floor route

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, Definition 6.7, Definition 6.10 (kernel form of
the convergence of points) and the `W₁`-monotonicity of conjugate heat flows; Bamler, HK paper
arXiv:2008.07093v3, `HK08-arxiv-3.tex`, `Cor_P_sub_Pvar`(b) (l.1916–1925, proof l.2054–2107),
used through the kernel-checked interval reverse comparison
`transport_subset_ordinary_on_of_continuous_threshold` (`IntervalOrdinaryComparison.lean`).

`rowSliceGoodPointsCloseStatementGen'_floorRoute` proves the frozen
`RowSliceGoodPointsCloseStatementGen'` (`RowSliceGenChartsProof.lean`) with no children. It
keeps the curvature floor `r_Rm ≥ ρ` at the points `x i` and uses neither regularity of the
limit point nor `ℛ = ℛ*`. With `r₀ = min (ρ/2, r, 1) / A'` and `θ = r₀²`:

* (C1) both backward kernels converge within `C` to the kernel of `p`; outside exceptional time
  sets of small measure they are `W₁`-close in the ambient slices, so at some common time `τ`
  of `[-a - 3θ/4, -a - θ/2]` the two row kernels are `2r₀/3`-close
  (`ConjugateFlowConvergesWithin.eventually_exceptional`, `wassersteinOnePrimal_le_of_map_le`);
* (C2) `W₁` monotonicity backward in time carries this to the time `t_i - θ ≤ τ`
  (`wassersteinOnePrimal_kernelProbability_mono`), and from the support flow to the original
  flow (`wassersteinOnePrimal_kernel_val_le`), i.e. `x'_{σ i} ∈ P*(x_i; r₀, -θ)`;
* (C3) `Cor_P_sub_Pvar`(b), with `|Ric| ≤ n² |Rm| ≤ 4 n² ρ⁻² ≤ 4 n² r₀⁻²` on the cylinder of
  radius `A' r₀ ≤ ρ/2` given by the floor at `x_i`, gives `d_{t_i}(x'_{σ i}, x_i) < A' r₀ ≤ r`
  (`kernelSlab_edist_lt_of_floor`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## (C3) The floor puts `P*` inside the ordinary cylinder -/

/-- An admissible curvature radius `ε/2` bounds `|Ric| ≤ n² |Rm| ≤ 4 n² ε⁻²` on its own
cylinder. -/
theorem floorRoute_sqrt_ricci_le {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) D) {x₀ : N} {t₀ ε : ℝ}
    (hrad : IsCurvatureRadius S x₀ t₀ (ε / 2)) {s : ℝ} (hs : s ∈ D.carrier)
    (hst : |s - t₀| ≤ (ε / 2) ^ 2) {y : N}
    (hy : riemannianEDistOf (S.base.metric t₀) x₀ y < ENNReal.ofReal (ε / 2)) :
    Real.sqrt (normSq0S (S.base.metric s) y 2 (metricRicciAt (S.base.metric s) y)) ≤
      4 * (Module.finrank ℝ E : ℝ) ^ 2 / ε ^ 2 := by
  have h := hrad.2 s hs hst y hy
  have h3 : Real.sqrt (normSq0S (S.base.metric s) y 2 (S.ricciAt s y)) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        Real.sqrt (normSq0S (S.base.metric s) y 4 (S.base.rm04 s y)) :=
    RicciFlow.Geometry.ChartCutoff.sqrt_normSq0S_ricciAt_le_curvDerivNorm S.base.metric D s y
  have he : (ε / 2)⁻¹ ^ 2 = 4 / ε ^ 2 := by
    rw [inv_pow, div_pow]
    field_simp
    norm_num
  rw [he] at h
  calc
    _ ≤ _ := h3
    _ ≤ (Module.finrank ℝ E : ℝ) ^ 2 * (4 / ε ^ 2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- Two interval transport distances with equal source times agree. -/
theorem floorRoute_distanceAtOn_congr_source {M : Type u} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) {J : Set ℝ} (k : KernelFunction M)
    (hk : IsEvolvingHeatKernelOn g J k) (hJ : OrdConnected J) (p q : M × J) {s s' : ℝ}
    (h : s = s') (hs : s ∈ J) (hsp : s ≤ p.2.1) (hsq : s ≤ q.2.1) (hs' : s' ∈ J)
    (hsp' : s' ≤ p.2.1) (hsq' : s' ≤ q.2.1) :
    distanceAtOn g k hk hJ p q hs hsp hsq = distanceAtOn g k hk hJ p q hs' hsp' hsq' := by
  subst h
  rfl

/-- **(C3) The curvature floor and `Cor_P_sub_Pvar`(b) on a row kernel slab.** There is
`A' > 1`, depending only on `n`, such that for every closed source row with a regular kernel
slab, every `ρ, r > 0` with `A' r ≤ ρ/2`, and points `x, x'` at times `T₁, T₂ = T₁` of the slab
with `r_Rm(x, T₁) ≥ ρ`: if the `W₁`-distance of their backward kernels at the slab time
`s = T₁ - r²` is `< r`, then `d_{T₁}(x', x) < A' r`.

The interval reverse comparison (Corollary 9.6(b) on the original time domain) with
`α = A = 1`, `T⁻ = 1`, `T⁺ = 0`, `K = 4 n²`; the Ricci bound on the cylinder
`P(x, T₁; A' r, -r², 0)` is `|Ric| ≤ n² |Rm| ≤ 4 n² ρ⁻² ≤ 4 n² r⁻²` from the floor. -/
theorem kernelSlab_edist_lt_of_floor [NeZero (Module.finrank ℝ E)] :
    ∃ A' : ℝ, 1 < A' ∧ ∀ (X : ClosedUnitRicciSource.{u} E) (h : X.HasRegularKernelSlab)
      (ρ r : ℝ), 0 < ρ → 0 < r → A' * r ≤ ρ / 2 →
      ∀ (T₁ T₂ s : Icc X.kernelStart X.time), (T₂ : ℝ) = T₁ → (s : ℝ) = T₁ - r ^ 2 →
      ∀ (hs₁ : s ≤ T₁) (hs₂ : s ≤ T₂) (x x' : X.data.M),
      ENNReal.ofReal ρ ≤ curvatureRadius X.data.S x T₁ →
      wassersteinOnePrimal ((X.kernelSlabFlow h).kernelProbability s T₁ hs₁ x)
        ((X.kernelSlabFlow h).kernelProbability s T₂ hs₂ x') < ENNReal.ofReal r →
      riemannianEDistOf (X.data.S.base.metric T₁) x' x < ENNReal.ofReal (A' * r) := by
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  obtain ⟨h1, hmain⟩ := transport_subset_ordinary_on_of_continuous_threshold.{uE, uE, u}
    (Module.finrank ℝ E) hn 1 1 (4 * (Module.finrank ℝ E : ℝ) ^ 2) 1 0 one_pos le_rfl
    (by positivity) zero_le_one le_rfl
  set A' := ordinaryComparisonContinuousThreshold (Module.finrank ℝ E) 1 1
    (4 * (Module.finrank ℝ E : ℝ) ^ 2) 1 0 with hA'
  refine ⟨A', h1, ?_⟩
  intro X h ρ r hρ hr hAr T₁ T₂ s hT hs hs₁ hs₂ x x' hfloor hW
  have hflow := X.isRicciFlowOn_kernelSlab h
  have hker := X.isEvolvingHeatKernelOn_kernelSlab h
  have hrA : r ≤ A' * r := le_mul_of_one_le_left hr.le h1.le
  have hrρ : r ≤ ρ / 2 := hrA.trans hAr
  -- the Riemannian form of the hypothesis
  have heq := metricFlowOfRicciFlowOn_kernel_wassersteinOne_eq ordConnected_Icc hflow hker
    h.1 subset_rfl s T₁ T₂ s.2.1 hs₁ hs₂ T₁.2.2 T₂.2.2 x x'
  have hW' := heq.symm.trans_lt hW
  set p : X.data.M × Icc X.kernelStart X.time := (x, T₁) with hp
  set q : X.data.M × Icc X.kernelStart X.time := (x', T₂) with hq
  have hsr : p.2.1 - 1 * r ^ 2 = s := by
    change (T₁ : ℝ) - 1 * r ^ 2 = s
    rw [hs]
    ring
  have hpast : p.2.1 - 1 * r ^ 2 ∈ Icc X.kernelStart X.time := by
    rw [hsr]
    exact s.2
  have hqmem : q ∈ transportNeighborhoodOn X.data.S.base.metric X.kernel hker ordConnected_Icc p
      (1 * r) (1 * r ^ 2) (0 * r ^ 2) := by
    refine ⟨hpast, by rw [hsr]; exact hs₁, by rw [hsr]; exact hs₂, ?_, ?_⟩
    · change (T₂ : ℝ) ≤ T₁ + 0 * r ^ 2
      rw [hT]
      simp
    · rw [floorRoute_distanceAtOn_congr_source X.data.S.base.metric X.kernel hker ordConnected_Icc
        p q hsr hpast _ _ s.2 hs₁ hs₂, one_mul]
      exact ENNReal.toReal_lt_of_lt_ofReal hW'
  have hrad : IsCurvatureRadius X.data.S x T₁ (ρ / 2) :=
    isCurvatureRadius_of_lt X.data.S (half_pos hρ)
      (((ENNReal.ofReal_lt_ofReal_iff hρ).2 (half_lt_self hρ)).trans_le hfloor)
  have hRic : ∀ z ∈ ordinaryNeighborhoodOn X.data.S.base.metric p (A' * r) (1 * r ^ 2)
      (0 * r ^ 2), Real.sqrt (normSq0S (X.data.S.base.metric z.2.1) z.1 2
        (metricRicciAt (X.data.S.base.metric z.2.1) z.1)) ≤
        4 * (Module.finrank ℝ E : ℝ) ^ 2 / r ^ 2 := by
    rintro ⟨z, τ⟩ ⟨hτ1, hτ2, hτ3⟩
    change (T₁ : ℝ) - 1 * r ^ 2 ≤ τ at hτ1
    change (τ : ℝ) ≤ T₁ + 0 * r ^ 2 at hτ2
    change (riemannianEDistOf (X.data.S.base.metric T₁) x z).toReal < A' * r at hτ3
    have hτD : (τ : ℝ) ∈ X.domain.carrier := X.domain.regular_subset (h.2 τ.2)
    have hr2 : r ^ 2 ≤ (ρ / 2) ^ 2 := pow_le_pow_left₀ hr.le hrρ 2
    have hst : |(τ : ℝ) - T₁| ≤ (ρ / 2) ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith
    have hy : riemannianEDistOf (X.data.S.base.metric T₁) x z < ENNReal.ofReal (ρ / 2) :=
      (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _)).mpr
        (hτ3.trans_le hAr)
    calc
      _ ≤ 4 * (Module.finrank ℝ E : ℝ) ^ 2 / ρ ^ 2 :=
        floorRoute_sqrt_ricci_le X.data.S hrad hτD hst hy
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        nlinarith
  have hsub := hmain A' le_rfl rfl hflow ordConnected_Icc X.kernel hker p r hr hpast hRic hqmem
  obtain ⟨-, -, hd⟩ := hsub
  change (riemannianEDistOf (X.data.S.base.metric T₁) x x').toReal < A' * r at hd
  have hcomm : riemannianEDistOf (X.data.S.base.metric T₁) x' x =
      riemannianEDistOf (X.data.S.base.metric T₁) x x' := by
    have e1 := metricFlowOfRicciFlowOn_edist ordConnected_Icc hflow hker T₁ x' x
    have e2 := metricFlowOfRicciFlowOn_edist ordConnected_Icc hflow hker T₁ x x'
    rw [← e1, ← e2]
    exact edist_comm _ _
  rw [hcomm]
  exact (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top _ _ _)).mpr hd

/-! ## The parent -/

/-- The kernel slab of a split static row with pole time `0` starts at or before `-4`. -/
theorem SplitStaticRows.kernelStart_le_neg_four {k : ℕ} {A : ℝ}
    {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ} {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    (hrows : SplitStaticRows k A X δ y) (htime : ∀ i, (X i).time = 0) (i : ℕ) :
    (X i).kernelStart ≤ -4 := by
  have h := hrows.kernel_start i
  simp only [splittingStart, one_pow, mul_one, htime] at h
  have hδ := hrows.tolerance_pos i
  have h4 : 4 ≤ (δ i)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ]
    linarith [hrows.tolerance_le i]
  linarith

/-- **Good row points with a common limit are close (the floor route), with no children.**
`RowSliceGoodPointsCloseStatementGen'` from the curvature floor at the points `x i`: (C1) a
common good time `τ ∈ [-a - 3θ/4, -a - θ/2]` where both row kernels are `W₁`-close to the
kernel of `p` in the ambient slice; (C2) `W₁` monotonicity down to `t_i - θ` and from the support
flow to the original flow; (C3) `Cor_P_sub_Pvar`(b) with the floor
(`kernelSlab_edist_lt_of_floor`). The floor at `x'` is not used. -/
theorem rowSliceGoodPointsCloseStatementGen'_floorRoute {n k Δ : ℕ} :
    RowSliceGoodPointsCloseStatementGen'.{u} E n k Δ := by
  intro hdim hn _ A X δ y hrows htime _ φ hφ R hR _ _ _ C _ _ _ t hage a ha hA κ hκ σ hσ ρ hρ
    x' x p _ hx hx'p hxp r hr
  let _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨A', hA'1, hB⟩ := kernelSlab_edist_lt_of_floor.{u} (E := E)
  have hA'pos : 0 < A' := one_pos.trans hA'1
  set m : ℝ := min (min (ρ / 2) r) 1 with hm
  have hmpos : 0 < m := lt_min (lt_min (half_pos hρ) hr) one_pos
  set r₀ : ℝ := m / A' with hr₀
  have hr₀pos : 0 < r₀ := div_pos hmpos hA'pos
  have hAr₀ : A' * r₀ = m := by
    rw [hr₀]
    field_simp
  have hmρ : m ≤ ρ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hmr : m ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  have hm1 : m ≤ 1 := min_le_right _ _
  have hr₀1 : r₀ ≤ 1 := by
    have : r₀ ≤ A' * r₀ := le_mul_of_one_le_left hr₀pos.le hA'1.le
    linarith
  set θ : ℝ := r₀ ^ 2 with hθ
  have hθpos : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ]
    nlinarith
  -- the row times
  have ht : Tendsto t atTop (𝓝 (-a)) := by
    have h := (tendsto_const_nhds (x := (0 : ℝ))).sub hA
    simp only [htime, zero_sub, neg_neg] at h
    exact h
  have htt : Tendsto (fun i => t (φ (κ (σ i)))) atTop (𝓝 (-a)) :=
    ht.comp (hφ.comp (hκ.comp hσ)).tendsto_atTop
  have htlow : ∀ i, -2 ≤ t i := fun i => by
    have h := (hage i).2
    rw [htime] at h
    linarith
  -- unpack the two convergences
  obtain ⟨xs, hxs, hcx⟩ := hxp
  obtain ⟨xs', hxs', hcx'⟩ := hx'p
  obtain ⟨hT, hker⟩ := (MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hcx
  obtain ⟨-, hker'⟩ := (MetricFlow.Correspondence.pointConvergesWithin_iff _ _ _ _).1 hcx'
  have hT' : Tendsto (fun i => ((xs i).time : ℝ)) atTop (𝓝 (p.time : ℝ)) := hT
  have hxt : (fun i => ((xs i).time : ℝ)) = fun i => t (φ (κ (σ i))) :=
    funext fun i => (hxs i).1
  rw [hxt] at hT'
  have hpt : (p.time : ℝ) = -a := tendsto_nhds_unique hT' htt
  -- the window of good times
  set a₁ : ℝ := -a - 3 * θ / 4 with ha₁
  set b₁ : ℝ := -a - θ / 2 with hb₁
  have hab₁ : a₁ < b₁ := by rw [ha₁, hb₁]; linarith
  have hwin : ∀ τ ∈ Icc a₁ b₁, τ ∈ R.times ∧ τ < (p.time : ℝ) := fun τ hτ => by
    rw [hpt, hR, mem_Iic]
    constructor <;> linarith [hτ.2, ha.1]
  have hwin0 : ∀ τ ∈ Icc a₁ b₁, τ ∈ Iic (0 : ℝ) := fun τ hτ => by
    rw [mem_Iic]
    linarith [hτ.2, ha.1]
  have hconv := hker a₁ b₁ fun τ hτ => ⟨(hwin τ hτ).1, (hwin τ hτ).2⟩
  have hconv' := hker' a₁ b₁ fun τ hτ => ⟨(hwin τ hτ).1, (hwin τ hτ).2⟩
  have hδ : (0 : ℝ≥0∞) < ENNReal.ofReal ((b₁ - a₁) / 2) :=
    ENNReal.ofReal_pos.2 (by linarith)
  have hε : (0 : ℝ≥0∞) < ENNReal.ofReal (r₀ / 3) := ENNReal.ofReal_pos.2 (by positivity)
  have hev := hconv.eventually_exceptional hδ hε
  have hev' := hσ.tendsto_atTop.eventually (hconv'.eventually_exceptional hδ hε)
  have hθ4 : -a - θ / 4 < -a + θ / 4 := by linarith
  have htwin : ∀ᶠ i in atTop, t (φ (κ (σ i))) ∈ Ioo (-a - θ / 4) (-a + θ / 4) :=
    htt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [hev, hev', htwin] with i ⟨E₁, hE₁, hg₁⟩ ⟨E₂, hE₂, hg₂⟩ hti
  obtain ⟨τ, hτ, hτ₁, hτ₂⟩ := MetricFlow.exists_mem_Icc_not_mem_of_volume_lt hab₁ hE₁ hE₂
  obtain ⟨hn₁, h0₁, hc₁, hw₁⟩ := hg₁ τ ⟨(hwin τ hτ).1, (hwin τ hτ).2⟩ (hwin0 τ hτ) hτ hτ₁
  obtain ⟨hn₂, h0₂, hc₂, hw₂⟩ := hg₂ τ ⟨(hwin τ hτ).1, (hwin τ hτ).2⟩ (hwin0 τ hτ) hτ hτ₂
  have key := MetricFlow.wassersteinOnePrimal_le_of_map_le
    (e := C.embedding (some (κ (σ i))) ⟨τ, hc₁.1⟩) (e' := C.embedding none ⟨τ, hc₁.2⟩) _ _ _
    (C.isometry_embedding _ _) (C.isometry_embedding _ _) hw₂ hw₁
  -- (C2) monotonicity down to `t_i - θ`, then from the support flow to the original flow
  have hY := hrows.hasRegularKernelSlab (φ (κ (σ i)))
  have hT₁ : ((xs i).time : ℝ) = t (φ (κ (σ i))) := (hxs i).1
  have hT₂ : ((xs' (σ i)).time : ℝ) = t (φ (κ (σ i))) := (hxs' (σ i)).1
  have hks := hrows.kernelStart_le_neg_four htime (φ (κ (σ i)))
  have htl := htlow (φ (κ (σ i)))
  have htu : t (φ (κ (σ i))) ≤ -1 := by
    have h := (hage (φ (κ (σ i)))).1
    rw [htime] at h
    linarith
  have hs₀mem : t (φ (κ (σ i))) - θ ∈
      Icc (X (φ (κ (σ i)))).kernelStart (X (φ (κ (σ i)))).time := by
    rw [htime]
    constructor <;> linarith
  let s₀ : Icc (X (φ (κ (σ i)))).kernelStart (X (φ (κ (σ i)))).time :=
    ⟨t (φ (κ (σ i))) - θ, hs₀mem⟩
  let τI : Icc (X (φ (κ (σ i)))).kernelStart (X (φ (κ (σ i)))).time := ⟨τ, hn₁.1⟩
  have hs₀τ : s₀ ≤ τI := show t (φ (κ (σ i))) - θ ≤ τ by linarith [hτ.1, hti.2]
  have hτT₁ : τI ≤ (xs i).time := show τ ≤ ((xs i).time : ℝ) by
    rw [hT₁]
    linarith [hτ.2, hti.1]
  have hτT₂ : τI ≤ (xs' (σ i)).time := show τ ≤ ((xs' (σ i)).time : ℝ) by
    rw [hT₂]
    linarith [hτ.2, hti.1]
  have hmono := MetricFlow.wassersteinOnePrimal_kernelProbability_mono
    ((X (φ (κ (σ i)))).kernelSlabPair hY).flow (xs' (σ i)).point (xs i).point s₀ τI hs₀τ
    hτT₂ hτT₁
  have hval := MetricFlow.ConjugateHeatFlow.wassersteinOnePrimal_kernel_val_le
    ((X (φ (κ (σ i)))).kernelSlabConjugate hY) (hs₀τ.trans hτT₂) (hs₀τ.trans hτT₁)
    (xs' (σ i)).point (xs i).point
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (r₀ / 3) < ENNReal.ofReal r₀ := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff hr₀pos).2 (by linarith)
  have hW : wassersteinOnePrimal
      (((X (φ (κ (σ i)))).kernelSlabFlow hY).kernelProbability s₀ (xs i).time
        (hs₀τ.trans hτT₁) (xs i).point.val)
      (((X (φ (κ (σ i)))).kernelSlabFlow hY).kernelProbability s₀ (xs' (σ i)).time
        (hs₀τ.trans hτT₂) (xs' (σ i)).point.val) < ENNReal.ofReal r₀ := by
    rw [wassersteinOnePrimal_comm]
    exact ((hval.trans hmono).trans key).trans_lt h2
  -- (C3) the floor at `x i`
  have hfl : ENNReal.ofReal ρ ≤ curvatureRadius (X (φ (κ (σ i)))).data.S (xs i).point.val
      ((xs i).time : ℝ) := by
    rw [hT₁, (hxs i).2]
    exact hx i
  have hAr : A' * r₀ ≤ ρ / 2 := by
    rw [hAr₀]
    exact hmρ
  have hd := hB (X (φ (κ (σ i)))) hY ρ r₀ hρ hr₀pos hAr (xs i).time (xs' (σ i)).time s₀
    (hT₂.trans hT₁.symm) (show t (φ (κ (σ i))) - θ = ((xs i).time : ℝ) - r₀ ^ 2 by rw [hT₁])
    (hs₀τ.trans hτT₁) (hs₀τ.trans hτT₂) (xs i).point.val (xs' (σ i)).point.val hfl hW
  rw [← (hxs i).2, ← (hxs' (σ i)).2, ← hT₁]
  refine hd.trans_le (ENNReal.ofReal_le_ofReal ?_)
  rw [hAr₀]
  exact hmr

end RicciFlow.Bamler.Structure
