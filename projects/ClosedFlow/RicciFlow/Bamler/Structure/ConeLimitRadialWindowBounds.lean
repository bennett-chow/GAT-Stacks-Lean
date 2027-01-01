/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitRadialWindowConvergence
import RicciFlow.Bamler.Structure.ConeLimitRowCutoff
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingCoordinateBound
import RicciFlow.Bamler.Structure.StrongSplittingCoordinateLp
import RicciFlow.Analysis.Heat.Evolving.KernelRicciEquation
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer

/-! # The two analytic window children, over the parabolic interior estimate core

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (lines 5742–5830). The children
`RadialWindowPotentialBoundsStatement` and `RadialWindowCoordinateBoundsStatement` of
`ConeLimitRadialWindowConvergence.lean` are closed here over Lane A's setting-free core
(`RicciFlow.Analysis.Heat.ParabolicInteriorChartBound`):

* `radialWindowPotentialBounds_of_core`, over `ParabolicInteriorChartBoundConjugateStatement`;
* `radialWindowCoordinateBounds_of_core`, over both core statements (the local `L²` bound
  for the coordinates needs a kernel density floor on the whole window, which comes from
  the conjugate core).

The glue, all proved here:

* the chart metric family `g_i(t_i + σ)(dΦ_i ·, dΦ_i ·)`, `Φ_i = chart i ∘ c.symm`, is
  eventually smooth with bounds for every derivative on compacta of `(-η, η) × U × ℝ⁴ × ℝ⁴`
  and uniformly elliptic, directly from `metric_converges` (bilinear rescaling of the unit
  balls) and the positive definite static limit; no Shi-type estimate is needed;
* the kernel `u_i = K(x_i, T_i; ·, ·)` solves `-∂_τ u = Δu - Ru` (`ricci_kernel_adjoint`)
  and has mass one, which bounds its `L¹` norm on every set at every time of the window;
* `u_i(t_i, Φ_i z) = (4π(T_i - t_i))^{-2} e^{-f_i(z)}` is bounded below on `closure U`
  by the `C⁰` convergence of the potentials at `σ = 0`; the uniform time derivative bound
  from the core keeps it above half that floor on a shrunken window;
* `f_i = -log u_i - 2 log(4π(T_i - t_i - σ))`: Faà di Bruno for `log` on `[c₀, C₀]`;
* the coordinates solve the heat equation inside the splitting band; Prop 12.21's moment
  bound (`even_moment_le_on_epsilon_band`) and the density floor bound their local `L²`
  norms at every time of the window.

The core's window is used only through the existential `η` of the children, so a shrunken
window costs nothing.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.ParabolicInterior RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Structure.ChartScalar
open scoped Manifold ContDiff Topology ENNReal BigOperators Nat
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Generic estimates -/

section Generic

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- `C^m` convergence on a compact set inside an open set where all maps are smooth gives an
eventual bound for the `m`-th derivatives. -/
theorem exists_eventually_norm_iteratedFDeriv_le_of_mapCP {O Q : Set P} (hO : IsOpen O)
    (hQ : IsCompact Q) (hQO : Q ⊆ O) {m : ℕ} {F : ℕ → P → ℝ} {F₀ : P → ℝ}
    (hF : ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (F k) O) (hF₀ : ContDiffOn ℝ ∞ F₀ O)
    (h : MapCPConvergenceOn Q m F F₀) :
    ∃ C : ℝ, ∀ᶠ k in atTop, ∀ x ∈ Q, ‖iteratedFDeriv ℝ m (F k) x‖ ≤ C := by
  have hc : ContinuousOn (fun x => ‖iteratedFDeriv ℝ m F₀ x‖) Q := by
    have h1 := hF₀.continuousOn_iteratedFDerivWithin (m := m) (by exact_mod_cast le_top)
      hO.uniqueDiffOn
    exact (h1.congr fun x hx => (iteratedFDerivWithin_of_isOpen m hO hx).symm).norm.mono hQO
  obtain ⟨C₀, hC₀⟩ := hQ.exists_bound_of_continuousOn hc
  obtain ⟨k0, hk0⟩ := h 1 one_pos
  refine ⟨1 + C₀, ?_⟩
  filter_upwards [hF, eventually_ge_atTop k0] with k hk hkk x hx
  have hd := hk0 k hkk m le_rfl x hx
  have hxO := hO.mem_nhds (hQO hx)
  have hsub := iteratedFDeriv_sub_apply (i := m)
    (((hk x (hQO hx)).contDiffAt hxO).of_le (by exact_mod_cast le_top))
    (((hF₀ x (hQO hx)).contDiffAt hxO).of_le (by exact_mod_cast le_top))
  have hd' : ‖iteratedFDeriv ℝ m (F k) x - iteratedFDeriv ℝ m F₀ x‖ ≤ 1 := by
    rw [← hsub]
    exact hd
  have h0 := hC₀ x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h0
  calc ‖iteratedFDeriv ℝ m (F k) x‖
      = ‖(iteratedFDeriv ℝ m (F k) x - iteratedFDeriv ℝ m F₀ x) + iteratedFDeriv ℝ m F₀ x‖ := by
        rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hd' h0)

/-- Precomposition with a continuous linear map of norm at most one does not increase the
iterated derivatives. -/
theorem norm_iteratedFDeriv_comp_clm_le {W : Set V} (hW : IsOpen W) {f : V → ℝ}
    (hf : ContDiffOn ℝ ∞ f W) (Λ : P →L[ℝ] V) (hΛ : ‖Λ‖ ≤ 1) {x : P} (hx : Λ x ∈ W)
    (m : ℕ) : ‖iteratedFDeriv ℝ m (fun y => f (Λ y)) x‖ ≤ ‖iteratedFDeriv ℝ m f (Λ x)‖ := by
  have hpre : IsOpen (Λ ⁻¹' W) := hW.preimage Λ.continuous
  have h1 := Λ.iteratedFDerivWithin_comp_right hf hW.uniqueDiffOn hpre.uniqueDiffOn hx
    (i := m) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen m hpre hx, iteratedFDerivWithin_of_isOpen m hW hx] at h1
  change ‖iteratedFDeriv ℝ m (f ∘ Λ) x‖ ≤ _
  rw [h1]
  calc _ ≤ ‖iteratedFDeriv ℝ m f (Λ x)‖ * ∏ _ : Fin m, ‖Λ‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ m f (Λ x)‖ * 1 := by
        gcongr
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_one₀ (norm_nonneg _) hΛ
    _ = _ := mul_one _

/-- Differences of eventually smooth bounded sequences on an open set. -/
theorem EventuallySmoothBoundedOn.sub {W : Set P} (hW : IsOpen W) {F G : ℕ → P → ℝ}
    (hF : EventuallySmoothBoundedOn W F) (hG : EventuallySmoothBoundedOn W G) :
    EventuallySmoothBoundedOn W (fun n x => F n x - G n x) := by
  refine ⟨?_, fun Q hQ hQW m => ?_⟩
  · filter_upwards [hF.1, hG.1] with n h1 h2
    exact h1.sub h2
  · obtain ⟨C₁, h₁⟩ := hF.2 Q hQ hQW m
    obtain ⟨C₂, h₂⟩ := hG.2 Q hQ hQW m
    refine ⟨C₁ + C₂, ?_⟩
    filter_upwards [hF.1, hG.1, h₁, h₂] with n hf hg b1 b2 x hx
    have hxW := hW.mem_nhds (hQW hx)
    have hsub := iteratedFDeriv_sub_apply (i := m)
      (((hf x (hQW hx)).contDiffAt hxW).of_le (by exact_mod_cast le_top))
      (((hg x (hQW hx)).contDiffAt hxW).of_le (by exact_mod_cast le_top))
    change ‖iteratedFDeriv ℝ m (F n - G n) x‖ ≤ _
    rw [hsub]
    exact (norm_sub_le _ _).trans (add_le_add (b1 x hx) (b2 x hx))

/-- **Logarithms.** If a sequence is eventually smooth and bounded on an open set, and
eventually bounded below there by a positive constant, so is minus its logarithm
(Faà di Bruno). -/
theorem EventuallySmoothBoundedOn.neg_log {W : Set P} (hW : IsOpen W) {F : ℕ → P → ℝ}
    (hF : EventuallySmoothBoundedOn W F) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlow : ∀ᶠ n in atTop, ∀ x ∈ W, c₀ ≤ F n x) :
    EventuallySmoothBoundedOn W (fun n x => -Real.log (F n x)) := by
  refine ⟨?_, fun Q hQ hQW m => ?_⟩
  · filter_upwards [hF.1, hlow] with n hn hl
    exact (hn.log fun x hx => (hc₀.trans_le (hl x hx)).ne').neg
  · choose B hB using fun j : ℕ => hF.2 Q hQ hQW j
    have hs : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
    have hlog : ContDiffOn ℝ ∞ Real.log (Ioi 0) :=
      Real.contDiffOn_log.mono fun r hr => ne_of_gt hr
    have hlogc (j : ℕ) : ∃ Cl : ℝ, ∀ r ∈ Icc c₀ (max (B 0) c₀),
        ‖iteratedFDeriv ℝ j Real.log r‖ ≤ Cl := by
      have h1 := (hlog.continuousOn_iteratedFDerivWithin (m := j) (by exact_mod_cast le_top)
        hs.uniqueDiffOn).congr fun r hr => (iteratedFDerivWithin_of_isOpen j hs hr).symm
      obtain ⟨Cl, hCl⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (h1.norm.mono fun r hr => hc₀.trans_le hr.1)
      refine ⟨Cl, fun r hr => ?_⟩
      have h := hCl r hr
      rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
    choose Cl hCl using hlogc
    let Cm : ℝ := ∑ j ∈ Finset.range (m + 1), |Cl j|
    let D : ℝ := 1 + ∑ j ∈ Finset.range (m + 1), |B j|
    have hD1 : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => abs_nonneg _)
    have hall : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (m + 1), ∀ x ∈ Q,
        ‖iteratedFDeriv ℝ j (F n) x‖ ≤ B j :=
      (eventually_all_finset _).mpr fun j _ => hB j
    refine ⟨(m ! : ℝ) * Cm * D ^ m, ?_⟩
    filter_upwards [hF.1, hlow, hall, hB 0] with n hn hl hb h0 x hx
    have hxW := hQW hx
    have hFx : c₀ ≤ F n x := hl x hxW
    have hFx' : F n x ≤ max (B 0) c₀ := by
      have h := h0 x hx
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
      exact (le_abs_self _).trans (h.trans (le_max_left _ _))
    have hmaps : MapsTo (F n) W (Ioi (c₀ / 2)) := fun z hz =>
      (half_lt_self hc₀).trans_le (hl z hz)
    have hs2 : IsOpen (Ioi (c₀ / 2)) := isOpen_Ioi
    have hlog2 : ContDiffOn ℝ ∞ Real.log (Ioi (c₀ / 2)) :=
      hlog.mono fun r hr => (half_pos hc₀).trans hr
    have hmem : F n x ∈ Ioi (c₀ / 2) := hmaps hxW
    have hFdB := norm_iteratedFDerivWithin_comp_le (n := m) hlog2 hn
      (by exact_mod_cast le_top) hs2.uniqueDiffOn hW.uniqueDiffOn hmaps hxW (C := Cm) (D := D)
      (fun i hi => by
        rw [iteratedFDerivWithin_of_isOpen i hs2 hmem]
        refine (hCl i (F n x) ⟨hFx, hFx'⟩).trans ((le_abs_self _).trans ?_)
        exact Finset.single_le_sum (f := fun j => |Cl j|) (fun j _ => abs_nonneg _)
          (Finset.mem_range.mpr (by omega)))
      (fun i hi1 hi => by
        rw [iteratedFDerivWithin_of_isOpen i hW hxW]
        refine (hb i (Finset.mem_range.mpr (by omega)) x hx).trans ?_
        refine (le_abs_self _).trans ?_
        refine le_trans ?_ (le_self_pow₀ hD1 (by omega))
        refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
        exact Finset.single_le_sum (f := fun j => |B j|) (fun j _ => abs_nonneg _)
          (Finset.mem_range.mpr (by omega)))
    rw [iteratedFDerivWithin_of_isOpen m hW hxW] at hFdB
    change ‖iteratedFDeriv ℝ m (-(Real.log ∘ F n)) x‖ ≤ _
    rw [iteratedFDeriv_neg_apply, norm_neg]
    exact hFdB

/-- A function of the time variable only, `(σ, z) ↦ H(a_n - σ)`, with `a_n ∈ [1, 2]` and
`H` smooth on `(0, ∞)`, is smooth and uniformly bounded in every `C^m` on a window of
half-width at most `1/2`. -/
theorem eventuallySmoothBoundedOn_time_comp {U : Set V} {H : ℝ → ℝ}
    (hH : ContDiffOn ℝ ∞ H (Ioi 0)) {a : ℕ → ℝ} (ha : ∀ n, a n ∈ Icc (1 : ℝ) 2) {η : ℝ}
    (hη : η ≤ 1 / 2) :
    EventuallySmoothBoundedOn (Ioo (-η) η ×ˢ U) (fun n p => H (a n - p.1)) := by
  have hpos (n : ℕ) (p : ℝ × V) (hp : p ∈ Ioo (-η) η ×ˢ U) :
      a n - p.1 ∈ Icc (1 / 2 : ℝ) (5 / 2) := by
    have := ha n
    constructor <;> linarith [hp.1.1, hp.1.2, this.1, this.2]
  refine ⟨Eventually.of_forall fun n => ?_, fun Q _ hQW m => ?_⟩
  · exact hH.comp (contDiff_const.sub contDiff_fst).contDiffOn fun p hp =>
      mem_Ioi.mpr (by linarith [(hpos n p hp).1])
  · have hs : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
    have hc : ContinuousOn (iteratedDeriv m H) (Icc (1 / 2) (5 / 2)) := by
      have h1 := (hH.continuousOn_iteratedDerivWithin (m := m) (by exact_mod_cast le_top)
        hs.uniqueDiffOn).congr fun r hr => (iteratedDerivWithin_of_isOpen hs hr).symm
      exact h1.mono fun r hr => lt_of_lt_of_le (by norm_num) hr.1
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine ⟨C, Eventually.of_forall fun n p hp => ?_⟩
    have hpW := hQW hp
    have hG : ContDiffOn ℝ ∞ (fun r => H (a n - r)) (Iio (a n)) :=
      hH.comp (contDiff_const.sub contDiff_id).contDiffOn fun r hr => mem_Ioi.mpr (sub_pos.mpr hr)
    have hpa : (ContinuousLinearMap.fst ℝ ℝ V) p ∈ Iio (a n) := by
      change p.1 < a n
      linarith [(hpos n p hpW).1]
    have h1 := norm_iteratedFDeriv_comp_clm_le isOpen_Iio hG (ContinuousLinearMap.fst ℝ ℝ V)
      (ContinuousLinearMap.norm_fst_le ℝ ℝ V) hpa m
    refine h1.trans ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_comp_const_sub, norm_smul,
      norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact hC _ (hpos n p hpW)

/-- **Lower bounds propagate in time.** If a sequence is eventually smooth with bounded first
derivatives on `(-η₁, η₁) × U₁`, and eventually at least `c₁ > 0` on `{0} × K`, `K ⊆ U₁`
compact, then on a shrunken window it is eventually at least `c₁ / 2` on `[-η, η] × K`. -/
theorem exists_eventually_half_le_of_slice {U₁ : Set V} (hU₁ : IsOpen U₁) {η₁ : ℝ}
    (hη₁ : 0 < η₁) {F : ℕ → ℝ × V → ℝ} (hF : EventuallySmoothBoundedOn (Ioo (-η₁) η₁ ×ˢ U₁) F)
    {K : Set V} (hK : IsCompact K) (hKU : K ⊆ U₁) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (h0 : ∀ᶠ n in atTop, ∀ z ∈ K, c₁ ≤ F n (0, z)) :
    ∃ η : ℝ, 0 < η ∧ η < η₁ ∧
      ∀ᶠ n in atTop, ∀ σ ∈ Icc (-η) η, ∀ z ∈ K, c₁ / 2 ≤ F n (σ, z) := by
  have hW : IsOpen (Ioo (-η₁) η₁ ×ˢ U₁) := isOpen_Ioo.prod hU₁
  let Q : Set (ℝ × V) := Icc (-(η₁ / 2)) (η₁ / 2) ×ˢ K
  have hQ : IsCompact Q := isCompact_Icc.prod hK
  have hQW : Q ⊆ Ioo (-η₁) η₁ ×ˢ U₁ := prod_mono
    (Icc_subset_Ioo (by linarith) (by linarith)) hKU
  obtain ⟨C, hC⟩ := hF.2 Q hQ hQW 1
  let C' : ℝ := |C| + 1
  have hC' : 0 < C' := by positivity
  let η : ℝ := min (η₁ / 2) (c₁ / (2 * C'))
  have hη : 0 < η := lt_min (half_pos hη₁) (by positivity)
  refine ⟨η, hη, (min_le_left _ _).trans_lt (half_lt_self hη₁), ?_⟩
  filter_upwards [hF.1, hC, h0] with n hn hb hz σ hσ z hzK
  have hη1 : η ≤ η₁ / 2 := min_le_left _ _
  have hη2 : η ≤ c₁ / (2 * C') := min_le_right _ _
  let S : Set (ℝ × V) := Icc (-(η₁ / 2)) (η₁ / 2) ×ˢ ({z} : Set V)
  have hconv : Convex ℝ S := (convex_Icc _ _).prod (convex_singleton z)
  have hSQ : S ⊆ Q := prod_mono subset_rfl (singleton_subset_iff.mpr hzK)
  have hdiff : ∀ x ∈ S, DifferentiableAt ℝ (F n) x := fun x hx =>
    ((hn x (hQW (hSQ hx))).contDiffAt (hW.mem_nhds (hQW (hSQ hx)))).differentiableAt
      (by simp)
  have hbd : ∀ x ∈ S, ‖fderiv ℝ (F n) x‖ ≤ C' := fun x hx => by
    rw [← norm_iteratedFDeriv_one]
    exact (hb x (hSQ hx)).trans ((le_abs_self C).trans (by linarith))
  have hσ' : σ ∈ Icc (-(η₁ / 2)) (η₁ / 2) := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have h0' : (0 : ℝ) ∈ Icc (-(η₁ / 2)) (η₁ / 2) := ⟨by linarith, by linarith⟩
  have hmv := hconv.norm_image_sub_le_of_norm_fderiv_le hdiff hbd
    (show ((0 : ℝ), z) ∈ S from ⟨h0', rfl⟩) (show (σ, z) ∈ S from ⟨hσ', rfl⟩)
  have hnorm : ‖(σ, z) - ((0 : ℝ), z)‖ = |σ| := by
    rw [Prod.mk_sub_mk, sub_zero, sub_self, Prod.norm_def, norm_zero, Real.norm_eq_abs,
      max_eq_left (abs_nonneg σ)]
  rw [hnorm, Real.norm_eq_abs] at hmv
  have hσa : |σ| ≤ c₁ / (2 * C') := (abs_le.mpr ⟨by linarith [hσ.1], hσ.2⟩).trans hη2
  have hCσ : C' * |σ| ≤ c₁ / 2 := by
    calc C' * |σ| ≤ C' * (c₁ / (2 * C')) := by gcongr
      _ = c₁ / 2 := by field_simp
  have h1 := hz z hzK
  have h2 := neg_abs_le (F n (σ, z) - F n (0, z))
  linarith

end Generic

/-! ## The setting -/

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] in
/-- The chart metric family is bilinear in the two vector slots. -/
theorem chartMetricFamily_smul {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (s : ℝ)
    (Φ : EuclideanSpace ℝ (Fin 4) → M) (σ : ℝ) (z v w : EuclideanSpace ℝ (Fin 4)) (a b : ℝ) :
    chartMetricFamily g s Φ (σ, z, a • v, b • w) =
      a * b * chartMetricFamily g s Φ (σ, z, v, w) := by
  have hD (r : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
      mfderiv (𝓡 4) 𝓘(ℝ, E) Φ z (r • x) = r • mfderiv (𝓡 4) 𝓘(ℝ, E) Φ z x :=
    (mfderiv (𝓡 4) 𝓘(ℝ, E) Φ z).map_smul r x
  simp only [chartMetricFamily]
  rw [hD, hD]
  simp [map_smul]
  ring

/-- The pulled back kernel density `u_i(t_i + σ, Φ_i z) = K(x_i, T_i; Φ_i z, t_i + σ)`. -/
def radialWindowKernelSeq {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} (L : SplitStaticLimit k X y t)
    (c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin 4))) (i : ℕ)
    (p : ℝ × EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (X (L.subsequence i)).kernel (X (L.subsequence i)).data.basepoint (X (L.subsequence i)).time
    (L.chart i (c.symm p.2)) (t (L.subsequence i) + p.1)

section Rows

variable {k : ℕ} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- Time bookkeeping on a row: the kernel slab starts four units before the pole, and the
splitting band ends at least a quarter before it. -/
theorem SplitStaticRows.time_bounds (hrows : SplitStaticRows k A X δ y)
    (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (n : ℕ) :
    (X n).kernelStart ≤ (X n).time - 4 ∧ splittingStart (X n).time (δ n) 1 ≤ (X n).time - 4 ∧
      (X n).time - 1 / 4 ≤ splittingEnd (X n).time (δ n) 1 ∧
      1 ≤ (X n).time - t n ∧ (X n).time - t n ≤ 2 := by
  have hks := hrows.kernel_start n
  have hδ := hrows.tolerance_pos n
  have hle := hrows.tolerance_le n
  have hinv : (4 : ℝ) ≤ (δ n)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ]
    linarith
  simp only [splittingStart, splittingEnd, one_pow, mul_one] at hks ⊢
  exact ⟨by linarith, by linarith, by linarith, (hage n).1, (hage n).2⟩

/-- The kernel density solves the conjugate heat equation `-∂_τ u = Δu - Ru` on every window
of half-width at most `1/2` around the slice. -/
theorem SplitStaticRows.kernel_conjugate_window (hrows : SplitStaticRows k A X δ y)
    (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (n : ℕ) {η : ℝ} (hη : η ≤ 1 / 2) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry fun τ x => (X n).kernel (X n).data.basepoint (X n).time x τ)
        (Ioo (t n - η) (t n + η) ×ˢ univ) ∧
      ∀ σ ∈ Ioo (t n - η) (t n + η), ∀ x,
        HasDerivAt (fun τ => (X n).kernel (X n).data.basepoint (X n).time x τ)
          (-sliceLaplacian (X n).data.S.base.metric σ
              (fun z => (X n).kernel (X n).data.basepoint (X n).time z σ) x +
            metricScalarAt ((X n).data.S.base.metric σ) x *
              (X n).kernel (X n).data.basepoint (X n).time x σ) σ := by
  obtain ⟨h1, -, -, h4, h5⟩ := hrows.time_bounds hage n
  have hK := (X n).isKernel
  refine ⟨?_, fun σ hσ x => ?_⟩
  · exact (hK.smooth.contMDiffOn_fixed_pole le_rfl (X n).data.basepoint).mono
      (prod_mono (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) subset_rfl)
  · have hreg := hrows.regular n
    have hab : (X n).kernelStart < (X n).time := by linarith
    have hg : MetricFamilyLocallySmoothOn (X n).data.S.base.metric (X n).kernelStart
        (X n).time := (X n).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
    have hσa : (X n).kernelStart < σ := by linarith [hσ.1]
    have hσb : σ < (X n).time := by linarith [hσ.2]
    have h := ricci_kernel_adjoint (X n).data.S (X n).data.isSolution hab
      (hreg.trans (X n).domain.regular_subset) (Ioo_subset_Icc_self.trans hreg) hg hK
      ⟨hab, le_rfl⟩ ⟨hσa.le, hσb⟩ (X n).data.basepoint x
    exact h.hasDerivAt (Icc_mem_nhds hσa hσb)

/-- The kernel density has `L¹` norm at most one on every set, at every earlier time. -/
theorem kernel_setLIntegral_abs_le (X : ClosedUnitRicciSource.{u} E) {τ : ℝ}
    (hτ : τ ∈ Ico X.kernelStart X.time) (S : Set X.data.M) :
    ∫⁻ x in S, ENNReal.ofReal |X.kernel X.data.basepoint X.time x τ|
      ∂sliceVolume X.data.S.base.metric τ ≤ ENNReal.ofReal 1 := by
  have hK := X.isKernel
  have hpos (x : X.data.M) : 0 < X.kernel X.data.basepoint X.time x τ :=
    hK.positive τ X.time hτ.1 hτ.2 le_rfl X.data.basepoint x
  have hint : Integrable (fun x => X.kernel X.data.basepoint X.time x τ)
      (sliceVolume X.data.S.base.metric τ) := by
    simpa using hK.integrableEarlier τ X.time hτ.1 hτ.2 le_rfl X.data.basepoint (fun _ => 1)
      continuous_const
  calc ∫⁻ x in S, ENNReal.ofReal |X.kernel X.data.basepoint X.time x τ|
        ∂sliceVolume X.data.S.base.metric τ
      ≤ ∫⁻ x, ENNReal.ofReal |X.kernel X.data.basepoint X.time x τ|
        ∂sliceVolume X.data.S.base.metric τ := setLIntegral_le_lintegral _ _
    _ = ∫⁻ x, ENNReal.ofReal (X.kernel X.data.basepoint X.time x τ)
        ∂sliceVolume X.data.S.base.metric τ :=
        lintegral_congr fun x => by rw [abs_of_pos (hpos x)]
    _ = ENNReal.ofReal (∫ x, X.kernel X.data.basepoint X.time x τ
        ∂sliceVolume X.data.S.base.metric τ) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun x => (hpos x).le)).symm
    _ = ENNReal.ofReal 1 := by rw [hK.mass τ X.time hτ.1 hτ.2 le_rfl X.data.basepoint]

/-- The splitting coordinates solve the heat equation on every window of half-width at most
`1/2` around the slice. -/
theorem SplitStaticRows.coordinate_heat_window (hrows : SplitStaticRows k A X δ y)
    (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (n : ℕ) (a : Fin k) {η : ℝ}
    (hη : η ≤ 1 / 2) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y n a))
        (Ioo (t n - η) (t n + η) ×ˢ univ) ∧
      ∀ σ ∈ Ioo (t n - η) (t n + η), ∀ x,
        HasDerivAt (fun τ => y n a τ x)
          (sliceLaplacian (X n).data.S.base.metric σ (y n a σ) x) σ := by
  obtain ⟨-, h2, h3, h4, h5⟩ := hrows.time_bounds hage n
  have hsub : Ioo (t n - η) (t n + η) ⊆
      Ioo (splittingStart (X n).time (δ n) 1) (splittingEnd (X n).time (δ n) 1) :=
    fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨((hrows.split n).smooth a).mono (prod_mono
    (hsub.trans Ioo_subset_Icc_self) subset_rfl), fun σ hσ x => ?_⟩
  have hσb := hsub hσ
  exact ((hrows.split n).heat a σ (Ioo_subset_Icc_self hσb) x).hasDerivAt
    (Icc_mem_nhds hσb.1 hσb.2)

/-- **Local `L²` bound for the coordinates**, from Prop 12.21's second moment and a kernel
density floor on the set. -/
theorem SplitStaticRows.setLIntegral_sq_le (hrows : SplitStaticRows k A X δ y)
    (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (n : ℕ) (a : Fin k)
    (hδn : δ n ≤ 1 / 18) {τ : ℝ} (hτ : τ ∈ Icc ((X n).time - 3) ((X n).time - 1 / 3))
    {S : Set (X n).data.M} (hS : MeasurableSet S) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hKS : ∀ x ∈ S, c₀ ≤ (X n).kernel (X n).data.basepoint (X n).time x τ) :
    ∫⁻ x in S, ENNReal.ofReal (y n a τ x ^ 2) ∂sliceVolume (X n).data.S.base.metric τ ≤
      ENNReal.ofReal (c₀⁻¹ * 12) := by
  obtain ⟨h1, h2, h3, -, -⟩ := hrows.time_bounds hage n
  set g := (X n).data.S.base.metric
  set K := (X n).kernel
  set T := (X n).time
  set p := (X n).data.basepoint
  have hτT : τ < T := by linarith [hτ.2]
  have hreg := hrows.regular n
  have hks := hrows.kernel_start n
  have hδ := hrows.tolerance_pos n
  have hτb : τ ∈ Icc (splittingStart T (δ n) 1) (splittingEnd T (δ n) 1) :=
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  set ν := conjugateKernelMeasure g K T p τ with hν
  set vol := sliceVolume g τ with hvol
  have hle : vol.restrict S ≤ ENNReal.ofReal c₀⁻¹ • ν := by
    rw [Measure.le_iff]
    intro B hB
    rw [Measure.restrict_apply hB, Measure.smul_apply, smul_eq_mul]
    have h1 : ENNReal.ofReal c₀ * vol (B ∩ S) ≤ ν (B ∩ S) := by
      rw [hν, conjugateKernelMeasure_of_lt _ _ hτT _, withDensity_apply _ (hB.inter hS)]
      calc ENNReal.ofReal c₀ * vol (B ∩ S) = ∫⁻ _ in B ∩ S, ENNReal.ofReal c₀ ∂vol := by
            rw [setLIntegral_const, mul_comm]
        _ ≤ _ := setLIntegral_mono' (hB.inter hS) fun x hx =>
            ENNReal.ofReal_le_ofReal (hKS x hx.2)
    calc vol (B ∩ S) = ENNReal.ofReal c₀⁻¹ * (ENNReal.ofReal c₀ * vol (B ∩ S)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc₀.le),
            inv_mul_cancel₀ hc₀.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal c₀⁻¹ * ν (B ∩ S) := by gcongr
      _ ≤ ENNReal.ofReal c₀⁻¹ * ν B := by gcongr; exact inter_subset_left
  have hpr : IsProbabilityMeasure ν :=
    (X n).isKernel.isProbabilityMeasure_conjugate (by linarith [hτ.1]) hτT.le le_rfl p
  have hu : Continuous (y n a τ) :=
    (splitting_component_contMDiff ((hrows.split n).smooth a) hτb).continuous
  have hint : Integrable (fun x => y n a τ x ^ 2) ν :=
    integrableOn_univ.mp ((hu.pow 2).continuousOn.integrableOn_compact isCompact_univ)
  have hg : MetricFamilyLocallySmoothOn g (X n).kernelStart T :=
    (X n).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hflow : Ioo (splittingStart T (δ n) 1) T ⊆ (X n).domain.regular :=
    fun s hs => hreg ⟨hks.trans hs.1.le, hs.2.le⟩
  have hcarrier : Icc (splittingStart T (δ n) 1) (splittingEnd T (δ n) 1) ⊆
      (X n).domain.carrier := fun s hs => (X n).domain.regular_subset
        (hreg ⟨hks.trans hs.1, hs.2.trans (by
          simp only [splittingEnd, one_pow, mul_one]; linarith)⟩)
  have hτe : τ ∈ Icc (splittingStart T (1 / 3) 1) (splittingEnd T (1 / 3) 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one]
    constructor <;> norm_num <;> linarith [hτ.1, hτ.2]
  have hmom := (hrows.split n).even_moment_le_on_epsilon_band (m := 1)
    (X n).data.isSolution (X n).isKernel hg hks le_rfl hflow hcarrier hδ
    ⟨by norm_num, by norm_num⟩ (by norm_num; linarith) one_pos hτe le_rfl
    (by norm_num) a
  norm_num at hmom
  have hbound : (∫ x, y n a τ x ^ 2 ∂ν) ≤ 12 := by
    refine hmom.trans ?_
    have := hrows.tolerance_le n
    nlinarith [hτ.1]
  calc ∫⁻ x in S, ENNReal.ofReal (y n a τ x ^ 2) ∂vol
      ≤ ∫⁻ x, ENNReal.ofReal (y n a τ x ^ 2) ∂(ENNReal.ofReal c₀⁻¹ • ν) :=
        lintegral_mono' hle le_rfl
    _ = ENNReal.ofReal c₀⁻¹ * ∫⁻ x, ENNReal.ofReal (y n a τ x ^ 2) ∂ν :=
        lintegral_smul_measure _ _
    _ = ENNReal.ofReal c₀⁻¹ * ENNReal.ofReal (∫ x, y n a τ x ^ 2 ∂ν) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun x => sq_nonneg _)]
    _ ≤ ENNReal.ofReal c₀⁻¹ * ENNReal.ofReal 12 := by gcongr
    _ = _ := (ENNReal.ofReal_mul (inv_nonneg.mpr hc₀.le)).symm

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- **The chart metric hypotheses of the core, directly from the static limit.** On a
window inside the one of `metric_converges` (and of half-width at most `1/2`), the chart
metric family of `Φ_i = chart i ∘ c.symm` is eventually smooth on `(-η, η) × U × ℝ⁴ × ℝ⁴`
with eventual bounds for every derivative on compacta (rescaling the vector slots into the
unit balls of `metric_converges`), and eventually uniformly elliptic on compacta of
`(-η, η) × U` (the static limit is positive definite). -/
theorem SplitStaticLimit.chartMetric_window (hrows : SplitStaticRows k A X δ y)
    (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (L : SplitStaticLimit k X y t)
    {c : OpenPartialHomeomorph L.Limit E4} (hc : c ∈ atlas E4 L.Limit) {U : Set E4}
    (hUo : IsOpen U) (hUc : IsCompact (closure U)) (hUt : closure U ⊆ c.target) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 2 ∧ ∀ η : ℝ, 0 < η → η ≤ η₀ →
      EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ (U ×ˢ univ))
        (fun i => chartMetricFamily (X (L.subsequence i)).data.S.base.metric
          (t (L.subsequence i)) (L.chart i ∘ c.symm)) ∧
      ∀ Q, IsCompact Q → Q ⊆ Ioo (-η) η ×ˢ U → ∃ lam : ℝ, 0 < lam ∧ ∀ᶠ i in atTop,
        ∀ p ∈ Q, ∀ v, lam * ‖v‖ ^ 2 ≤ chartMetricFamily
          (X (L.subsequence i)).data.S.base.metric (t (L.subsequence i))
          (L.chart i ∘ c.symm) (p.1, p.2, v, v) := by
  obtain ⟨η₁, hη₁, hconv⟩ := L.metric_converges c hc (closure U) hUt hUc
  refine ⟨min η₁ (1 / 2), lt_min hη₁ (by norm_num), min_le_right _ _, fun η hη hηle => ?_⟩
  have hηη₁ : η ≤ η₁ := hηle.trans (min_le_left _ _)
  have hη2 : η ≤ 1 / 2 := hηle.trans (min_le_right _ _)
  let F : ℕ → ℝ × E4 × E4 × E4 → ℝ := fun i =>
    chartMetricFamily (X (L.subsequence i)).data.S.base.metric (t (L.subsequence i))
      (L.chart i ∘ c.symm)
  let F₀ := limitMetricCoord L.metric c
  let S : Set (ℝ × E4 × E4 × E4) :=
    Icc (-η₁) η₁ ×ˢ (closure U ×ˢ (closedBall 0 1 ×ˢ closedBall 0 1))
  have hconv' : ∀ p : ℕ, MapCPConvergenceOn S p F F₀ := hconv
  let O : Set (ℝ × E4 × E4 × E4) := Ioo (-η) η ×ˢ (U ×ˢ univ)
  have hO : IsOpen O := isOpen_Ioo.prod (hUo.prod isOpen_univ)
  have hcs : ContMDiffOn (𝓡 4) (𝓡 4) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hFs : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (F i) O := by
    filter_upwards [L.eventually_chart_comp_symm (E := E) hc hUc hUt] with i hi
    have hψ := hi.2.2.2 U subset_closure hUo
    let n := L.subsequence i
    have hJ := contDiffOn_joint_pullbackMetricCoefficients
      (X n).data.isSolution.smoothMetric isOpen_Ioo (hrows.Ioo_subset_regular hage n) hUo hψ
    have hmap : ContDiffOn ℝ ∞ (fun q : ℝ × E4 × E4 × E4 => (t n + q.1, q.2.1)) O :=
      ((contDiff_const.add contDiff_fst).prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
    have hm2 : MapsTo (fun q : ℝ × E4 × E4 × E4 => (t n + q.1, q.2.1)) O
        (Ioo (t n - 1) (t n + 1) ×ˢ U) := fun q hq =>
      ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hq.2.1⟩
    have h1 := (hJ.comp hmap hm2).clm_apply
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := O))
    have h2 := h1.clm_apply
      ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := O))
    exact h2.congr fun q _ => rfl
  have hF₀ : ContDiffOn ℝ ∞ F₀ O := by
    have hB₀ := DifferentialGeometry.Geometry.contDiffOn_pullback_metric_coefficients
      L.metric c.open_target hcs
    have hmap : ContDiffOn ℝ ∞ (fun q : ℝ × E4 × E4 × E4 => q.2.1) O :=
      (contDiff_fst.comp contDiff_snd).contDiffOn
    have h1 := (hB₀.comp hmap fun q hq => hUt (subset_closure hq.2.1)).clm_apply
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := O))
    have h2 := h1.clm_apply
      ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn (s := O))
    exact h2.congr fun q _ => rfl
  refine ⟨⟨hFs, fun Q hQ hQO m => ?_⟩, fun Q hQ hQO => ?_⟩
  · -- derivative bounds: rescale the vector slots into the unit balls
    obtain ⟨Cq, hCq⟩ := hQ.exists_bound_of_continuousOn continuous_norm.continuousOn
    let R : ℝ := |Cq| + 1
    have hR1 : 1 ≤ R := le_add_of_nonneg_left (abs_nonneg _)
    have hR : 0 < R := zero_lt_one.trans_le hR1
    let Λ : (ℝ × E4 × E4 × E4) →L[ℝ] (ℝ × E4 × E4 × E4) :=
      (ContinuousLinearMap.fst ℝ ℝ (E4 × E4 × E4)).prod
        (((ContinuousLinearMap.fst ℝ E4 (E4 × E4)).comp
            (ContinuousLinearMap.snd ℝ ℝ (E4 × E4 × E4))).prod
          (R⁻¹ • ((ContinuousLinearMap.snd ℝ E4 (E4 × E4)).comp
            (ContinuousLinearMap.snd ℝ ℝ (E4 × E4 × E4)))))
    have hΛq (q : ℝ × E4 × E4 × E4) : Λ q = (q.1, q.2.1, R⁻¹ • q.2.2) := rfl
    have hRinv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR1
    have hΛ : ‖Λ‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => ?_
      rw [hΛq, one_mul]
      refine norm_prod_le_iff.mpr ⟨norm_fst_le q, norm_prod_le_iff.mpr
        ⟨(norm_fst_le q.2).trans (norm_snd_le q), ?_⟩⟩
      change ‖R⁻¹ • q.2.2‖ ≤ ‖q‖
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR]
      exact (mul_le_of_le_one_left (norm_nonneg _) hRinv).trans
        ((norm_snd_le q.2).trans (norm_snd_le q))
    have hRR : R * R * (R⁻¹ * R⁻¹) = 1 := by field_simp
    have hhom (i : ℕ) : F i = fun q => (R * R) • F i (Λ q) := by
      funext q
      obtain ⟨σ, z, v, w⟩ := q
      change chartMetricFamily _ _ _ (σ, z, v, w) =
        (R * R) * chartMetricFamily _ _ _ (σ, z, R⁻¹ • v, R⁻¹ • w)
      rw [chartMetricFamily_smul, ← mul_assoc, hRR, one_mul]
    have hΛO : ∀ q ∈ O, Λ q ∈ O := fun q hq => ⟨hq.1, hq.2.1, mem_univ _⟩
    have hQ' : IsCompact (Λ '' Q) := hQ.image Λ.continuous
    have hQ'O : Λ '' Q ⊆ O := by
      rintro _ ⟨q, hq, rfl⟩
      exact hΛO q (hQO hq)
    have hQ'S : Λ '' Q ⊆ S := by
      rintro _ ⟨q, hq, rfl⟩
      have hqO := hQO hq
      have hqR : ‖q‖ ≤ R := by
        have h := hCq q hq
        rw [norm_norm] at h
        exact h.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
      have hv : ‖R⁻¹ • q.2.2.1‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR, inv_mul_le_iff₀ hR, mul_one]
        exact (norm_fst_le q.2.2).trans ((norm_snd_le q.2).trans ((norm_snd_le q).trans hqR))
      have hw : ‖R⁻¹ • q.2.2.2‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hR, inv_mul_le_iff₀ hR, mul_one]
        exact (norm_snd_le q.2.2).trans ((norm_snd_le q.2).trans ((norm_snd_le q).trans hqR))
      rw [hΛq]
      exact ⟨⟨by linarith [hqO.1.1], by linarith [hqO.1.2]⟩, subset_closure hqO.2.1,
        mem_closedBall_zero_iff.mpr hv, mem_closedBall_zero_iff.mpr hw⟩
    obtain ⟨C, hC⟩ := exists_eventually_norm_iteratedFDeriv_le_of_mapCP hO hQ' hQ'O hFs hF₀
      ((hconv' m).mono_set hQ'S)
    refine ⟨R * R * C, ?_⟩
    filter_upwards [hFs, hC] with i hi hiC q hq
    have hqO := hQO hq
    have hcomp : ContDiffAt ℝ ∞ (fun x => F i (Λ x)) q :=
      ((hi.comp Λ.contDiff.contDiffOn hΛO) q hqO).contDiffAt (hO.mem_nhds hqO)
    have h1 : iteratedFDeriv ℝ m (F i) q =
        (R * R) • iteratedFDeriv ℝ m (fun x => F i (Λ x)) q := by
      conv_lhs => rw [hhom i]
      exact iteratedFDeriv_const_smul_apply' (f := fun x => F i (Λ x))
        (hcomp.of_le (by exact_mod_cast le_top))
    have h2 := norm_iteratedFDeriv_comp_clm_le hO hi Λ hΛ (hΛO q hqO) m
    have h3 := hiC (Λ q) ⟨q, hq, rfl⟩
    change ‖iteratedFDeriv ℝ m (F i) q‖ ≤ R * R * C
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hR hR)]
    exact mul_le_mul_of_nonneg_left (h2.trans h3) (mul_pos hR hR).le
  · -- ellipticity: the limit is positive definite, and `C⁰` convergence on unit vectors
    let Z := Prod.snd '' Q
    have hZ : IsCompact Z := hQ.image continuous_snd
    have hZU : Z ⊆ U := by
      rintro _ ⟨p, hp, rfl⟩
      exact (hQO hp).2
    let P' : Set (E4 × E4) := Z ×ˢ sphere (0 : E4) 1
    have hP' : IsCompact P' := hZ.prod (isCompact_sphere 0 1)
    let f : E4 × E4 → ℝ := fun q => sliceMetricCoord L.metric c (q.1, q.2, q.2)
    have hfc : ContinuousOn f P' :=
      (sliceMetricCoord_contDiffOn L.metric hc).continuousOn.comp
        (continuous_fst.prodMk (continuous_snd.prodMk continuous_snd)).continuousOn
        fun q hq => ⟨hUt (subset_closure (hZU hq.1)), mem_univ _⟩
    have hfpos : ∀ q ∈ P', 0 < f q := fun q hq => by
      have h1 : ‖q.2‖ = 1 := mem_sphere_zero_iff_norm.mp hq.2
      exact sliceMetricCoord_pos L.metric hc (hUt (subset_closure (hZU hq.1)))
        (norm_ne_zero_iff.mp (by rw [h1]; exact one_ne_zero))
    obtain ⟨m₀, hm₀, hm₀le⟩ := hP'.exists_forall_le' hfc hfpos
    refine ⟨m₀ / 2, half_pos hm₀, ?_⟩
    obtain ⟨k0, hk0⟩ := hconv' 0 (m₀ / 2) (half_pos hm₀)
    filter_upwards [eventually_ge_atTop k0] with i hi p hp v
    have hpO := hQO hp
    have hunit : ∀ w : E4, ‖w‖ = 1 → m₀ / 2 ≤ chartMetricFamily
        (X (L.subsequence i)).data.S.base.metric (t (L.subsequence i))
        (L.chart i ∘ c.symm) (p.1, p.2, w, w) := by
      intro w hw
      have hmem : (p.1, p.2, w, w) ∈ S :=
        ⟨⟨by linarith [hpO.1.1], by linarith [hpO.1.2]⟩, subset_closure hpO.2,
          mem_closedBall_zero_iff.mpr hw.le, mem_closedBall_zero_iff.mpr hw.le⟩
      have hd := hk0 i hi 0 le_rfl _ hmem
      rw [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hd
      have hf0 : m₀ ≤ F₀ (p.1, p.2, w, w) :=
        hm₀le (p.2, w) ⟨⟨p, hp, rfl⟩, mem_sphere_zero_iff_norm.mpr hw⟩
      have h3 := neg_abs_le (F i (p.1, p.2, w, w) - F₀ (p.1, p.2, w, w))
      change m₀ / 2 ≤ F i (p.1, p.2, w, w)
      linarith
    by_cases hv : v = 0
    · subst hv
      have h0 := chartMetricFamily_smul (X (L.subsequence i)).data.S.base.metric
        (t (L.subsequence i)) (L.chart i ∘ c.symm) p.1 p.2 0 0 0 0
      rw [smul_zero, zero_mul, zero_mul] at h0
      rw [h0, norm_zero]
      norm_num
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      have h1 := hunit _ hu
      rw [chartMetricFamily_smul] at h1
      calc m₀ / 2 * ‖v‖ ^ 2
          ≤ ‖v‖⁻¹ * ‖v‖⁻¹ * chartMetricFamily (X (L.subsequence i)).data.S.base.metric
              (t (L.subsequence i)) (L.chart i ∘ c.symm) (p.1, p.2, v, v) * ‖v‖ ^ 2 := by
            gcongr
        _ = _ := by field_simp

/-- **The kernel density on a window, with a floor.** From the conjugate core: on a window
around the slice the pulled back kernel densities are eventually smooth with bounds for
every derivative on compacta of `(-η, η) × U`, and eventually bounded below by a positive
constant on `[-η, η] × closure U`. -/
theorem SplitStaticLimit.kernel_window_floor
    (hcore : ParabolicInteriorChartBoundConjugateStatement.{u} E)
    (hdim : Module.finrank ℝ E = 4) (hrows : SplitStaticRows k A X δ y)
    (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) (L : SplitStaticLimit k X y t)
    {c : OpenPartialHomeomorph L.Limit E4} (hc : c ∈ atlas E4 L.Limit) {U : Set E4}
    (hUc : IsCompact (closure U)) (hUt : closure U ⊆ c.target) :
    ∃ η c₀ : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ 0 < c₀ ∧
      EventuallySmoothBoundedOn (Ioo (-η) η ×ˢ U) (radialWindowKernelSeq L c) ∧
      ∀ᶠ i in atTop, ∀ σ ∈ Icc (-η) η, ∀ z ∈ closure U,
        c₀ ≤ radialWindowKernelSeq L c i (σ, z) := by
  obtain ⟨U₁, hU₁o, hUU₁, hU₁t, hU₁c⟩ :=
    exists_open_between_and_isCompact_closure hUc c.open_target hUt
  obtain ⟨η₁, hη₁, hη₁h, hmet⟩ := L.chartMetric_window hrows hage hc hU₁o hU₁c hU₁t
  obtain ⟨hsm, hell⟩ := hmet η₁ hη₁ le_rfl
  have hchart := L.eventually_chart_comp_symm (E := E) hc hU₁c hU₁t
  have hu := hcore (fun i => (X (L.subsequence i)).data.M)
    (fun i => (X (L.subsequence i)).data.S.base.metric) (fun i => t (L.subsequence i)) η₁
    (fun i τ x => (X (L.subsequence i)).kernel (X (L.subsequence i)).data.basepoint
      (X (L.subsequence i)).time x τ) 4 (fun i => L.chart i ∘ c.symm) U₁ hdim.symm hU₁o hη₁
    (hchart.mono fun i hi => hi.2.2.2 U₁ subset_closure hU₁o)
    (fun K hKU hK => (L.eventually_chart_comp_symm (E := E) hc hK
      (hKU.trans (subset_closure.trans hU₁t))).mono fun i hi => hi.2.1)
    hsm hell
    (Eventually.of_forall fun i => hrows.kernel_conjugate_window hage (L.subsequence i) hη₁h)
    (fun K _ _ => ⟨1, Eventually.of_forall fun i σ hσ => by
      obtain ⟨h1, -, -, h4, h5⟩ := hrows.time_bounds hage (L.subsequence i)
      exact kernel_setLIntegral_abs_le _ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ _⟩)
  have hu' : EventuallySmoothBoundedOn (Ioo (-η₁) η₁ ×ˢ U₁) (radialWindowKernelSeq L c) :=
    ⟨hu.1, hu.2⟩
  -- the floor at `σ = 0`, from the `C⁰` convergence of the potentials
  have hpc : ContinuousOn (fun z => L.potential (c.symm z)) (closure U) :=
    L.potential_smooth.continuous.comp_continuousOn (c.continuousOn_symm.mono hUt)
  obtain ⟨Mf, hMf⟩ := hUc.exists_bound_of_continuousOn hpc
  have hunif := tendstoUniformlyOn_of_cPConvergence
    (L.potential_converges c hc (closure U) hUc hUt 0)
  have hev := Metric.tendstoUniformlyOn_iff.mp hunif 1 one_pos
  let c₁ : ℝ := Real.exp (-(Mf + 1) - 2 * Real.log (8 * Real.pi))
  have hc₁ : 0 < c₁ := Real.exp_pos _
  have h0 : ∀ᶠ i in atTop, ∀ z ∈ closure U, c₁ ≤ radialWindowKernelSeq L c i (0, z) := by
    filter_upwards [hev] with i hi z hz
    have hd := hi z hz
    have hb := hMf z hz
    simp only [Real.norm_eq_abs] at hb
    simp only [Real.dist_eq, kernelPotential, hdim, Nat.cast_ofNat] at hd
    obtain ⟨h1, -, -, h4, h5⟩ := hrows.time_bounds hage (L.subsequence i)
    have hKpos : 0 < (X (L.subsequence i)).kernel (X (L.subsequence i)).data.basepoint
        (X (L.subsequence i)).time (L.chart i (c.symm z)) (t (L.subsequence i)) :=
      (X (L.subsequence i)).isKernel.positive _ _ (by linarith) (by linarith) le_rfl _ _
    have hpi := Real.pi_pos
    have hlog : Real.log (4 * Real.pi * ((X (L.subsequence i)).time - t (L.subsequence i))) ≤
        Real.log (8 * Real.pi) :=
      Real.log_le_log (mul_pos (by positivity) (by linarith)) (by nlinarith)
    have hlb : -(Mf + 1) - 2 * Real.log (8 * Real.pi) ≤
        Real.log ((X (L.subsequence i)).kernel (X (L.subsequence i)).data.basepoint
          (X (L.subsequence i)).time (L.chart i (c.symm z)) (t (L.subsequence i))) := by
      linarith [(abs_lt.mp hd).1, le_abs_self (L.potential (c.symm z))]
    change c₁ ≤ (X (L.subsequence i)).kernel (X (L.subsequence i)).data.basepoint
      (X (L.subsequence i)).time (L.chart i (c.symm z)) (t (L.subsequence i) + 0)
    rw [add_zero, ← Real.exp_log hKpos]
    exact Real.exp_le_exp.mpr hlb
  obtain ⟨η₂, hη₂, hη₂₁, hfloor⟩ :=
    exists_eventually_half_le_of_slice hU₁o hη₁ hu' hUc hUU₁ hc₁ h0
  exact ⟨η₂, c₁ / 2, hη₂, by linarith, half_pos hc₁,
    hu'.mono (prod_mono (Ioo_subset_Ioo (neg_le_neg hη₂₁.le) hη₂₁.le)
      (subset_closure.trans hUU₁)), hfloor⟩

end Rows

/-! ## The two children -/

/-- **`RadialWindowPotentialBoundsStatement`, over the conjugate core.** The potential is
`f_i = -log u_i - 2 log(4π(T_i - t_i - σ))`; the kernel density `u_i` is bounded in every
`C^m` and below on a window (`SplitStaticLimit.kernel_window_floor`), and the time factor
is smooth and bounded since `T_i - t_i ∈ [1, 2]`. -/
theorem radialWindowPotentialBounds_of_core {k : ℕ}
    (hcore : ParabolicInteriorChartBoundConjugateStatement.{u} E) :
    RadialWindowPotentialBoundsStatement.{u} E k := by
  intro hdim A X δ y hrows _ t hage L c hc U hUo hUc hUt
  obtain ⟨η, c₀, hη, hηh, hc₀, hu, hlow⟩ :=
    L.kernel_window_floor hcore hdim hrows hage hc hUc hUt
  refine ⟨η, hη, ?_⟩
  have hW : IsOpen (Ioo (-η) η ×ˢ U) := isOpen_Ioo.prod hUo
  have hlow' : ∀ᶠ i in atTop, ∀ p ∈ Ioo (-η) η ×ˢ U, c₀ ≤ radialWindowKernelSeq L c i p :=
    hlow.mono fun i hi p hp => hi p.1 (Ioo_subset_Icc_self hp.1) p.2 (subset_closure hp.2)
  have hH : ContDiffOn ℝ ∞
      (fun r : ℝ => (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * r)) (Ioi 0) :=
    contDiffOn_const.mul ((contDiffOn_const.mul contDiffOn_id).log fun r hr =>
      (mul_pos (by positivity) hr).ne')
  have htime := eventuallySmoothBoundedOn_time_comp (U := U) hH
    (a := fun i => (X (L.subsequence i)).time - t (L.subsequence i)) (fun i => hage _) hηh
  have hres := (hu.neg_log hW hc₀ hlow').sub hW htime
  have heq : radialWindowPotentialSeq L c = fun i p =>
      -Real.log (radialWindowKernelSeq L c i p) - (Module.finrank ℝ E : ℝ) / 2 *
        Real.log (4 * Real.pi * ((X (L.subsequence i)).time - t (L.subsequence i) - p.1)) := by
    funext i p
    simp only [radialWindowPotentialSeq, kernelPotential, radialWindowKernelSeq,
      sub_add_eq_sub_sub]
  rw [heq]
  exact hres

/-- **`RadialWindowCoordinateBoundsStatement`, over the heat core.** The coordinates solve
the heat equation inside the splitting band; their local `L²` norms are bounded at every time
of the window by Prop 12.21's second moment and the kernel density floor of
`SplitStaticLimit.kernel_window_floor`, which is where the conjugate core enters. -/
theorem radialWindowCoordinateBounds_of_core {k : ℕ}
    (hcore : ParabolicInteriorChartBoundStatement.{u} E)
    (hconj : ParabolicInteriorChartBoundConjugateStatement.{u} E) :
    RadialWindowCoordinateBoundsStatement.{u} E k := by
  intro hdim A X δ y hrows _ t hage L c hc U hUo hUc hUt
  obtain ⟨ηd, c₀, hηd, -, hc₀, -, hlow⟩ :=
    L.kernel_window_floor hconj hdim hrows hage hc hUc hUt
  obtain ⟨η₀, hη₀, hη₀h, hmet⟩ := L.chartMetric_window hrows hage hc hUo hUc hUt
  let η := min ηd η₀
  have hη : 0 < η := lt_min hηd hη₀
  have hηd' : η ≤ ηd := min_le_left _ _
  have hη₀' : η ≤ η₀ := min_le_right _ _
  have hηh : η ≤ 1 / 2 := hη₀'.trans hη₀h
  obtain ⟨hsm, hell⟩ := hmet η hη hη₀'
  have hchart := L.eventually_chart_comp_symm (E := E) hc hUc hUt
  have hδ : ∀ᶠ i in atTop, δ (L.subsequence i) ≤ 1 / 18 :=
    (hrows.tolerance_tendsto.comp L.strictMono.tendsto_atTop).eventually
      (ge_mem_nhds (by norm_num))
  refine ⟨η, hη, fun a => ?_⟩
  have hres := hcore (fun i => (X (L.subsequence i)).data.M)
    (fun i => (X (L.subsequence i)).data.S.base.metric) (fun i => t (L.subsequence i)) η
    (fun i => y (L.subsequence i) a) 4 (fun i => L.chart i ∘ c.symm) U hdim.symm hUo hη
    (hchart.mono fun i hi => hi.2.2.2 U subset_closure hUo)
    (fun K hKU hK => (L.eventually_chart_comp_symm (E := E) hc hK
      (hKU.trans (subset_closure.trans hUt))).mono fun i hi => hi.2.1)
    hsm hell
    (Eventually.of_forall fun i => hrows.coordinate_heat_window hage (L.subsequence i) a hηh)
    (fun K hKU hK => ⟨c₀⁻¹ * 12, by
      filter_upwards [hlow, hδ, hchart] with i hi hiδ hic σ hσ
      obtain ⟨-, -, -, h4, h5⟩ := hrows.time_bounds hage (L.subsequence i)
      have hcont : ContinuousOn (L.chart i ∘ c.symm) K :=
        (hic.2.2.2 U subset_closure hUo).continuousOn.mono hKU
      have hA : MeasurableSet ((L.chart i ∘ c.symm) '' K) :=
        (hK.image_of_continuousOn hcont).isClosed.measurableSet
      exact hrows.setLIntegral_sq_le hage (L.subsequence i) a hiδ
        ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ hA hc₀ (by
          rintro _ ⟨z, hz, rfl⟩
          exact hi σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ z (subset_closure (hKU hz)))⟩)
  exact ⟨hres.1, hres.2⟩

end RicciFlow.Bamler.Structure
