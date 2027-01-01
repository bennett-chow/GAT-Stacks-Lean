/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq
import RicciFlow.Analysis.Calculus.Compactness.EventualSmoothComposition
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Locality
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Generic tools for Theorem 9.21(f) chartwise (lane L7F)

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 9.21(f)
(the conjugate heat densities `v'_i ∘ ψ_i → v'_∞` in `C^∞_loc`, for conjugate heat flows
converging within the correspondence in the sense of Definition 6.7 / Definition 6.10, whose
time-wise form is Lemma 6.9), in the chartwise form `ConjugateTendsto` of F0
(`ConvergenceChart.lean`) on V-9's corrected domain: chart times in `interior lim.times` and
below `T none`. Lane L7F, route planned by scout S-L9 (the project notes).
The generic analysis used by that route, stated for arbitrary data:

* `contMDiffOn_prod_chartAt_symm`: the product chart `id × chartAt q` of `ℝ × N` has a smooth
  inverse, so it is an admissible chart of `CInfLocConvergesOn`.
* `CInfLocConvergesOn.of_mapCInfConvergenceOnCompacts`: the chart half of `CInfLocConvergesOn`
  implies the locally uniform half (on open sets).
* `CInfLocConvergesOn.of_forall_subseq`: **the subsequence principle** for `C^∞_loc`
  convergence on open sets.
* `CInfLocConvergesOn.congr_eventually`: `C^∞_loc` convergence passes to sequences eventually
  equal near every compact subset.
* `cInfLocConvergesOn_of_finrank`: IC-45 / IC-77's chart format (`Fin (finrank ℝ E)`) gives
  `CInfLocConvergesOn` for `E = ℝⁿ`.
* `CInfLocConvergesOn.comp_sub_const`: **`C^∞_loc` convergence under converging time shifts
  and a fixed smooth spatial map** (Claim 9.23.4(a) at stage level, the piece S-L9 names): if
  `F_k → F_∞` on `W ⊆ ℝ × N`, `a_k → a` and `ι : M → N` is smooth, then
  `(t, p) ↦ F_k(t - a_k, ι p) → (t, p) ↦ F_∞(t - a, ι p)`.
* `tendsto_probabilityMeasure_of_forall_lipschitz_unitInterval`: convergence of the integrals of
  `[0, 1]`-valued bounded Lipschitz functions is weak convergence (the form of Claim 9.23.1 that
  needs no first moments).
* `ofReal_comp_eq_of_withDensity_eq`: continuous densities of one measure, of any sign, have the
  same positive part (what `IsChartDensityBefore` pins).
* `eq_of_ofReal_eq_of_pos`: equal positive parts determine a value where the other is positive.

## Labels

All declarations are **P**: generic analysis, proved from Mathlib and DifferentialGeometry. No new
K, and no named `Prop` packaging a conclusion.
-/

open Set Filter MeasureTheory Topology Metric
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Calculus.Compactness
open scoped Manifold ContDiff ENNReal NNReal BoundedContinuousFunction

noncomputable section

universe w

namespace Bamler.MetricFlow.SmoothConvergence

/-! ### Product charts and the locally uniform half -/

/-- **The product chart `id × chartAt q` of `ℝ × N` has a smooth inverse** on its target, in the
form required of the charts of `CInfLocConvergesOn` (Theorem 9.21(f) chartwise; plan S-L9). -/
theorem contMDiffOn_prod_chartAt_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] (q : N) :
    ContMDiffOn 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      ((OpenPartialHomeomorph.refl ℝ).prod (chartAt E q)).symm
      ((OpenPartialHomeomorph.refl ℝ).prod (chartAt E q)).target := by
  have h₂ : ContMDiffOn 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E) ∞ (fun z : ℝ × E => (chartAt E q).symm z.2)
      ((OpenPartialHomeomorph.refl ℝ).prod (chartAt E q)).target :=
    contMDiffOn_chart_symm.comp contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.2
  exact contDiff_fst.contMDiff.contMDiffOn.prodMk h₂

/-- **The locally uniform half of `C^∞_loc` convergence from the chart half** (on an open set
`S ⊆ ℝ × M`; Theorem 9.21(f) chartwise, used on the domain below `T none` inside
`interior lim.times`; plan S-L9): order `0` in the product chart at each point. -/
theorem CInfLocConvergesOn.of_mapCInfConvergenceOnCompacts {n : ℕ} {M : Type w}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {S : Set (ℝ × M)} (hS : IsOpen S) {f : ℕ → ℝ × M → ℝ} {fInf : ℝ × M → ℝ}
    (h : ∀ c : OpenPartialHomeomorph (ℝ × M) (ℝ × EuclideanSpace ℝ (Fin n)),
      ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ c.symm c.target →
      MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' S)
        (fun k z => f k (c.symm z)) (fun z => fInf (c.symm z))) :
    CInfLocConvergesOn (n := n) S f fInf := by
  refine ⟨fun u hu x hx => ?_, h⟩
  set c := (OpenPartialHomeomorph.refl ℝ).prod (chartAt (EuclideanSpace ℝ (Fin n)) x.2)
  have hc := contMDiffOn_prod_chartAt_symm (E := EuclideanSpace ℝ (Fin n)) x.2
  have hxs : x ∈ c.source := ⟨mem_univ _, mem_chart_source _ _⟩
  have hU : IsOpen (c.target ∩ c.symm ⁻¹' S) :=
    c.continuousOn_symm.isOpen_inter_preimage c.open_target hS
  have hcx : c x ∈ c.target ∩ c.symm ⁻¹' S :=
    ⟨c.map_source hxs, by rw [mem_preimage, c.left_inv hxs]; exact hx⟩
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU _ hcx
  have hK : closedBall (c x) (r / 2) ⊆ c.target ∩ c.symm ⁻¹' S :=
    (closedBall_subset_ball (by linarith)).trans hrU
  have hunif := tendstoUniformlyOn_of_cPConvergence
    (h c hc _ (isCompact_closedBall _ _) hK 0)
  refine ⟨c.source ∩ c ⁻¹' ball (c x) (r / 2), mem_nhdsWithin_of_mem_nhds
    (c.continuousOn.isOpen_inter_preimage c.open_source isOpen_ball |>.mem_nhds
      ⟨hxs, mem_ball_self (by linarith)⟩), ?_⟩
  filter_upwards [hunif u hu] with k hk y hy
  have := hk (c y) (ball_subset_closedBall hy.2)
  rwa [c.left_inv hy.1] at this

/-! ### The subsequence principle and eventual congruence -/

/-- **The subsequence principle for `C^∞_loc` convergence** (on an open set of a locally
compact `ℝ × M`): if every subsequence has a further subsequence along which `f` converges to
`fInf` in `C^∞_loc`, then `f` does. Used for Theorem 9.21(f) chartwise on the domain below
`T none` inside `interior lim.times`, where the limit is identified (Claim 9.23.4(a)) along further
subsequences only (plan S-L9). -/
theorem CInfLocConvergesOn.of_forall_subseq {n : ℕ} {M : Type w} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [LocallyCompactSpace M] {S : Set (ℝ × M)}
    (hS : IsOpen S) {f : ℕ → ℝ × M → ℝ} {fInf : ℝ × M → ℝ}
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
      CInfLocConvergesOn (n := n) S (fun k => f (σ (τ k))) fInf) :
    CInfLocConvergesOn (n := n) S f fInf := by
  refine ⟨(tendstoLocallyUniformlyOn_iff_forall_isCompact hS).2 fun K hKS hK u hu =>
    eventually_of_forall_subseq fun σ hσ => ?_, fun c hc K hK hKU p ε hε => ?_⟩
  · obtain ⟨τ, hτ, hστ⟩ := h σ hσ
    exact ⟨τ, hτ, (tendstoLocallyUniformlyOn_iff_forall_isCompact hS).1 hστ.1 K hKS hK u hu⟩
  · have hev : ∀ᶠ k in atTop, ∀ r ≤ p, ∀ z ∈ K,
        mapDerivNorm r (fun y => f k (c.symm y)) (fun y => fInf (c.symm y)) z ≤ ε :=
      eventually_of_forall_subseq fun σ hσ => by
        obtain ⟨τ, hτ, hστ⟩ := h σ hσ
        obtain ⟨k₀, hk₀⟩ := hστ.2 c hc K hK hKU p ε hε
        exact ⟨τ, hτ, eventually_atTop.2 ⟨k₀, hk₀⟩⟩
    exact eventually_atTop.1 hev

/-- **`C^∞_loc` convergence passes to eventually equal sequences** (on an open set of a locally
compact `ℝ × M`): if `g → gInf` and, near every compact subset of `S`, `f k = g k` for large `k`,
and `fInf = gInf` on `S`, then `f → fInf`. Used for Theorem 9.21(f) chartwise, where the chart
densities `v'_k ∘ ψ_k` equal the stage densities of Claim 9.23.4(a) only where the latter are
positive (plan S-L9). -/
theorem CInfLocConvergesOn.congr_eventually {n : ℕ} {M : Type w} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [LocallyCompactSpace M] {S : Set (ℝ × M)}
    (hS : IsOpen S) {f g : ℕ → ℝ × M → ℝ} {fInf gInf : ℝ × M → ℝ}
    (hg : CInfLocConvergesOn (n := n) S g gInf)
    (hfg : ∀ K, K ⊆ S → IsCompact K → ∃ O, IsOpen O ∧ K ⊆ O ∧
      ∀ᶠ k in atTop, EqOn (f k) (g k) O)
    (hInf : EqOn fInf gInf S) :
    CInfLocConvergesOn (n := n) S f fInf := by
  refine ⟨(tendstoLocallyUniformlyOn_iff_forall_isCompact hS).2 fun K hKS hK => ?_,
    fun c hc => ?_⟩
  · obtain ⟨O, -, hKO, hev⟩ := hfg K hKS hK
    exact (((tendstoLocallyUniformlyOn_iff_forall_isCompact hS).1 hg.1 K hKS hK).congr
      (hev.mono fun k hk => (hk.mono hKO).symm)).congr_right fun x hx => (hInf (hKS hx)).symm
  · refine (hg.2 c hc).congr_eventually_locally (fun K hK hKU => ?_)
      fun z hz => hInf hz.2
    have hKS : c.symm '' K ⊆ S := image_subset_iff.2 fun z hz => (hKU hz).2
    obtain ⟨O, hO, hKO, hev⟩ := hfg _ hKS (hK.image_of_continuousOn
      (c.continuousOn_symm.mono fun z hz => (hKU hz).1))
    refine ⟨c.target ∩ c.symm ⁻¹' (O ∩ S),
      c.continuousOn_symm.isOpen_inter_preimage c.open_target (hO.inter hS),
      fun z hz => ⟨(hKU hz).1, hKO ⟨z, hz, rfl⟩, (hKU hz).2⟩,
      fun z hz => ⟨hz.1, hz.2.2⟩, hev.mono fun k hk z hz => hk hz.2.1⟩

/-- **IC-45 / IC-77's chart format gives `CInfLocConvergesOn`** for the model space `ℝⁿ`: IC-77
(`exists_density_smooth_limit_of_subset_of_total_mass`) states the chart convergence for charts
into `ℝ × ℝ^{finrank ℝ E}`; for `E = EuclideanSpace ℝ (Fin n)` this is `n` (used for the limit of
the stage densities in Claim 9.23.4(a), Theorem 9.21(f) chartwise; plan S-L9). -/
theorem cInfLocConvergesOn_of_finrank {n : ℕ} {N : Type w} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] {W : Set (ℝ × N)} {F : ℕ → ℝ × N → ℝ}
    {Finf : ℝ × N → ℝ} (h₁ : TendstoLocallyUniformlyOn F Finf atTop W)
    (h₂ : ∀ c : OpenPartialHomeomorph (ℝ × N)
        (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))))),
      ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))))
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ c.symm c.target →
      MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' W)
        (fun k z => F k (c.symm z)) (fun z => Finf (c.symm z))) :
    CInfLocConvergesOn (n := n) W F Finf := by
  refine ⟨h₁, ?_⟩
  have e : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  generalize Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = m at e h₂
  subst e
  exact h₂

/-! ### Converging time shifts -/

/-- **`C^∞_loc` convergence under converging time shifts and a fixed smooth spatial map**
(Claim 9.23.4(a) at stage level: the chart densities are the stage densities read at the moving
stage times `t - t_k`, `t_k → t(x_∞)`; the piece of Theorem 9.21(f) chartwise that S-L9 names).
If `F_k → F_∞` in `C^∞_loc` on an open `W ⊆ ℝ × N`, eventually smoothly, `F_∞` is smooth on `W`,
`ι : M → N` is smooth and `a_k → a`, then `(t, p) ↦ F_k(t - a_k, ι p)` converges in `C^∞_loc` to
`(t, p) ↦ F_∞(t - a, ι p)` on `{(t, p) | (t - a, ι p) ∈ W}`. In each chart `c` of `ℝ × M`, near
each point, the inner maps read in the product chart `e = id × chartAt` of `ℝ × N` differ from
the limiting one by the constants `(a - a_k, 0)`, and DifferentialGeometry's composition
(`MapCInfConvergenceOnCompacts.comp_of_finiteDimensional`) applies on a tail. -/
theorem CInfLocConvergesOn.comp_sub_const {n : ℕ} {M : Type w} {N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N]
    {W : Set (ℝ × N)} (hW : IsOpen W) {F : ℕ → ℝ × N → ℝ} {Finf : ℝ × N → ℝ}
    (hF : CInfLocConvergesOn (n := n) W F Finf)
    (hFs : ∀ᶠ k in atTop, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (F k) W)
    (hFinf : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ Finf W)
    {ι : M → N} (hι : ContMDiff (𝓡 n) (𝓡 n) ∞ ι) {a : ℕ → ℝ} {a₀ : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) :
    CInfLocConvergesOn (n := n) {z : ℝ × M | (z.1 - a₀, ι z.2) ∈ W}
      (fun k z => F k (z.1 - a k, ι z.2)) (fun z => Finf (z.1 - a₀, ι z.2)) := by
  have hS : IsOpen {z : ℝ × M | (z.1 - a₀, ι z.2) ∈ W} :=
    hW.preimage ((continuous_fst.sub continuous_const).prodMk (hι.continuous.comp continuous_snd))
  refine CInfLocConvergesOn.of_mapCInfConvergenceOnCompacts hS fun c hc => ?_
  refine MapCInfConvergenceOnCompacts.of_nhds fun z₀ hz₀ => ?_
  -- the product chart of `ℝ × N` at the image point, and the limit read in it
  set q₀ : N := ι (c.symm z₀).2
  set e := (OpenPartialHomeomorph.refl ℝ).prod (chartAt (EuclideanSpace ℝ (Fin n)) q₀)
  have he := contMDiffOn_prod_chartAt_symm (E := EuclideanSpace ℝ (Fin n)) q₀
  have hV : IsOpen (e.target ∩ e.symm ⁻¹' W) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target hW
  -- the limiting inner map `B` on the open set `D`
  set D := (c.target ∩ c.symm ⁻¹' {z : ℝ × M | (z.1 - a₀, ι z.2) ∈ W}) ∩
    c.symm ⁻¹' (Prod.snd ⁻¹' (ι ⁻¹' (chartAt (EuclideanSpace ℝ (Fin n)) q₀).source))
  have hD : IsOpen D := by
    have h₁ := c.continuousOn_symm.isOpen_inter_preimage c.open_target
      (hS.inter (((chartAt (EuclideanSpace ℝ (Fin n)) q₀).open_source.preimage
        hι.continuous).preimage continuous_snd))
    convert h₁ using 1
    ext z
    simp only [D, mem_inter_iff, mem_preimage, mem_ofPred_eq]
    tauto
  have hz₀D : z₀ ∈ D := ⟨hz₀, mem_chart_source _ _⟩
  let B : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) := fun z =>
    ((c.symm z).1 - a₀, chartAt (EuclideanSpace ℝ (Fin n)) q₀ (ι (c.symm z).2))
  have hcD : ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin n)) (𝓘(ℝ, ℝ).prod (𝓡 n)) ∞ c.symm D :=
    hc.mono fun z hz => hz.1.1
  have hBs : ContDiffOn ℝ ∞ B D := by
    refine contMDiffOn_iff_contDiffOn.1 (ContMDiffOn.prodMk_space ?_ ?_)
    · exact (contMDiff_fst.comp_contMDiffOn hcD).sub contMDiffOn_const
    · exact contMDiffOn_chart.comp ((hι.comp contMDiff_snd).comp_contMDiffOn hcD)
        fun z hz => hz.2
  have hBV : MapsTo B D (e.target ∩ e.symm ⁻¹' W) := fun z hz => by
    refine ⟨⟨mem_univ _, (chartAt _ q₀).map_source hz.2⟩, ?_⟩
    simp only [mem_preimage, e, OpenPartialHomeomorph.prod_symm_apply,
      OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply, id,
      (chartAt _ q₀).left_inv hz.2, B]
    exact hz.1.2
  -- a margin around `B(closedBall z₀ r)` inside the domain of the limit chart function
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 hD z₀ hz₀D
  have hrD' : closedBall z₀ (r / 2) ⊆ D := (closedBall_subset_ball (by linarith)).trans hrD
  have hK₀ : IsCompact (B '' closedBall z₀ (r / 2)) :=
    (isCompact_closedBall _ _).image_of_continuousOn (hBs.continuousOn.mono hrD')
  obtain ⟨δ, hδ, hδV⟩ := hK₀.exists_cthickening_subset_open hV
    (image_subset_iff.2 fun z hz => hBV (hrD' hz))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hFs.and (ha.eventually (closedBall_mem_nhds a₀ hδ)))
  refine ⟨ball z₀ (r / 2), ball_mem_nhds z₀ (by linarith), ?_⟩
  rw [← mapCInfConvergenceOnCompacts_shift_iff _ _ _ N₀]
  -- the moving inner maps converge to `B` with all derivatives
  have hBk : MapCInfConvergenceOnCompacts (ball z₀ (r / 2))
      (fun k z => B z + (a₀ - a (k + N₀), (0 : EuclideanSpace ℝ (Fin n)))) B := by
    intro K _ _ p ε hε
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 ((tendsto_add_atTop_iff_nat N₀).2 ha |>.eventually
      (closedBall_mem_nhds a₀ hε))
    refine ⟨k₀, fun k hk j _ z _ => ?_⟩
    have hconst : (fun y => B y + (a₀ - a (k + N₀), (0 : EuclideanSpace ℝ (Fin n))) - B y) =
        fun _ => (a₀ - a (k + N₀), (0 : EuclideanSpace ℝ (Fin n))) :=
      funext fun y => add_sub_cancel_left _ _
    rw [mapDerivNorm, hconst]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [norm_iteratedFDeriv_zero, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _),
        ← dist_eq_norm', ← mem_closedBall]
      exact hk₀ k hk
    · rw [iteratedFDeriv_const_of_ne hj.ne', Pi.zero_apply, norm_zero]
      exact hε.le
  have hAk : ∀ k, ContDiffOn ℝ ∞ (fun y => F (k + N₀) (e.symm y)) (e.target ∩ e.symm ⁻¹' W) :=
    fun k => contMDiffOn_iff_contDiffOn.1 (((hN₀ (k + N₀) (Nat.le_add_left _ _)).1.comp
      (he.mono inter_subset_left) fun y hy => hy.2))
  have hAinf : ContDiffOn ℝ ∞ (fun y => Finf (e.symm y)) (e.target ∩ e.symm ⁻¹' W) :=
    contMDiffOn_iff_contDiffOn.1 (hFinf.comp (he.mono inter_subset_left) fun y hy => hy.2)
  have hmapk : ∀ k, MapsTo (fun z => B z + (a₀ - a (k + N₀), (0 : EuclideanSpace ℝ (Fin n))))
      (ball z₀ (r / 2)) (e.target ∩ e.symm ⁻¹' W) := fun k z hz => by
    refine hδV (mem_cthickening_of_dist_le _ (B z) δ _ ⟨z, ball_subset_closedBall hz, rfl⟩ ?_)
    rw [dist_eq_norm, add_sub_cancel_left, Prod.norm_def, norm_zero,
      max_eq_left (norm_nonneg _), ← dist_eq_norm', ← mem_closedBall]
    exact (hN₀ (k + N₀) (Nat.le_add_left _ _)).2
  have key := MapCInfConvergenceOnCompacts.comp_of_finiteDimensional isOpen_ball hV hBk
    ((mapCInfConvergenceOnCompacts_shift_iff _ _ _ N₀).2 (hF.2 e he))
    (fun k => hBs.mono (ball_subset_closedBall.trans hrD') |>.add contDiffOn_const)
    (hBs.mono (ball_subset_closedBall.trans hrD')) hAk hAinf
    (fun z hz => hBV (hrD' (ball_subset_closedBall hz))) hmapk
  -- the composites are the shifted functions read in `c`
  have hread : ∀ (s : ℝ) (z : ℝ × EuclideanSpace ℝ (Fin n)), z ∈ D →
      e.symm (B z + (a₀ - s, (0 : EuclideanSpace ℝ (Fin n)))) =
        ((c.symm z).1 - s, ι (c.symm z).2) :=
    fun s z hz => by
      simp only [e, OpenPartialHomeomorph.prod_symm_apply, OpenPartialHomeomorph.refl_symm,
        OpenPartialHomeomorph.refl_apply, id, Prod.fst_add, Prod.snd_add, add_zero, B,
        (chartAt _ q₀).left_inv hz.2]
      exact Prod.ext (by ring) rfl
  refine key.congr_eventually isOpen_ball (Eventually.of_forall fun k z hz => ?_) fun z hz => ?_
  · change F (k + N₀) ((c.symm z).1 - a (k + N₀), ι (c.symm z).2) = _
    rw [← hread _ z (hrD' (ball_subset_closedBall hz))]
  · change Finf ((c.symm z).1 - a₀, ι (c.symm z).2) = Finf (e.symm (B z))
    have := hread a₀ z (hrD' (ball_subset_closedBall hz))
    rw [sub_self, Prod.mk_zero_zero, add_zero] at this
    rw [this]

/-! ### Weak convergence and densities -/

/-- **Weak convergence from `[0, 1]`-valued Lipschitz tests** (the moment-free form of Claim
9.23.1 used for Theorem 9.21(f) chartwise; Definition 6.7 / Definition 6.10 give only such tests
through `Setting.tendsto_integral_of_conjugateFlowConvergesWithinOnCompacts`): if the integrals of
every `[0, 1]`-valued bounded Lipschitz function converge, the probability measures converge
weakly. An affine change `f = 2C g + (f x₀ - C)` reduces bounded Lipschitz `f` to such `g`
(Mathlib's `tendsto_iff_forall_lipschitz_integral_tendsto`). Plan S-L9, with the deviation from
`W₁` recorded in P-L7F's `the project notes`. -/
theorem tendsto_probabilityMeasure_of_forall_lipschitz_unitInterval {Ω : Type*}
    [PseudoMetricSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {μs : ℕ → ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω}
    (h : ∀ f : Ω →ᵇ ℝ, ∀ L : ℝ≥0, LipschitzWith L f → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
      Tendsto (fun k => ∫ x, f x ∂(μs k : Measure Ω)) atTop (𝓝 (∫ x, f x ∂(μ : Measure Ω)))) :
    Tendsto μs atTop (𝓝 μ) := by
  refine tendsto_iff_forall_lipschitz_integral_tendsto.2 fun f ⟨C, hC⟩ ⟨L, hL⟩ => ?_
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨x₀⟩⟩
  · simp only [integral_of_isEmpty]
    exact tendsto_const_nhds
  set C' : ℝ := max C 0 + 1 with hC'
  have hC'pos : 0 < C' := by positivity
  have hfC : ∀ x, |f x - f x₀| ≤ C' := fun x =>
    (Real.dist_eq _ _ ▸ hC x x₀).trans (by rw [hC']; linarith [le_max_left C 0])
  let g₀ : Ω → ℝ := fun x => (f x - f x₀ + C') / (2 * C')
  have hg₀L : LipschitzWith (⟨1 / (2 * C'), by positivity⟩ * L) g₀ := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [g₀, Real.dist_eq]
    rw [show (f x - f x₀ + C') / (2 * C') - (f y - f x₀ + C') / (2 * C') =
      (f x - f y) / (2 * C') by ring, abs_div, abs_of_pos (by positivity : 0 < 2 * C'),
      div_le_iff₀ (by positivity : 0 < 2 * C')]
    have := hL.dist_le_mul x y
    rw [Real.dist_eq] at this
    calc |f x - f y| ≤ L * dist x y := this
      _ = 1 / (2 * C') * L * dist x y * (2 * C') := by field_simp
  let g : Ω →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨g₀, hg₀L.continuous⟩ 1 fun x y => by
    simp only [ContinuousMap.coe_mk, g₀, Real.dist_eq]
    rw [show (f x - f x₀ + C') / (2 * C') - (f y - f x₀ + C') / (2 * C') =
      (f x - f y) / (2 * C') by ring, abs_div, abs_of_pos (by positivity : 0 < 2 * C'),
      div_le_one (by positivity)]
    have := abs_sub_le (f x) (f x₀) (f y)
    rw [abs_sub_comm (f x₀)] at this
    linarith [hfC x, hfC y]
  have hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1 := fun x => by
    change (f x - f x₀ + C') / (2 * C') ∈ Icc (0 : ℝ) 1
    have := abs_le.1 (hfC x)
    constructor
    · exact div_nonneg (by linarith) (by positivity)
    · rw [div_le_one (by positivity)]
      linarith
  have hfg : ∀ ν : ProbabilityMeasure Ω,
      ∫ x, f x ∂(ν : Measure Ω) = 2 * C' * ∫ x, g x ∂(ν : Measure Ω) + (f x₀ - C') := by
    intro ν
    have hgi : Integrable (fun x => g x) (ν : Measure Ω) := g.integrable _
    have hfx : (fun x => f x) = fun x => 2 * C' * g x + (f x₀ - C') := funext fun x => by
      change f x = 2 * C' * ((f x - f x₀ + C') / (2 * C')) + (f x₀ - C')
      field_simp
      ring
    rw [hfx, integral_add (hgi.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  simp only [hfg]
  exact ((h g _ hg₀L hg01).const_mul _).add_const _

/-- **Continuous densities of one measure have the same positive part** (no sign assumed): this
is what `IsChartDensityBefore` pins in Theorem 9.21(f) chartwise (Definition 6.7, densities
`dμ = v dg` read through `ENNReal.ofReal`); the sign is then recovered where the density is
positive. Plan S-L9, with the version analysis of P-L7F's `the project notes`. -/
theorem ofReal_comp_eq_of_withDensity_eq {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [SigmaFinite μ] [μ.IsOpenPosMeasure]
    {f₁ f₂ : X → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (h : μ.withDensity (fun x => ENNReal.ofReal (f₁ x)) =
      μ.withDensity (fun x => ENNReal.ofReal (f₂ x))) (x : X) :
    ENNReal.ofReal (f₁ x) = ENNReal.ofReal (f₂ x) := by
  have c₁ : Continuous fun x => ENNReal.ofReal (f₁ x) := ENNReal.continuous_ofReal.comp hf₁
  have c₂ : Continuous fun x => ENNReal.ofReal (f₂ x) := ENNReal.continuous_ofReal.comp hf₂
  have hae := (withDensity_eq_iff_of_sigmaFinite c₁.measurable.aemeasurable
    c₂.measurable.aemeasurable).1 h
  exact congrFun ((c₁.ae_eq_iff_eq μ c₂).1 hae) x

/-- **The sign is recovered where one density is positive**: `ofReal b = ofReal a` with `0 < a`
gives `b = a` (Theorem 9.21(f) chartwise, the positivity step of P-L7F's `the project notes`; plan S-L9). -/
theorem eq_of_ofReal_eq_of_pos {a b : ℝ} (h : ENNReal.ofReal b = ENNReal.ofReal a) (ha : 0 < a) :
    b = a := by
  have hb : 0 < b := ENNReal.ofReal_pos.1 (h ▸ ENNReal.ofReal_pos.2 ha)
  exact (ENNReal.ofReal_eq_ofReal_iff hb.le ha.le).1 h

end Bamler.MetricFlow.SmoothConvergence

end
