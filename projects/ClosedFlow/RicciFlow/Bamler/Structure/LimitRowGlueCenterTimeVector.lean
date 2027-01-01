/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueCenterJointMetric
import RicciFlow.Analysis.Calculus.Compactness.LocalScalarAlgebra

/-! # Transfer of the time vector through the centre-of-mass reparametrizations

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31; journal
Theorem 9.21); Hamilton 1995, §4.

`limitRowGlueCenterTimeVector` proves `LimitRowGlueCenterTimeVectorStatement E`. Fix a chart
`c, c'` and a compact `K` in the chart region over `W_α`; let `Q` be its projection to `(σ, z)`.
Choose an open `O ⊇ Q` with compact closure in the chart region over `W_α`, and a `δ`-thickening
of `closure O` still there. For large `k`, as for the joint metrics
(`LimitRowGlueCenterJointMetric.lean`), `θ_k = lrgcRead Θ^α_k` is smooth near `closure O` and
`δ/2`-close to `(σ, z) ↦ z`, `Ψ_k(σ, z) = Ψ^α_k(σ, θ_k(σ, z))` on `closure O`, and `Ψ^α_k` is
smooth near the thickening.

By the chain rule (`timeCoefficient_eq_comp`) the mixed coefficient of `ψ_k` at `(σ, z, v)` is
the mixed coefficient of `ψ^α_k` at `(σ, θ_k, Dθ_k(0, v))` plus the coordinate metric of `ψ^α_k`
at `(σ, θ_k, Dθ_k(1, 0), Dθ_k(0, v))`. Along the jets of `θ_k → snd`
(`mapCInf_comp_jointReparamJet`) the first summand tends to `0` (`time_vector` of the atlas) and
the second to the chart metric at `(σ, z, 0, v)`, which is `0` (`joint_metric` of the atlas).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Calculus.Compactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

attribute [local instance] borelOf

section Tools

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The time partial derivative of `F : ℝ × V → W` through its full derivative. -/
private theorem lrgctv_fderiv_partial_fst_apply {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {F : ℝ × V → W} {q : ℝ × V} (hF : DifferentiableAt ℝ F q) :
    fderiv ℝ (fun σ => F (σ, q.2)) q.1 1 = fderiv ℝ F q (1, 0) := by
  obtain ⟨σ, z⟩ := q
  have h : HasFDerivAt (fun σ' => F (σ', z))
      ((fderiv ℝ F (σ, z)).comp ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] V))) σ :=
    hF.hasFDerivAt.comp σ ((hasFDerivAt_id σ).prodMk (hasFDerivAt_const z σ))
  rw [h.fderiv]
  simp

/-- The time-slot map `((σ, z), z', L, v) ↦ (σ, z', L(0, v))`. -/
private def lrgctvSlots (j : (ℝ × V) × V × ((ℝ × V) →L[ℝ] V) × V) : ℝ × V × V :=
  (j.1.1, j.2.1, j.2.2.1 (0, j.2.2.2))

/-- The mixed metric-slot map `((σ, z), z', L, v) ↦ (σ, z', L(1, 0), L(0, v))`. -/
private def lrgctvMixed (j : (ℝ × V) × V × ((ℝ × V) →L[ℝ] V) × V) : ℝ × V × V × V :=
  (j.1.1, j.2.1, j.2.2.1 (1, 0), j.2.2.1 (0, j.2.2.2))

private theorem lrgctv_contDiff_slots : ContDiff ℝ ∞ (lrgctvSlots (V := V)) := by
  unfold lrgctvSlots
  exact (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_fst.comp contDiff_snd).prodMk
    ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).clm_apply
      (contDiff_const.prodMk (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))))

private theorem lrgctv_contDiff_mixed : ContDiff ℝ ∞ (lrgctvMixed (V := V)) := by
  unfold lrgctvMixed
  refine (contDiff_fst.comp contDiff_fst).prodMk
    ((contDiff_fst.comp contDiff_snd).prodMk (ContDiff.prodMk ?_ ?_))
  · exact (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).clm_apply contDiff_const
  · exact (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).clm_apply
      (contDiff_const.prodMk (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))

private theorem lrgctv_slots_snd (x : ℝ × V × V) :
    lrgctvSlots (jointReparamJet Prod.snd x) = x := by
  simp [lrgctvSlots, jointReparamJet, fderiv_snd]

private theorem lrgctv_mixed_snd (x : ℝ × V × V) :
    lrgctvMixed (jointReparamJet Prod.snd x) = (x.1, x.2.1, 0, x.2.2) := by
  simp [lrgctvMixed, jointReparamJet, fderiv_snd]

/-- Smoothness of a composite along the first jet of a smooth reparametrization. -/
private theorem lrgctv_contDiffOn_jet {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {O : Set (ℝ × V)} (hO : IsOpen O)
    {θ : ℝ × V → V} (hθ : ContDiffOn ℝ ∞ θ O)
    {Φ : (ℝ × V) × V × ((ℝ × V) →L[ℝ] V) × Y → X} (hΦ : ContDiff ℝ ∞ Φ) {W : Set X}
    {a : X → G} (ha : ContDiffOn ℝ ∞ a W)
    (hmap : ∀ x : ℝ × V × Y, (x.1, x.2.1) ∈ O → Φ (jointReparamJet θ x) ∈ W) :
    ContDiffOn ℝ ∞ (fun x => a (Φ (jointReparamJet θ x))) {x : ℝ × V × Y | (x.1, x.2.1) ∈ O} := by
  have hπ : ContDiff ℝ ∞ (fun x : ℝ × V × Y => (x.1, x.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hmU : MapsTo (fun x : ℝ × V × Y => (x.1, x.2.1)) {x : ℝ × V × Y | (x.1, x.2.1) ∈ O} O :=
    fun x hx => hx
  have hD : ContDiffOn ℝ ∞ (fun q => fderiv ℝ θ q) O := hθ.fderiv_of_isOpen hO (by simp)
  have hJ : ContDiffOn ℝ ∞ (jointReparamJet θ : ℝ × V × Y → _)
      {x : ℝ × V × Y | (x.1, x.2.1) ∈ O} :=
    hπ.contDiffOn.prodMk ((hθ.comp hπ.contDiffOn hmU).prodMk
      ((hD.comp hπ.contDiffOn hmU).prodMk (contDiff_snd.comp contDiff_snd).contDiffOn))
  exact ha.comp (hΦ.comp_contDiffOn hJ) fun x hx => hmap x hx

/-- Sums of `C^∞`-convergent sequences that are smooth only after a finite prefix. -/
private theorem lrgctv_add_eventually {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set X} (hU : IsOpen U)
    {f g : ℕ → X → G} {f₀ g₀ : X → G}
    (hf : MapCInfConvergenceOnCompacts U f f₀) (hg : MapCInfConvergenceOnCompacts U g g₀)
    (hfs : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) U) (hf₀s : ContDiffOn ℝ ∞ f₀ U)
    (hgs : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (g n) U) (hg₀s : ContDiffOn ℝ ∞ g₀ U) :
    MapCInfConvergenceOnCompacts U (fun n z => f n z + g n z) (fun z => f₀ z + g₀ z) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hfs.and hgs)
  have h := RicciFlow.Analysis.Compactness.mapCInfConvergence_add_on hU
    ((mapCInfConvergenceOnCompacts_shift_iff U f f₀ N).mpr hf)
    ((mapCInfConvergenceOnCompacts_shift_iff U g g₀ N).mpr hg)
    (fun n => (hN (n + N) (by omega)).1) hf₀s (fun n => (hN (n + N) (by omega)).2) hg₀s
  exact (mapCInfConvergenceOnCompacts_shift_iff U (fun n z => f n z + g n z) _ N).mp h

end Tools

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Transfer of the time vector** (`LimitRowGlueCenterTimeVectorStatement E`). See the module
docstring. -/
theorem limitRowGlueCenterTimeVector : LimitRowGlueCenterTimeVectorStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat κ hκ A D α c c' hc' K hK hKU p
  have hπc : Continuous (fun x : ℝ × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) => (x.1, x.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hπc' : Continuous (fun x : ℝ × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) => (x.1, x.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hU₀ : IsOpen (lrstChartRegion₀ c c' (A.dom α)) :=
    isOpen_lrstChartRegion₀ c c' (A.dom_open α)
  have hQ : IsCompact ((fun x : ℝ × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) => (x.1, x.2.1)) '' K) := hK.image hπc
  have hQU : (fun x : ℝ × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) => (x.1, x.2.1)) '' K ⊆
      lrstChartRegion₀ c c' (A.dom α) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hKU hx
  obtain ⟨O, hO, hQO, hOU, hOc⟩ := exists_open_between_and_isCompact_closure hQ hU₀ hQU
  obtain ⟨δ, hδ, hδU⟩ := hOc.exists_cthickening_subset_open hU₀ hOU
  -- the joint reads of the reparametrizations
  set θ : ℕ → ℝ × EuclideanSpace ℝ (Fin c.dim) → EuclideanSpace ℝ (Fin c.dim) :=
    fun k => lrgcRead (D.reparam α k) c c' with hθdef
  have hθconv : MapCInfConvergenceOnCompacts O θ Prod.snd := fun L hL hLO =>
    D.reparam_joint α c c' hc' L hL (hLO.trans (subset_closure.trans hOU))
  have hθsm : ∀ᶠ k in atTop, ∀ q ∈ closure O, ContDiffAt ℝ ∞ (θ k) q :=
    D.reparam_joint_smooth α c c' hc' (closure O) hOc hOU
  have hθc : ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (θ k) O :=
    hθsm.mono fun k hk q hq => (hk q (subset_closure hq)).contDiffWithinAt
  have hθ0 : ∀ᶠ k in atTop, ∀ q ∈ closure O, ‖θ k q - q.2‖ ≤ δ / 2 := by
    obtain ⟨k0, hk0⟩ := D.reparam_joint α c c' hc' (closure O) hOc hOU 0 (δ / 2)
      (by positivity)
    filter_upwards [eventually_ge_atTop k0] with k hk q hq
    have h0 := hk0 k hk 0 le_rfl q hq
    rw [mapDerivNorm, norm_iteratedFDeriv_zero] at h0
    exact h0
  have hthick : ∀ᶠ k in atTop, ∀ q ∈ O, (q.1, θ k q) ∈ thickening δ (closure O) :=
    hθ0.mono fun k hk q hq => by
      rw [mem_thickening_iff]
      refine ⟨q, subset_closure hq, ?_⟩
      rw [Prod.dist_eq, dist_self, dist_eq_norm]
      exact max_lt hδ (by linarith [hk q (subset_closure hq)])
  -- the local maps near the thickening, and honesty
  obtain ⟨O', hO', hLO', -, hevA⟩ := lrgtjc_joint_smooth_near A α c hc' hOc.cthickening hδU
  have hhon := lrgcjm_honest D α c c' hOc hOU
  have hac2 := lrgtjc_rowMetric_eventually_contDiffAt hlt hκ A α c hc' hOc.cthickening hδU
  have hac1 := lrgtjc_timeCoord_eventually_contDiffAt hlt hκ A α c hc' hOc.cthickening hδU
  -- the target regions of the jets
  set W1 : Set (ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim)) :=
    {x | (x.1, x.2.1) ∈ thickening δ (closure O)} with hW1def
  have hW1 : IsOpen W1 := isOpen_thickening.preimage hπc
  have hW1U : W1 ⊆ lrstChartRegion c c' (A.dom α) := fun x hx =>
    hδU (thickening_subset_cthickening δ _ hx)
  set W2 : Set (ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
    EuclideanSpace ℝ (Fin c.dim)) := {x | (x.1, x.2.1) ∈ thickening δ (closure O)} with hW2def
  have hW2 : IsOpen W2 := isOpen_thickening.preimage hπc'
  have hW2U : W2 ⊆ lrstChartRegion c c' (A.dom α) := fun x hx =>
    hδU (thickening_subset_cthickening δ _ hx)
  have ha1 : ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (lrstTimeCoord (Z (φ (κ k))).S.base.metric
      (Z (φ (κ k))).T (A.map α k) (Z (φ (κ k))).p c c') W1 :=
    hac1.mono fun k hk x hx =>
      (hk (x.1, x.2.1) (thickening_subset_cthickening δ _ hx) x.2.2).contDiffWithinAt
  have ha2 : ∀ᶠ k in atTop, ContDiffOn ℝ ∞ (lrstRowMetricCoord (Z (φ (κ k))).S.base.metric
      (Z (φ (κ k))).T (A.map α k) c c') W2 :=
    hac2.mono fun k hk x hx =>
      (hk (x.1, x.2.1) (thickening_subset_cthickening δ _ hx) x.2.2.1 x.2.2.2).contDiffWithinAt
  have ha2inf : ContDiffOn ℝ ∞ (lrstChartMetricCoord c c') W2 := fun x hx =>
    (lrgt_contDiffAt_chartMetricCoord c hc' (hW2U hx).1 (hW2U hx).2.1).contDiffWithinAt
  have hm1 : ∀ᶠ k in atTop, ∀ x : ℝ × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim), (x.1, x.2.1) ∈ O →
      lrgctvSlots (jointReparamJet (θ k) x) ∈ W1 :=
    hthick.mono fun k hk x hx => hk _ hx
  have hm2 : ∀ᶠ k in atTop, ∀ x : ℝ × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim), (x.1, x.2.1) ∈ O →
      lrgctvMixed (jointReparamJet (θ k) x) ∈ W2 :=
    hthick.mono fun k hk x hx => hk _ hx
  have hm1i : ∀ x : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim),
      (x.1, x.2.1) ∈ O → lrgctvSlots (jointReparamJet Prod.snd x) ∈ W1 := fun x hx => by
    rw [lrgctv_slots_snd]
    exact self_subset_thickening hδ _ (subset_closure hx)
  have hm2i : ∀ x : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim),
      (x.1, x.2.1) ∈ O → lrgctvMixed (jointReparamJet Prod.snd x) ∈ W2 := fun x hx => by
    rw [lrgctv_mixed_snd]
    exact self_subset_thickening hδ _ (subset_closure hx)
  have h1 := mapCInf_comp_jointReparamJet hO hW1 hθconv hθc lrgctv_contDiff_slots
    (a := fun k => lrstTimeCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T
      (A.map α k) (Z (φ (κ k))).p c c') (ainf := fun _ => 0)
    (fun L hL hLW => A.time_vector α c c' hc' L hL (hLW.trans hW1U)) ha1 contDiffOn_const
    hm1 hm1i
  have h2 := mapCInf_comp_jointReparamJet hO hW2 hθconv hθc lrgctv_contDiff_mixed
    (a := fun k => lrstRowMetricCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T
      (A.map α k) c c') (ainf := lrstChartMetricCoord c c')
    (fun L hL hLW => A.joint_metric α c c' hc' L hL (hLW.trans hW2U)) ha2 ha2inf hm2 hm2i
  have hUo : IsOpen {x : ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) |
      (x.1, x.2.1) ∈ O} := hO.preimage hπc
  have hsum := lrgctv_add_eventually hUo h1 h2
    ((hθc.and (ha1.and hm1)).mono fun k hk =>
      lrgctv_contDiffOn_jet hO hk.1 lrgctv_contDiff_slots hk.2.1 hk.2.2)
    contDiffOn_const
    ((hθc.and (ha2.and hm2)).mono fun k hk =>
      lrgctv_contDiffOn_jet hO hk.1 lrgctv_contDiff_mixed hk.2.1 hk.2.2)
    (lrgctv_contDiffOn_jet hO contDiffOn_snd lrgctv_contDiff_mixed ha2inf hm2i)
  refine (hsum.congr_eventually_germ ?_ ?_) K hK (fun x hx => hQO ⟨x, hx, rfl⟩) p
  · intro L _ hLU
    filter_upwards [hhon, hθsm, hthick, hevA] with k hk1 hk2 hk3 hk4 x hx
    filter_upwards [hUo.mem_nhds (hLU hx)] with y hy
    have hy' : (y.1, y.2.1) ∈ O := hy
    have hq1 : y.1 ∈ c.times := interior_subset (hOU (subset_closure hy')).1
    have hid : lrstRead (D.map k) (Z (φ (κ k))).p c c' =ᶠ[𝓝 (y.1, y.2.1)]
        fun q' => lrstRead (A.map α k) (Z (φ (κ k))).p c c' (q'.1, θ k q') := by
      filter_upwards [hO.mem_nhds hy'] with q' hq'
      exact hk1 q' (subset_closure hq')
    have hmem : (y.1, θ k (y.1, y.2.1)) ∈ O' :=
      hLO' (thickening_subset_cthickening δ _ (hk3 _ hy'))
    have hΨ' := ((hk4 _ hmem).contMDiffAt (hO'.mem_nhds hmem)).mdifferentiableAt (by simp)
    have hFd : DifferentiableAt ℝ (θ k) (y.1, y.2.1) :=
      (hk2 _ (subset_closure hy')).differentiableAt (by simp)
    have h := timeCoefficient_eq_comp
      ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + y.1)) hid hΨ' hFd y.2.2
    rw [fderiv_partial_snd_apply hFd, lrgctv_fderiv_partial_fst_apply hFd] at h
    change lrstTimeCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (D.map k)
        (Z (φ (κ k))).p c c' (y.1, y.2.1, y.2.2) =
      lrstTimeCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (A.map α k)
          (Z (φ (κ k))).p c c' (y.1, θ k (y.1, y.2.1), fderiv ℝ (θ k) (y.1, y.2.1) (0, y.2.2)) +
        lrstRowMetricCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (A.map α k) c c'
          (y.1, θ k (y.1, y.2.1), fderiv ℝ (θ k) (y.1, y.2.1) (1, 0),
            fderiv ℝ (θ k) (y.1, y.2.1) (0, y.2.2))
    rw [lrstRowMetricCoord_eq_read _ _ _ (Z (φ (κ k))).p c c' hq1]
    exact h
  · intro x _
    refine Eventually.of_forall fun y => ?_
    change (0 : ℝ) = 0 + lrstChartMetricCoord c c' (lrgctvMixed (jointReparamJet Prod.snd y))
    rw [lrgctv_mixed_snd]
    change (0 : ℝ) = 0 + (c.metric y.1).inner (c'.symm y.2.1)
      (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm y.2.1 0)
      (mfderiv (𝓡 c.dim) (𝓡 c.dim) c'.symm y.2.1 y.2.2)
    rw [ContinuousLinearMap.map_zero, ContinuousLinearMap.map_zero,
      zero_apply, zero_add]

end RicciFlow.Bamler.Structure
