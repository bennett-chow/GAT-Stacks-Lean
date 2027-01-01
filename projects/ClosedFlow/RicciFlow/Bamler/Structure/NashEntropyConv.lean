/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashEntropyConvGood
import RicciFlow.Bamler.Structure.NashFloorRow
import RicciFlow.Bamler.Structure.NashSupportRowIdentity
import RicciFlow.Bamler.Structure.Box210BoundsIdent
import RicciFlow.Bamler.Entropy.BasicProperties

/-! # Theorem 15.45 (a), primed: convergence of the pointed Nash entropies

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_NN_in_limit` (a) (l.5251),
proof l.5276–5302, along the whole given sequence.

`nashTransferEntropyConvergence'` proves `NashTransferEntropyConvergenceStatement' E`
(`NashSupportRowPrime.lean`). The limit side is the general-setting port of the Subsection 2.3
proof (`tendsto_limitPointedNash_of_rowBounds`, `NashEntropyConvGood.lean`). The row side:

* `nashBaseBounds_restrictSupport_of_kernelPotential_modelChange`: on an `E`-modelled pole
  support pair restricted to an order-connected `X ⊆ D`, the smooth bounds `f ≥ -B` and
  `∫ e^{f/2} dν ≤ B` on the potential `f = kernelPotential` give `NashBaseBounds` for the
  intrinsic integrand (Bamler III, l.4531–4539); the chart is the identity chart of the flow read
  in `ℝ^{dim E}`, as in `limitPointedNash_restrictSupport_eq_pointedNashEntropy_modelChange`.
* `NashSupportRow'.eventually_nashFloor`: along row points converging within the correspondence,
  one floor `𝒩_{x_k, t_k}(τ) ≥ -Y` for every fixed `τ` with `t_∞ - τ` a limit time: the uniform
  small-scale floor `nashSupportRowUniformNashFloor` at `σ = min(δ, τ)` and the two-scale bound
  (Bamler I, Proposition 5.2) from `σ` to `τ` under `R ≥ -n/(2c)` (`Lem_lower_scal`).
* `NashSupportRow'.eventually_nashBaseBounds`: `NashBaseBounds` at the row points with one
  constant, by `kernelPotential_bounds_of_nashFloor` (`Prop_L_infty_HK_bound`,
  `Prop_int_ealphaf`).

The rows' intrinsic entropies are the smooth ones
(`NashSupportRow.limitPointedNash_eq_of_restrict`).
`Thm214Nash` is not used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Geometry.ModelChange
open _root_.Bamler _root_.Bamler.SmoothFlow _root_.Bamler.MetricFlow _root_.Bamler.MetricFlowPair
open _root_.Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.HeatKernelBootstrap
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal NNReal
universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

section ModelChange

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M} {K : KernelFunction M} {D X : Set ℝ}

attribute [local instance] borelOf

/-- **`NashBaseBounds` on `E`-modelled pole support rows, restricted, from the smooth bounds.**
Under the hypotheses of `limitPointedNash_restrictSupport_eq_pointedNashEntropy_modelChange`,
the bounds `f ≥ -B` on `M` and `∫ e^{f/2} dν_{z; 𝔱(z) - τ} ≤ B` for the smooth potential `f`
give `NashBaseBounds` for the intrinsic integrand with the same `B`. -/
theorem nashBaseBounds_restrictSupport_of_kernelPotential_modelChange
    (hD : D.OrdConnected) (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g D)
    (hK : IsEvolvingHeatKernelOn g D K) {T : ℝ} (hT : IsGreatest D T) (x₀ : M) (hX : X ⊆ D)
    (hXo : X.OrdConnected)
    (z : ((poleSupportPair hD hflow hK hT x₀).flow.restrict hX).SpaceTime)
    {τ : ℝ} (hτ : 0 < τ) (hs : (z.time : ℝ) - τ ∈ X)
    (hbelow : ∃ s₀ ∈ X, s₀ < (z.time : ℝ) - τ) (B : ℝ)
    (hlow : ∀ y, -B ≤ kernelPotential g K ((z.time : ℝ) - τ) z.time z.point.val y)
    (hint : ∫ y, Real.exp (kernelPotential g K ((z.time : ℝ) - τ) z.time z.point.val y / 2)
        ∂conjugateKernelMeasure g K z.time z.point.val ((z.time : ℝ) - τ) ≤ B) :
    NashBaseBounds ((poleSupportPair hD hflow hK hT x₀).flow.restrict hX)
      (Module.finrank ℝ E) z τ ⟨hτ, hs⟩ B := by
  obtain ⟨s₀, hs₀, hs₀s⟩ := hbelow
  have hlt : (z.time : ℝ) - τ < z.time := sub_lt_self _ hτ
  have hzT : (z.time : ℝ) ≤ T := hT.2 (hX z.time.2)
  have hs₀T : s₀ < T := hs₀s.trans (hlt.trans_le hzT)
  obtain ⟨hJc, hJl, hopen, hleft⟩ := window_properties hXo (T := T) hs₀
  have hJX : X ∩ Ioo s₀ T ⊆ X := inter_subset_left
  have hJD : X ∩ Ioo s₀ T ⊆ D := hJX.trans hX
  have hIcc : Icc s₀ T ⊆ D := hD.out (hX hs₀) hT.1
  have hJI : X ∩ Ioo s₀ T ⊆ Icc s₀ T := fun r hr => Ioo_subset_Icc_self hr.2
  have hsJ : (z.time : ℝ) - τ ∈ X ∩ Ioo s₀ T := ⟨hs, hs₀s, hlt.trans_le hzT⟩
  have hflowI := hflow.mono hIcc
  have hflowE := hflow.mono hJD
  have hKE := hK.mono hJD
  have hflowR : RicciFlow.Geometry.Flow.IsRicciFlowOn (fun t => modelChangedMetric (g t))
      (X ∩ Ioo s₀ T) :=
    (isRicciFlowOn_modelChanged hs₀T hflowI).mono hJI
  have hKR : IsEvolvingHeatKernelOn (fun t => modelChangedMetric (g t)) (X ∩ Ioo s₀ T)
      (K : KernelFunction (ModelChanged E M)) :=
    (isEvolvingHeatKernelOn_modelChanged (hK.mono hIcc) hflowI.metric_local_extension).mono hJI
  let c : ((metricFlowOfRicciFlowOn hD hflow hK).restrict hJD).RegularChart :=
    (regularChartOfRicciFlowOn hJc hJl hflowR hKR).mapFlowIsometry
      (modelChangeFlowIsometry hJc hflowE hKE hflowR hKR)
  have hcn : c.times ∈ 𝓝[X] ((z.time : ℝ) - τ) :=
    inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hsJ.2.1 hsJ.2.2))
  have hacc : IsLeftAccumulationTime X ((z.time : ℝ) - τ) :=
    MetricFlow.isLeftAccumulationTime_of_ordConnected hXo ⟨_, hs⟩ ⟨⟨s₀, hs₀⟩, hs₀s⟩
  have hfull : ∀ t : (X ∩ Ioo s₀ T : Set ℝ),
      ((((metricFlowOfRicciFlowOn hD hflow hK).conjugateHeatKernelOfGreatest hT x₀).probability
        ⟨t, hJD t.2⟩ :
      Measure ((metricFlowOfRicciFlowOn hD hflow hK).Slice ⟨t, hJD t.2⟩))).support = univ := by
    intro t
    have htT : (⟨t, hJD t.2⟩ : D) < ⟨T, hT.1⟩ := show (t : ℝ) < T from t.2.2.2
    rw [MetricFlow.ConjugateHeatFlow.support_eq_sliceSupport _ _ _ ⟨T, hT.1⟩ htT]
    unfold metricFlowOfRicciFlowOn
    exact sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ _ _ _ _ htT
  have hKxy := hK _ _ hlt (hD.out (hX hs) (hX z.time.2))
  have hcont : Continuous fun p : M => K z.point.val z.time p ((z.time : ℝ) - τ) :=
    (continuous_of_kernelSmoothOn hKxy.smooth le_rfl hlt le_rfl).comp
      (continuous_const.prodMk continuous_id)
  have hpos : ∀ p : M, 0 < K z.point.val z.time p ((z.time : ℝ) - τ) := fun p =>
    hKxy.positive _ _ le_rfl hlt le_rfl z.point.val p
  have hvol := sliceVolume_modelChanged g ((z.time : ℝ) - τ)
  have hdens : Measure.comap (c.slice ⟨_, hsJ⟩)
      ((metricFlowOfRicciFlowOn hD hflow hK).kernel ⟨_, hX hs⟩ ⟨z.time, hX z.time.2⟩
        (sub_le_self _ hτ.le) z.point.val) =
      (riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric ((z.time : ℝ) - τ))).withDensity
        fun p => ENNReal.ofReal (K z.point.val z.time p ((z.time : ℝ) - τ)) := by
    refine (Measure.comap_id _).trans ?_
    refine (metricFlowOfRicciFlowOn_kernel hD hflow hK
      (show (⟨(z.time : ℝ) - τ, hX hs⟩ : D) ≤ ⟨z.time, hX z.time.2⟩ from hlt.le)
      z.point.val).trans ?_
    refine (ite_eq_right_iff.2 fun h => absurd h hlt.ne).trans ?_
    exact congrArg (fun m => m.withDensity
      fun p => ENNReal.ofReal (K z.point.val z.time p ((z.time : ℝ) - τ))) hvol.symm
  have hcm : conjugateKernelMeasure g K z.time z.point.val ((z.time : ℝ) - τ) =
      (sliceVolume (fun s => modelChangedMetric (g s)) ((z.time : ℝ) - τ)).withDensity
        (fun y => ENNReal.ofReal (K z.point.val z.time y ((z.time : ℝ) - τ))) := by
    rw [hvol]
    exact conjugateKernelMeasure_of_lt g K hlt _
  rw [hcm] at hint
  simp only [kernelPotential, sub_sub_cancel] at hlow hint
  exact nashBaseBounds_restrictSupport_of_regularChart _ hX hXo hJX hopen hleft hfull c
    (Module.finrank ℝ E) z hτ hs hacc hsJ hcn (fun y => ⟨y, rfl⟩)
    (inferInstanceAs (CompactSpace M)) hcont hpos hdens B hlow hint

/-- The restriction branch, with `P` a free variable: `NashBaseBounds` on `P` from the smooth
bounds, through `P = (support pair)|_I` and the point clause. -/
theorem nashBaseBounds_of_restrict_of_kernelPotential (hD : D.OrdConnected)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g D) (hK : IsEvolvingHeatKernelOn g D K)
    {T : ℝ} (hT : IsGreatest D T) (x₀ : M) {I : Set ℝ} (hID : I ⊆ D)
    (P : MetricFlowPair.{u} I)
    (hP : P = (poleSupportPair hD hflow hK hT x₀).restrict hID)
    (pt : P.flow.SpaceTime → M) (hpt : ∀ (z : P.flow.SpaceTime)
      (z' : ((poleSupportPair hD hflow hK hT x₀).restrict hID).flow.SpaceTime),
      HEq z z' → pt z = z'.point.val)
    (hPo : P.times.OrdConnected) (z : P.flow.SpaceTime) {τ : ℝ} (hτ : 0 < τ)
    (hs : (z.time : ℝ) - τ ∈ P.times) (hbelow : ∃ s ∈ P.times, s < (z.time : ℝ) - τ) (B : ℝ)
    (hlow : ∀ y, -B ≤ kernelPotential g K ((z.time : ℝ) - τ) z.time (pt z) y)
    (hint : ∫ y, Real.exp (kernelPotential g K ((z.time : ℝ) - τ) z.time (pt z) y / 2)
        ∂conjugateKernelMeasure g K z.time (pt z) ((z.time : ℝ) - τ) ≤ B) :
    NashBaseBounds P.flow (Module.finrank ℝ E) z τ ⟨hτ, hs⟩ B := by
  subst hP
  rw [hpt z z HEq.rfl] at hlow hint
  exact nashBaseBounds_restrictSupport_of_kernelPotential_modelChange hD hflow hK hT x₀
    inter_subset_right hPo z hτ hs hbelow B hlow hint

end ModelChange

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A} {W : Set ℝ}

/-- **The uniform bounds at the row points** (Bamler III, l.5283–5291). Along row points
converging within the correspondence, for `τ > 0` with `t_∞ - τ` a limit time, there is one
`B ≥ 0` with `NashBaseBounds` at `x_k` for all large `k`. -/
theorem NashSupportRow'.eventually_nashBaseBounds
    (hS : Setting P C W (bamlerHn (Module.finrank ℝ E))) {τ₀ Y₀ : ℝ} (hτ₀ : 0 < τ₀)
    (ρ : ∀ k, NashSupportRow'.{u} E τ₀ Y₀ (P (some k))) (hTop : ∃ T : ℝ, ∀ k, (ρ k).top ≤ T)
    (X : ∀ o, (P o).flow.SpaceTime)
    (hconv : C.PointConvergesWithin (fun o => (X o).time) (fun o => (X o).point) W)
    (τ : ℝ) (hτ : 0 < τ) (hbase : ((X none).time : ℝ) - τ ∈ (P none).times) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop,
      ∀ hk : 0 < τ ∧ (((X (some k)).time : ℝ) - τ ∈ (P (some k)).times),
        NashBaseBounds (P (some k)).flow (Module.finrank ℝ E) (X (some k)) τ hk B := by
  obtain ⟨δ, hδ, B₀, hB₀⟩ := nashSupportRowUniformNashFloor P C W hS τ₀ Y₀ hτ₀ ρ hTop X hconv
  set σ : ℝ := min δ τ with hσdef
  have hσ : 0 < σ := lt_min hδ hτ
  have hσδ : σ ≤ δ := min_le_left _ _
  have hστ : σ ≤ τ := min_le_right _ _
  have hsq : Real.sqrt σ ^ 2 = σ := Real.sq_sqrt hσ.le
  have hfl := hB₀ (Real.sqrt σ) (Real.sqrt_pos.2 hσ) (by rw [hsq]; exact hσδ)
  obtain ⟨a, ha, has⟩ := hS.leftOpen none _ ((P none).subset hbase)
  set c : ℝ := (((X none).time : ℝ) - τ - a) / 2 with hcdef
  have hc : 0 < c := by rw [hcdef]; linarith
  have hTt : Tendsto (fun k => (((X (some k)).time : ℝ))) atTop (𝓝 ((X none).time : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  have haa : Icc a a ⊆ I none := by
    intro y hy
    rw [le_antisymm hy.2 hy.1]
    exact ha
  have hev_a : ∀ᶠ k in atTop, a ∈ I (some k) :=
    (hS.converges a a haa).2.1.mono fun k hk => hk.1 (left_mem_Icc.2 le_rfl)
  have hev_room : ∀ᶠ k in atTop, a + c ≤ ((X (some k)).time : ℝ) - τ := by
    have hlt : a + c < ((X none).time : ℝ) - τ := by rw [hcdef]; linarith
    filter_upwards [(hTt.sub_const τ).eventually (lt_mem_nhds hlt)] with k hk
    exact hk.le
  set nn : ℝ := (Module.finrank ℝ E : ℝ) with hnn
  set Rmin : ℝ := -nn / (2 * c) with hRmin
  set Y : ℝ := B₀ + nn / 2 * Real.log (τ / σ * (1 - 2 * Rmin / nn * (τ - σ))) with hY
  set B1 : ℝ := Real.log (kernelBound (Module.finrank ℝ E) (nn / (2 * c) * τ)) + Y +
    nn / 2 * Real.log (4 * Real.pi) with hB1
  set B2 : ℝ := Real.exp ((nn + τ * (nn / (2 * c))) * (1 / 2)) with hB2
  set B : ℝ := max (max B1 B2) 0 with hB
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB1B : B1 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB2B : B2 ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨B, hB0, ?_⟩
  filter_upwards [hfl, hev_a, hev_room] with k hYk hak hroom
  intro hk
  rw [hsq] at hYk
  set tk : ℝ := ((X (some k)).time : ℝ) with htk
  have htkD : tk ∈ (ρ k).D :=
    (ρ k).ambient_subset ((P (some k)).subset (X (some k)).time.2)
  have haD : a ∈ (ρ k).D := (ρ k).ambient_subset hak
  have hwin : Icc a tk ⊆ (ρ k).D := (ρ k).ordConnected.out haD htkD
  have hatk : a < tk := by linarith
  have hP := pointedNashBasicProperties_on_interval (ρ k).isRicciFlowOn (ρ k).isKernel hatk hwin
    ((ρ k).point (X (some k)))
  have hR : ∀ s ∈ Icc (tk - τ) (tk - σ), ∀ y,
      Rmin ≤ metricScalarAt ((ρ k).metric s) y := fun s hs y =>
    scalar_ge_of_past_room (ρ k).isRicciFlowOn hc (by linarith [hs.1])
      (fun r hr => hwin ⟨hr.1, by linarith [hr.2, hs.2]⟩) y
  obtain ⟨-, h2, -⟩ := hP.two_scale σ τ Rmin hσ hστ (by linarith) hR
  have hN : -Y ≤ pointedNashEntropy (ρ k).metric (ρ k).kernel (tk - τ) tk
      ((ρ k).point (X (some k))) := by
    rw [hY]
    linarith
  obtain ⟨h1, h2'⟩ := kernelPotential_bounds_of_nashFloor (ρ k).isRicciFlowOn (ρ k).isKernel hc
    hroom (sub_lt_self _ hτ) hwin ((ρ k).point (X (some k))) hN
  simp only [sub_sub_cancel] at h1 h2'
  exact nashBaseBounds_of_restrict_of_kernelPotential (ρ k).ordConnected (ρ k).isRicciFlowOn
    (ρ k).isKernel (ρ k).isGreatest (ρ k).pole (ρ k).ambient_subset (P (some k))
    (ρ k).realize.1 (ρ k).point (ρ k).realize.2 (hS.ordConnected_times (some k)) (X (some k))
    hτ hk.2 ((hS.ordConnected_leftOpen_times (some k)).2 _ hk.2) B
    (fun y => (neg_le_neg hB1B).trans (h1 y)) (h2'.trans hB2B)

variable (E) in
/-- **Theorem 15.45 (a), primed** (Bamler III `Thm_NN_in_limit` (a), l.5251, proof
l.5276–5302): `NashTransferEntropyConvergenceStatement' E`. The rows satisfy `NashBaseBounds`
with one constant (`NashSupportRow'.eventually_nashBaseBounds`), so the intrinsic entropies
converge (`tendsto_limitPointedNash_of_rowBounds`); eventually `t_k - r²` is a row time with
room below, where the intrinsic and smooth entropies agree
(`NashSupportRow.limitPointedNash_eq_of_restrict`). No subsequence is taken. -/
theorem nashTransferEntropyConvergence' : NashTransferEntropyConvergenceStatement'.{u} E := by
  intro I P A C W hS hIn τ₀ Y₀ hτ₀ ρ hTop X r hr hbase hconv hnull
  obtain ⟨B, hB0, hrow⟩ := NashSupportRow'.eventually_nashBaseBounds hS hτ₀ ρ hTop X hconv
    (r ^ 2) (pow_pos hr 2) hbase
  have hT := tendsto_limitPointedNash_of_rowBounds hS hIn (Module.finrank ℝ E) X hconv (r ^ 2)
    (pow_pos hr 2) hbase hnull B hB0 hrow
  refine hT.congr' ?_
  have hTt : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 ((X none).time : ℝ)) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  filter_upwards [eventually_sub_sq_mem_times hS X hbase hTt (sq_nonneg r)] with k hk
  exact NashSupportRow.limitPointedNash_eq_of_restrict (ρ k).ordConnected (ρ k).isRicciFlowOn
    (ρ k).isKernel (ρ k).isGreatest (ρ k).pole (ρ k).ambient_subset (P (some k))
    (ρ k).realize.1 (ρ k).point (ρ k).realize.2 (hS.ordConnected_times (some k)) (X (some k))
    (pow_pos hr 2) hk.1 hk.2

end RicciFlow.Bamler.Structure
