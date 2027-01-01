/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowSliceTimeProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowSliceChartCaptureProof
import RicciFlow.Bamler.Structure.AlmostConeSliceEquicontinuityProof
import RicciFlow.Bamler.Structure.CentredBaseKernelTimeEquicontinuityRow
import RicciFlow.Bamler.Structure.ChartCoresAssembly

/-! # Captured time jets of the kernel and the splitting maps, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753);
Bamler II, arXiv:2009.03244v2, Theorem 9.31 (smooth convergence on the regular part).

`weakBckwdsDevRowCapturedTimeJet'` proves the shared child
`WeakBckwdsDevRowCapturedTimeJetStatement'` (`WeakBckwdsDevRowSliceTimeProof.lean`), with no
children; hence the hDevWA leaves KDTime (`weakBckwdsDevRowRadialKernelDefectTimeShiftSmall'`)
and LapTime (`weakBckwdsDevRowSplitLapTimeShiftSmallAtRegular'`) are proved.

* `EventuallyUniformlySmoothOn.exists_time_jet`: a uniformly smooth family on an open
  `W ⊇ [-b, b] × Q` (`Q` compact) is eventually bounded on `[-b, b] × Q`, together with its
  `σ`-derivative, and both are uniformly Lipschitz in `σ` there.
* `LimitRow.hasDerivAt_kernel_shift`: `∂_σ K(x, T + t + σ) = kernelRate x (t + σ)` inside the
  slab (`IsEvolvingHeatKernel.adjoint_hasDerivAt`).
* The assembly: the capture `weakBckwdsDevRowSliceChartCapture'` (J08); a further subsequence
  along which the captured points `wᵢ ∈ Q` converge to `w*` (`N` is metrizable); the chart at
  `w*` and a closed ball in its target; `SliceConvergence.chart_spacetime_data` on the split rows
  (`splitSlice`, `splitRow_split`) with the proved cores; the jets on `[-ρ/2, ρ/2] × B`.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis, no `ℛ = ℛ*`; neither
`LemWeakBckwdsPseudo`, D, D-K, K1, WC1/WC2, SC, FX, PW-* nor any hDevWA closer is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.ParabolicInterior
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## Generic time jets of a uniformly smooth family -/

section Generic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Time jets of a uniformly smooth family.** On `[-b, b] × Q` inside the open set `W`
(`Q` compact), eventually the family and its `σ`-derivative are bounded by `A` and are
`A`-Lipschitz in `σ`. -/
theorem EventuallyUniformlySmoothOn.exists_time_jet {W : Set (ℝ × V)} (hW : IsOpen W)
    {H : ℕ → ℝ × V → ℝ} (h : EventuallyUniformlySmoothOn W H) {b : ℝ} {Q : Set V}
    (hQ : IsCompact Q) (hbQ : Icc (-b) b ×ˢ Q ⊆ W) :
    ∃ A : ℝ, ∀ᶠ n in atTop, ∀ σ ∈ Icc (-b) b, ∀ σ' ∈ Icc (-b) b, ∀ w ∈ Q,
      |H n (σ, w)| ≤ A ∧ |fderiv ℝ (H n) (σ, w) ((1 : ℝ), (0 : V))| ≤ A ∧
      |H n (σ, w) - H n (σ', w)| ≤ A * |σ - σ'| ∧
      |fderiv ℝ (H n) (σ, w) ((1 : ℝ), (0 : V)) -
        fderiv ℝ (H n) (σ', w) ((1 : ℝ), (0 : V))| ≤ A * |σ - σ'| := by
  have hS : IsCompact (Icc (-b) b ×ˢ Q) := isCompact_Icc.prod hQ
  have hd := EventuallyUniformlySmoothOn.fderiv_apply hW h ((1 : ℝ), (0 : V))
  obtain ⟨C₀, hC₀⟩ := h.2 _ hS hbQ 0
  obtain ⟨D₀, hD₀⟩ := hd.2 _ hS hbQ 0
  obtain ⟨C₁, hC₁⟩ := EventuallyUniformlySmoothOn.exists_time_lipschitz_two hW h hQ hbQ
  obtain ⟨D₁, hD₁⟩ := EventuallyUniformlySmoothOn.exists_time_lipschitz_two hW hd hQ hbQ
  refine ⟨|C₀| + |D₀| + |C₁| + |D₁|, ?_⟩
  filter_upwards [hC₀, hD₀, hC₁, hD₁] with m h0 h0' h1 h1' σ hσ σ' hσ' w hw
  have hA0 : |C₀| ≤ |C₀| + |D₀| + |C₁| + |D₁| := by
    linarith [abs_nonneg D₀, abs_nonneg C₁, abs_nonneg D₁]
  have hA0' : |D₀| ≤ |C₀| + |D₀| + |C₁| + |D₁| := by
    linarith [abs_nonneg C₀, abs_nonneg C₁, abs_nonneg D₁]
  have hA1 : C₁ ≤ |C₀| + |D₀| + |C₁| + |D₁| := by
    linarith [le_abs_self C₁, abs_nonneg C₀, abs_nonneg D₀, abs_nonneg D₁]
  have hA1' : D₁ ≤ |C₀| + |D₀| + |C₁| + |D₁| := by
    linarith [le_abs_self D₁, abs_nonneg C₀, abs_nonneg D₀, abs_nonneg C₁]
  have e0 := h0 (σ, w) ⟨hσ, hw⟩
  have e0' := h0' (σ, w) ⟨hσ, hw⟩
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at e0 e0'
  refine ⟨e0.trans ((le_abs_self _).trans hA0), e0'.trans ((le_abs_self _).trans hA0'),
    (h1 σ hσ σ' hσ' w hw).trans (mul_le_mul_of_nonneg_right hA1 (abs_nonneg _)),
    (h1' σ hσ σ' hσ' w hw).trans (mul_le_mul_of_nonneg_right hA1' (abs_nonneg _))⟩

/-- The `σ`-direction derivative of a differentiable function of `(σ, w)` is the derivative of
its `σ`-slice. -/
theorem fderiv_apply_one_zero_eq_deriv {G : ℝ × V → ℝ} {q : ℝ × V}
    (hd : DifferentiableAt ℝ G q) :
    fderiv ℝ G q ((1 : ℝ), (0 : V)) = deriv (fun s => G (s, q.2)) q.1 := by
  have h2 : HasDerivAt (fun s => G (s, q.2)) (fderiv ℝ G q ((1 : ℝ), (0 : V))) q.1 :=
    hd.hasFDerivAt.comp_hasDerivAt q.1 ((hasDerivAt_id' q.1).prodMk (hasDerivAt_const q.1 q.2))
  exact h2.deriv.symm

end Generic

/-! ## The kernel rate as a `σ`-derivative -/

namespace LimitRow

variable {Y : ℝ}

/-- **The kernel rate is the time derivative of the pole kernel** at `T + t + σ`, inside the
slab: `∂_σ K(x, T + t + σ) = kernelRate x (t + σ)`. -/
theorem hasDerivAt_kernel_shift (Z : LimitRow.{u} E Y) (x : Z.M) {t σ : ℝ}
    (hlo : splittingStart Z.T Z.tolerance 1 < Z.T + t + σ) (hhi : t + σ < 0) :
    HasDerivAt (fun s => Z.K Z.p Z.T x (Z.T + t + s)) (Z.kernelRate x (t + σ)) σ := by
  have hK := Z.kernel _ _ Z.start_lt Z.window
  have hd : HasDerivAt (fun w => Z.K Z.p Z.T x (Z.T + w)) (Z.kernelRate x (t + σ)) (t + σ) :=
    (hK.adjoint_hasDerivAt (r := Z.T + (t + σ)) ⟨by rw [← add_assoc]; exact hlo, by linarith⟩
      le_rfl Z.p x).comp_const_add Z.T (t + σ)
  have h2 := hd.comp_const_add t σ
  simpa only [add_assoc] using h2

end LimitRow

/-! ## The shared child, proved -/

/-- **Captured time jets of the kernel and the splitting maps**
(`WeakBckwdsDevRowCapturedTimeJetStatement'`; see the module docstring). -/
theorem weakBckwdsDevRowCapturedTimeJet' : WeakBckwdsDevRowCapturedTimeJetStatement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat z hz κ p hκ
    hconv v hv μ hμ
  obtain ⟨ν, hν, d, N, _, _, _, _, _, g, hd, Lc, Q, hQ, hc⟩ :=
    weakBckwdsDevRowSliceChartCapture' n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS
      hI hIn hcompat z hz κ p hκ hconv μ hμ
  have : LocallyCompactSpace N :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin d)) N
  have := Manifold.metrizableSpace (𝓡 d) N
  have htz0 : ((z : R.flow.SpaceTime).time : ℝ) < 0 := hz.2
  -- the captured points
  obtain ⟨i₀, w₀, -, -⟩ := hc.exists
  have hpick : ∀ i, ∃ w : N, (∃ w' ∈ Q, p (μ (ν i)) = Lc.chart i w') →
      w ∈ Q ∧ p (μ (ν i)) = Lc.chart i w := by
    intro i
    by_cases hh : ∃ w' ∈ Q, p (μ (ν i)) = Lc.chart i w'
    · obtain ⟨w', hw', e⟩ := hh
      exact ⟨w', fun _ => ⟨hw', e⟩⟩
    · exact ⟨w₀, fun h' => absurd h' hh⟩
  choose ws hws using hpick
  have hwsev : ∀ᶠ i in atTop, ws i ∈ Q ∧ p (μ (ν i)) = Lc.chart i (ws i) :=
    hc.mono fun i hi => hws i hi
  obtain ⟨wst, -, ms, hms, hwlim⟩ := hQ.tendsto_subseq' (hwsev.mono fun i hi => hi.1).frequently
  -- the chart at the limit point and a closed ball in its target
  set c := chartAt (EuclideanSpace ℝ (Fin d)) wst with hcdef
  obtain ⟨r, hr, hrt, -⟩ := exists_chart_closedBall_subset (d := d) isOpen_univ (mem_univ wst)
  have hUc : closure (Metric.ball (c wst) r) = Metric.closedBall (c wst) r :=
    closure_ball _ hr.ne'
  -- the space-time chart data on the split rows
  set h' := h.comp (L.strictMono.comp hξ).tendsto_atTop with hh'
  obtain ⟨ρ, hρ, hρt, hband, -, -, hKs, ⟨c₀, hc₀, hfloor⟩, hYs⟩ :=
    (h'.splitSlice Lc).chart_spacetime_data (parabolicInteriorChartBound E)
      (parabolicInteriorChartBoundConjugate E) (ricciFlowChartMetricFamilyBound E)
      (y := fun i => y (L.subsequence (ξ i)))
      (h'.splitRow_tolerance_tendsto hD) (h'.splitRow_split hD)
      (hlim.1.comp (hκ.comp (hμ.comp hν))) htz0 hd (chart_mem_atlas _ wst) Metric.isOpen_ball
      (by rw [hUc]; exact isCompact_closedBall _ _) (by rw [hUc]; exact hrt)
  -- jets on `[-ρ/2, ρ/2] × B`
  set b : ℝ := ρ / 2 with hbdef
  have hb : 0 < b := half_pos hρ
  have hWo : IsOpen (Ioo (-ρ) ρ ×ˢ Metric.ball (c wst) r) := isOpen_Ioo.prod Metric.isOpen_ball
  have hbB : Icc (-b) b ×ˢ Metric.closedBall (c wst) (r / 2) ⊆
      Ioo (-ρ) ρ ×ˢ Metric.ball (c wst) r :=
    prod_mono (Icc_subset_Ioo (by linarith) (by linarith))
      (Metric.closedBall_subset_ball (half_lt_self hr))
  obtain ⟨AK, hAK⟩ := EventuallyUniformlySmoothOn.exists_time_jet hWo hKs
    (isCompact_closedBall _ _) hbB
  choose Ay hAy using fun a => EventuallyUniformlySmoothOn.exists_time_jet hWo (hYs a)
    (isCompact_closedBall _ _) hbB
  set A : ℝ := |AK| + ∑ a, |Ay a| with hAdef
  have hAK' : AK ≤ A := (le_abs_self _).trans (le_add_of_nonneg_right
    (Finset.sum_nonneg fun a _ => abs_nonneg _))
  have hAy' : ∀ a, Ay a ≤ A := fun a => (le_abs_self _).trans ((Finset.single_le_sum
    (f := fun a => |Ay a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a)).trans
      (le_add_of_nonneg_left (abs_nonneg _)))
  refine ⟨ν ∘ ms, hν.comp hms, c₀, A, hc₀, ?_⟩
  have hmst := hms.tendsto_atTop
  have hidx : Tendsto (fun k => μ (ν (ms k))) atTop atTop :=
    hμ.tendsto_atTop.comp (hν.tendsto_atTop.comp hmst)
  have hvb : ∀ᶠ k in atTop,
      v (μ (ν (ms k))) - ((z : R.flow.SpaceTime).time : ℝ) ∈ Icc (-b) b := by
    have h1 : Tendsto (fun k => v (μ (ν (ms k))) - ((z : R.flow.SpaceTime).time : ℝ)) atTop
        (𝓝 0) := by
      have := (hv.comp hidx).sub_const ((z : R.flow.SpaceTime).time : ℝ)
      simpa using this
    exact h1.eventually (Icc_mem_nhds (by linarith) hb)
  have hsrc : ∀ᶠ k in atTop, ws (ms k) ∈ c.source :=
    hwlim (c.open_source.mem_nhds (mem_chart_source _ wst))
  have hball : ∀ᶠ k in atTop, c (ws (ms k)) ∈ Metric.closedBall (c wst) (r / 2) :=
    ((c.continuousAt (mem_chart_source _ wst)).tendsto.comp hwlim)
      (Metric.closedBall_mem_nhds _ (half_pos hr))
  filter_upwards [hmst.eventually hwsev, hsrc, hball, hvb, hmst.eventually hAK,
    hmst.eventually (eventually_all.2 hAy), hmst.eventually hfloor, hmst.eventually hband,
    hmst.eventually hKs.1, hmst.eventually (eventually_all.2 fun a => (hYs a).1)]
    with k hk1 hk2 hk3 hk4 hk5 hk6 hk7 hk8 hk9 hk10
  obtain ⟨-, hpk⟩ := hk1
  have hx : p (μ (ν (ms k))) = Lc.chart (ms k) (c.symm (c (ws (ms k)))) := by
    rw [c.left_inv hk2]; exact hpk
  set w := c (ws (ms k)) with hwdef
  set Z := h'.splitRow hD (φ (κ (μ (ν (ms k))))) with hZ
  set x := Lc.chart (ms k) (c.symm w) with hxdef
  set y' := y (L.subsequence (ξ (φ (κ (μ (ν (ms k))))))) with hy'
  obtain ⟨σ₁, hσ₁e⟩ : ∃ s, s = v (μ (ν (ms k))) - ((z : R.flow.SpaceTime).time : ℝ) :=
    ⟨_, rfl⟩
  have hσ₁ : σ₁ ∈ Icc (-b) b := hσ₁e ▸ hk4
  have hbρ : b < ρ := by rw [hbdef]; linarith
  have hb4 : b ≤ -((z : R.flow.SpaceTime).time : ℝ) / 4 := by rw [hbdef]; linarith
  have h0 : (0 : ℝ) ∈ Icc (-b) b := ⟨by linarith, hb.le⟩
  have hW : ∀ σ ∈ Icc (-b) b, (σ, w) ∈ Ioo (-ρ) ρ ×ˢ Metric.ball (c wst) r :=
    fun σ hσ => hbB ⟨hσ, hk3⟩
  have hk8' : Icc (Z.T + ((z : R.flow.SpaceTime).time : ℝ) - ρ)
      (Z.T + ((z : R.flow.SpaceTime).time : ℝ) + ρ) ⊆
      Ioo (splittingStart Z.T Z.tolerance 1) (splittingEnd Z.T Z.tolerance 1) := hk8
  have hlo : ∀ σ ∈ Icc (-b) b,
      splittingStart Z.T Z.tolerance 1 < Z.T + ((z : R.flow.SpaceTime).time : ℝ) + σ :=
    fun σ hσ => (hk8' ⟨by linarith [hσ.1], by linarith [hσ.2]⟩).1
  have hhi : ∀ σ ∈ Icc (-b) b, ((z : R.flow.SpaceTime).time : ℝ) + σ < 0 :=
    fun σ hσ => by linarith [hσ.2]
  have e1 : Z.T + ((z : R.flow.SpaceTime).time : ℝ) + σ₁ = Z.T + v (μ (ν (ms k))) := by
    rw [hσ₁e]; ring
  have e2 : ((z : R.flow.SpaceTime).time : ℝ) + σ₁ = v (μ (ν (ms k))) := by rw [hσ₁e]; ring
  have e3 : |σ₁ - 0| = |v (μ (ν (ms k))) - ((z : R.flow.SpaceTime).time : ℝ)| := by
    rw [hσ₁e, sub_zero]
  -- the `σ`-derivatives
  have hKd : ∀ σ ∈ Icc (-b) b,
      fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
        Z.K Z.p Z.T (Lc.chart (ms k) (c.symm q.2))
          (Z.T + ((z : R.flow.SpaceTime).time : ℝ) + q.1)) (σ, w) ((1 : ℝ), 0) =
        Z.kernelRate x (((z : R.flow.SpaceTime).time : ℝ) + σ) := by
    intro σ hσ
    have hdiff : DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
        Z.K Z.p Z.T (Lc.chart (ms k) (c.symm q.2))
          (Z.T + ((z : R.flow.SpaceTime).time : ℝ) + q.1)) (σ, w) :=
      (hk9.contDiffAt (hWo.mem_nhds (hW σ hσ))).differentiableAt (by simp)
    rw [fderiv_apply_one_zero_eq_deriv hdiff]
    exact (Z.hasDerivAt_kernel_shift x (hlo σ hσ) (hhi σ hσ)).deriv
  have hYd : ∀ a, ∀ σ ∈ Icc (-b) b,
      fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
        y' a (Z.T + ((z : R.flow.SpaceTime).time : ℝ) + q.1)
          (Lc.chart (ms k) (c.symm q.2))) (σ, w) ((1 : ℝ), 0) =
        deriv (fun s => y' a s x) (Z.T + ((z : R.flow.SpaceTime).time : ℝ) + σ) := by
    intro a σ hσ
    have hdiff : DifferentiableAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
        y' a (Z.T + ((z : R.flow.SpaceTime).time : ℝ) + q.1)
          (Lc.chart (ms k) (c.symm q.2))) (σ, w) :=
      ((hk10 a).contDiffAt (hWo.mem_nhds (hW σ hσ))).differentiableAt (by simp)
    rw [fderiv_apply_one_zero_eq_deriv hdiff]
    exact deriv_comp_const_add (fun s => y' a s x) (Z.T + ((z : R.flow.SpaceTime).time : ℝ)) σ
  -- the kernel jets
  have jKb : |Z.K Z.p Z.T x (Z.T + ((z : R.flow.SpaceTime).time : ℝ) + 0)| ≤ AK :=
    (hk5 0 h0 0 h0 w hk3).1
  have jKr : |fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
      Z.K Z.p Z.T (Lc.chart (ms k) (c.symm q.2))
        (Z.T + ((z : R.flow.SpaceTime).time : ℝ) + q.1)) (0, w) ((1 : ℝ), 0)| ≤ AK :=
    (hk5 0 h0 0 h0 w hk3).2.1
  have jKl : |Z.K Z.p Z.T x (Z.T + ((z : R.flow.SpaceTime).time : ℝ) + σ₁) -
      Z.K Z.p Z.T x (Z.T + ((z : R.flow.SpaceTime).time : ℝ) + 0)| ≤ AK * |σ₁ - 0| :=
    (hk5 σ₁ hσ₁ 0 h0 w hk3).2.2.1
  have jKrl : |fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
      Z.K Z.p Z.T (Lc.chart (ms k) (c.symm q.2))
        (Z.T + ((z : R.flow.SpaceTime).time : ℝ) + q.1)) (σ₁, w) ((1 : ℝ), 0) -
      fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
      Z.K Z.p Z.T (Lc.chart (ms k) (c.symm q.2))
        (Z.T + ((z : R.flow.SpaceTime).time : ℝ) + q.1)) (0, w) ((1 : ℝ), 0)| ≤
      AK * |σ₁ - 0| := (hk5 σ₁ hσ₁ 0 h0 w hk3).2.2.2
  have jYl : ∀ a, |fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
      y' a (Z.T + ((z : R.flow.SpaceTime).time : ℝ) + q.1)
        (Lc.chart (ms k) (c.symm q.2))) (σ₁, w) ((1 : ℝ), 0) -
      fderiv ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
      y' a (Z.T + ((z : R.flow.SpaceTime).time : ℝ) + q.1)
        (Lc.chart (ms k) (c.symm q.2))) (0, w) ((1 : ℝ), 0)| ≤
      Ay a * |σ₁ - 0| := fun a => (hk6 a σ₁ hσ₁ 0 h0 w hk3).2.2.2
  have F0 : c₀ ≤ Z.K Z.p Z.T x (Z.T + ((z : R.flow.SpaceTime).time : ℝ) + 0) :=
    hk7 (0, w) (hW 0 h0)
  have F1 : c₀ ≤ Z.K Z.p Z.T x (Z.T + ((z : R.flow.SpaceTime).time : ℝ) + σ₁) :=
    hk7 (σ₁, w) (hW σ₁ hσ₁)
  rw [hKd 0 h0] at jKr
  rw [hKd 0 h0, hKd σ₁ hσ₁] at jKrl
  simp only [fun a => hYd a 0 h0, fun a => hYd a σ₁ hσ₁] at jYl
  rw [add_zero] at jKb jKl F0 jKr jKrl jYl
  rw [e1] at jKl F1 jYl
  rw [e2] at jKrl
  rw [e3] at jKl jKrl jYl
  simp only [Function.comp_apply]
  rw [hx]
  exact ⟨F0, F1, (le_abs_self _).trans (jKb.trans hAK'), jKr.trans hAK',
    jKl.trans (mul_le_mul_of_nonneg_right hAK' (abs_nonneg _)),
    jKrl.trans (mul_le_mul_of_nonneg_right hAK' (abs_nonneg _)),
    fun a => (jYl a).trans (mul_le_mul_of_nonneg_right (hAy' a) (abs_nonneg _))⟩

/-! ## The two hDevWA leaves -/

/-- **KDTime**, proved (`WeakBckwdsDevRowRadialKernelDefectTimeShiftSmallStatement'`). -/
theorem weakBckwdsDevRowRadialKernelDefectTimeShiftSmall' :
    WeakBckwdsDevRowRadialKernelDefectTimeShiftSmallStatement'.{u} E :=
  weakBckwdsDevRowRadialKernelDefectTimeShiftSmall'_of_capturedJet weakBckwdsDevRowCapturedTimeJet'

/-- **LapTime**, proved (`WeakBckwdsDevRowSplitLapTimeShiftSmallAtRegularStatement'`). -/
theorem weakBckwdsDevRowSplitLapTimeShiftSmallAtRegular' :
    WeakBckwdsDevRowSplitLapTimeShiftSmallAtRegularStatement'.{u} E :=
  weakBckwdsDevRowSplitLapTimeShiftSmallAtRegular'_of_capturedJet weakBckwdsDevRowCapturedTimeJet'

end RicciFlow.Bamler.Structure
