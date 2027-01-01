/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowRadialKernelDefectSliceTimeSplit
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowSplitLapSliceTimeSplit

/-! # The two time-shift children of hDevWA over one captured time-jet child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753);
Bamler II, arXiv:2009.03244v2, Theorem 9.31 (smooth convergence on the regular part).

The frozen children `WeakBckwdsDevRowRadialKernelDefectTimeShiftSmallStatement'` (KDTime,
`WeakBckwdsDevRowRadialKernelDefectSliceTimeSplit.lean`) and
`WeakBckwdsDevRowSplitLapTimeShiftSmallAtRegularStatement'` (LapTime,
`WeakBckwdsDevRowSplitLapSliceTimeSplit.lean`) both say that a row quantity at a captured
row point `p m` moves little between the slab times `v m` and `t(z)`. Both are proved here over
one shared child:

* `WeakBckwdsDevRowCapturedTimeJetStatement'` (open): along a further subsequence of every
  subsequence, the pole kernel `K(p m, T + ·)` has a floor `c₀`, is bounded at `t(z)`, and it,
  its rate `∂_u K` (`LimitRow.kernelRate`) and the time derivatives `∂_t yₐ(p m, ·)` are
  `A`-Lipschitz between `t(z)` and `v m` (`LimitRow.CapturedTimeJet`).
* `weakBckwdsDevRowSplitLapTimeShiftSmallAtRegular'_of_capturedJet`: LapTime, since
  `Δyₐ = ∂_t yₐ` in the interior of the slab (`weakBckwdsDevRowSplit_deriv_eq`).
* `weakBckwdsDevRowRadialKernelDefectTimeShiftSmall'_of_capturedJet`: KDTime, since the defect is
  `-4(-log K - (n/2) log(4π(-u)) - W) + 4u (∂_u K)/K + 2n` with `W` constant in `u`; the real
  lemma `kernelDefectExpr_sub_tendsto_zero` (Bolzano-Weierstrass on the jets at `t(z)`).

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis, no `ℛ = ℛ*`; neither
`LemWeakBckwdsPseudo`, D, D-K, K1, WC1/WC2, SC, FX, PW-* nor any hDevWA closer is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace LimitRow

variable {Y : ℝ}

/-- **Time jets at a row point between two slab times** `u₀` and `u`: the pole kernel
`K(x, T + ·)` has the floor `c₀` at both times and is at most `A` at `u₀`; the kernel rate is at
most `A` at `u₀`; the kernel, the kernel rate and the time derivatives `∂_t yₐ(x, ·)` are
`A`-Lipschitz between `u₀` and `u`. -/
def CapturedTimeJet (Z : LimitRow.{u} E Y) {k : ℕ} (yZ : Fin k → ℝ → Z.M → ℝ) (x : Z.M)
    (u₀ u c₀ A : ℝ) : Prop :=
  c₀ ≤ Z.K Z.p Z.T x (Z.T + u₀) ∧ c₀ ≤ Z.K Z.p Z.T x (Z.T + u) ∧
    Z.K Z.p Z.T x (Z.T + u₀) ≤ A ∧ |Z.kernelRate x u₀| ≤ A ∧
    |Z.K Z.p Z.T x (Z.T + u) - Z.K Z.p Z.T x (Z.T + u₀)| ≤ A * |u - u₀| ∧
    |Z.kernelRate x u - Z.kernelRate x u₀| ≤ A * |u - u₀| ∧
    ∀ a, |deriv (fun w => yZ a w x) (Z.T + u) - deriv (fun w => yZ a w x) (Z.T + u₀)| ≤
      A * |u - u₀|

end LimitRow

/-! ## The shared child -/

variable (E) in
/-- **Captured time jets of the kernel and the splitting maps** (Bamler II Theorem 9.31 through
the `σ`-window). In the setting of `WeakBckwdsDevRowSplitLapTimeShiftSmallAtRegularStatement'`:
for slab times `v m → t(z)` and every subsequence `μ` there are a further subsequence `ν` and
constants `c₀ > 0`, `A` such that eventually in `i`, at `m = μ (ν i)`, the row `Z` of index
`φ (κ m)`, the row point `p m` and the splitting maps of `Z` satisfy
`Z.CapturedTimeJet (yⱼ) (p m) t(z) (v m) c₀ A`: `c₀ ≤ K(p m, T + t(z))`, `c₀ ≤ K(p m, T + v m)`,
`K(p m, T + t(z)) ≤ A`, `|∂_u K(p m, T + t(z))| ≤ A`, and `K`, `∂_u K`, `∂_t yₐ` at `p m` are
`A`-Lipschitz between `t(z)` and `v m`.

*Why true (route).* `weakBckwdsDevRowSliceChartCapture'` (proved, J08) gives along `μ` a further
subsequence, a `SliceConvergence` `Lc` of the slab rows at `t(z)` and a compact `Q ⊆ N` with
`p (μ (ν i)) = Lc.chart i wᵢ`, `wᵢ ∈ Q`. `N` is metrizable (`Manifold.metrizableSpace`), so along
a further subsequence `wᵢ → w*`; take the chart `c = chartAt w*` and a closed ball `B` around
`c w*` inside `c.target` (`exists_chart_closedBall_subset`). On the split rows (`splitSlice`,
`splitRow_split`, same `K`, `p`, `T`, `S`), `SliceConvergence.chart_spacetime_data` with the
proved cores (`parabolicInteriorChartBound`, `parabolicInteriorChartBoundConjugate`,
`ricciFlowChartMetricFamilyBound`) makes `(σ, w) ↦ K(Lc.chart i (c.symm w), T + t(z) + σ)` and
`(σ, w) ↦ yₐ(T + t(z) + σ, Lc.chart i (c.symm w))` uniformly smooth on `(-ρ, ρ) × U` with the
kernel floor `c₀`. `EventuallyUniformlySmoothOn.fderiv_apply` in the direction `(1, 0)` and
`exists_time_lipschitz_two` on `[-ρ/2, ρ/2] × B` give the bounds and Lipschitz constants; the
`σ`-derivatives are `∂_u K = kernelRate` (`IsEvolvingHeatKernel.adjoint_hasDerivAt`, uniqueness of
derivatives) and `∂_t yₐ`. Eventually `|v m - t(z)| ≤ ρ/2`.

*Refute check.* Static flat Gaussian rows with linear `yₐ`: `K(x, T + u) = (4π(-u))^{-n/2}
e^{|x|²/(4u)}` is smooth with a floor on compact sets for `u` near `t(z) < 0`, `∂_t yₐ = 0`.
The constants depend on `z` and on `μ`, which is why they sit after `∃ ν`. -/
def WeakBckwdsDevRowCapturedTimeJetStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M)
    (h : WeakBckwdsRowHyps n Y X D ε y U ψ),
  ∀ t : ℕ → ℝ, ∀ L : SplitConeLimitGen n (n - 2) 1 X y t,
  ∀ ξ : ℕ → ℕ, ∀ hξ : StrictMono ξ, ∀ hD : ∀ j, 1 < D (L.subsequence (ξ j)),
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (weakBckwdsDevSlabRows h L hξ hD) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (weakBckwdsDevSlabRows h L hξ hD) φ R C → ∀ M : ℕ,
    (∀ k, (weakBckwdsDevSlabRows h L hξ hD (φ (k + M))).shiftStart < -3) →
    Setting (limitRowWindow (weakBckwdsDevSlabRows h L hξ hD) φ R M (-3))
      (limitRowWindowCorrespondence (weakBckwdsDevSlabRows h L hξ hD) φ R C M (-3))
      (∅ ∩ Ioo (-3) 0) (bamlerHn (Module.finrank ℝ E)) →
    ∀ (_hI : R.times.OrdConnected) (_hIn : R.times.Nontrivial)
      (_hcompat : ∀ c₁ c₂ : R.flow.RegularChart,
        c₁.toRegularPartChart.Compatible c₂.toRegularPartChart),
  ∀ z : R.flow.regularPart, ((z : R.flow.SpaceTime).time : ℝ) ∈ Ico (-2 : ℝ) 0 →
    ∀ (κ : ℕ → ℕ) (p : ∀ m, (weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).M),
      StrictMono κ →
      LimitRowPointsConvergeWithin C κ (fun _ => ((z : R.flow.SpaceTime).time : ℝ)) p z.val →
    ∀ v : ℕ → ℝ, Tendsto v atTop (𝓝 ((z : R.flow.SpaceTime).time : ℝ)) →
    ∀ μ : ℕ → ℕ, StrictMono μ → ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∃ c₀ A : ℝ, 0 < c₀ ∧
      ∀ᶠ i in atTop,
        (weakBckwdsDevSlabRows h L hξ hD (φ (κ (μ (ν i))))).CapturedTimeJet
          (y (L.subsequence (ξ (φ (κ (μ (ν i))))))) (p (μ (ν i)))
          ((z : R.flow.SpaceTime).time : ℝ) (v (μ (ν i))) c₀ A

/-! ## LapTime -/

/-- **LapTime over the captured time jets**: `Δyₐ = ∂_t yₐ` at both slab times, and the time
derivatives are `A`-Lipschitz between them along a further subsequence of every subsequence. -/
theorem weakBckwdsDevRowSplitLapTimeShiftSmallAtRegular'_of_capturedJet
    (hJ : WeakBckwdsDevRowCapturedTimeJetStatement'.{u} E) :
    WeakBckwdsDevRowSplitLapTimeShiftSmallAtRegularStatement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat η hη z hz κ p
    hκ hconv v hv a
  have hzI : ((z : R.flow.SpaceTime).time : ℝ) ∈ Ioo (-3 : ℝ) 0 :=
    ⟨by linarith [hz.1], hz.2⟩
  have hvI : ∀ᶠ m in atTop, v m ∈ Ioo (-3 : ℝ) 0 := hv.eventually (isOpen_Ioo.mem_nhds hzI)
  have hder := (hlim.1.comp hκ).tendsto_atTop.eventually (weakBckwdsDevRowSplit_deriv_eq h L hξ hD)
  refine eventually_of_forall_strictMono_subseq (fun μ hμ => ?_)
  obtain ⟨ν, hν, c₀, A, -, hev⟩ := hJ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS
    hI hIn hcompat z hz κ p hκ hconv v hv μ hμ
  refine ⟨ν, hν, ?_⟩
  have hμν : Tendsto (fun i => μ (ν i)) atTop atTop := (hμ.comp hν).tendsto_atTop
  have hsm : Tendsto (fun m => A * |v m - ((z : R.flow.SpaceTime).time : ℝ)|) atTop (𝓝 0) := by
    have := ((hv.sub_const ((z : R.flow.SpaceTime).time : ℝ)).abs).const_mul A
    simpa using this
  filter_upwards [hev, hμν.eventually (hsm.eventually (gt_mem_nhds hη)), hμν.eventually hvI,
    hμν.eventually hder] with i h1 h2 h3 h4
  simp only [Function.comp_apply] at h4 ⊢
  rw [← h4 (p (μ (ν i))) a _ h3, ← h4 (p (μ (ν i))) a _ hzI]
  exact (h1.2.2.2.2.2.2 a).trans h2.le

/-! ## KDTime -/

/-- **The kernel-defect expression moves little along captured jets.** With `u → t < 0`, a floor
`c₀` for `k` and `k'`, bounds `k ≤ A`, `|r| ≤ A` and increments `|k' - k|, |r' - r| ≤ A |u - t|`,
the difference of `-4(-log k - (d/2) log(4π(-u))) + 4u (r/k)` at `(u, k', r')` and at `(t, k, r)`
tends to `0` (Bolzano-Weierstrass on `(k, r)`, then continuity). -/
theorem kernelDefectExpr_sub_tendsto_zero {d t c₀ A : ℝ} (ht : t < 0) (hc₀ : 0 < c₀)
    {u k k' r r' : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 t))
    (hb : ∀ᶠ i in atTop, c₀ ≤ k i ∧ c₀ ≤ k' i ∧ k i ≤ A ∧ |r i| ≤ A ∧
      |k' i - k i| ≤ A * |u i - t| ∧ |r' i - r i| ≤ A * |u i - t|) :
    Tendsto (fun i =>
      -4 * ((-Real.log (k' i) - d / 2 * Real.log (4 * Real.pi * -u i)) -
          (-Real.log (k i) - d / 2 * Real.log (4 * Real.pi * -t))) +
        (4 * u i * (r' i / k' i) - 4 * t * (r i / k i))) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have hbx : ∃ᶠ i in atTop, (k (ns i), r (ns i)) ∈ Icc c₀ A ×ˢ Icc (-A) A :=
    ((hns.eventually hb).mono fun i hi => ⟨⟨hi.1, hi.2.2.1⟩, abs_le.mp hi.2.2.2.1⟩).frequently
  obtain ⟨a, ha, ms, hms, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq' hbx
  refine ⟨ms, ?_⟩
  have hnm : Tendsto (fun i => ns (ms i)) atTop atTop := hns.comp hms.tendsto_atTop
  have hk : Tendsto (fun i => k (ns (ms i))) atTop (𝓝 a.1) :=
    (continuous_fst.tendsto a).comp hlim
  have hr : Tendsto (fun i => r (ns (ms i))) atTop (𝓝 a.2) :=
    (continuous_snd.tendsto a).comp hlim
  have ha1 : 0 < a.1 := hc₀.trans_le ha.1.1
  have hu' : Tendsto (fun i => u (ns (ms i))) atTop (𝓝 t) := hu.comp hnm
  have hδ : Tendsto (fun i => A * |u (ns (ms i)) - t|) atTop (𝓝 0) := by
    have := ((hu'.sub_const t).abs).const_mul A
    simpa using this
  have hbn := hnm.eventually hb
  have hk' : Tendsto (fun i => k' (ns (ms i))) atTop (𝓝 a.1) := by
    have h0 : Tendsto (fun i => k' (ns (ms i)) - k (ns (ms i))) atTop (𝓝 0) :=
      squeeze_zero_norm' (hbn.mono fun i hi => by rw [Real.norm_eq_abs]; exact hi.2.2.2.2.1) hδ
    simpa using h0.add hk
  have hr' : Tendsto (fun i => r' (ns (ms i))) atTop (𝓝 a.2) := by
    have h0 : Tendsto (fun i => r' (ns (ms i)) - r (ns (ms i))) atTop (𝓝 0) :=
      squeeze_zero_norm' (hbn.mono fun i hi => by rw [Real.norm_eq_abs]; exact hi.2.2.2.2.2) hδ
    simpa using h0.add hr
  have h4 : 0 < 4 * Real.pi * -t := mul_pos (mul_pos four_pos Real.pi_pos) (by linarith)
  have hL1 := (hk'.log ha1.ne').neg.sub
    ((((hu'.neg).const_mul (4 * Real.pi)).log h4.ne').const_mul (d / 2))
  have hL0 := (hk.log ha1.ne').neg.sub
    (tendsto_const_nhds (x := d / 2 * Real.log (4 * Real.pi * -t)))
  have hR := ((hu'.const_mul 4).mul (hr'.div hk' ha1.ne')).sub
    ((tendsto_const_nhds (x := 4 * t)).mul (hr.div hk ha1.ne'))
  have hall := ((hL1.sub hL0).const_mul (-4)).add hR
  rw [sub_self, sub_self, mul_zero, add_zero] at hall
  exact hall

/-- **KDTime over the captured time jets**: the defect is
`-4(-log K - (n/2) log(4π(-u)) - W) + 4u (∂_u K)/K + 2n` with `W` independent of `u`, so the
difference is the expression of `kernelDefectExpr_sub_tendsto_zero` at the captured jets. -/
theorem weakBckwdsDevRowRadialKernelDefectTimeShiftSmall'_of_capturedJet
    (hJ : WeakBckwdsDevRowCapturedTimeJetStatement'.{u} E) :
    WeakBckwdsDevRowRadialKernelDefectTimeShiftSmallStatement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS hI hIn hcompat η hη z hz κ
    p hκ hconv v hv
  refine eventually_of_forall_strictMono_subseq (fun μ hμ => ?_)
  obtain ⟨ν, hν, c₀, A, hc₀, hev⟩ := hJ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS
    hI hIn hcompat z hz κ p hκ hconv v hv μ hμ
  refine ⟨ν, hν, ?_⟩
  have hμν : Tendsto (fun i => μ (ν i)) atTop atTop := (hμ.comp hν).tendsto_atTop
  have key := kernelDefectExpr_sub_tendsto_zero (d := (Module.finrank ℝ E : ℝ)) hz.2 hc₀
    (u := fun i => v (μ (ν i))) (hv.comp hμν)
    (k := fun i => (weakBckwdsDevSlabRows h L hξ hD (φ (κ (μ (ν i))))).K
      (weakBckwdsDevSlabRows h L hξ hD (φ (κ (μ (ν i))))).p
      (weakBckwdsDevSlabRows h L hξ hD (φ (κ (μ (ν i))))).T (p (μ (ν i)))
      ((weakBckwdsDevSlabRows h L hξ hD (φ (κ (μ (ν i))))).T + ((z : R.flow.SpaceTime).time : ℝ)))
    (k' := fun i => (weakBckwdsDevSlabRows h L hξ hD (φ (κ (μ (ν i))))).K
      (weakBckwdsDevSlabRows h L hξ hD (φ (κ (μ (ν i))))).p
      (weakBckwdsDevSlabRows h L hξ hD (φ (κ (μ (ν i))))).T (p (μ (ν i)))
      ((weakBckwdsDevSlabRows h L hξ hD (φ (κ (μ (ν i))))).T + v (μ (ν i))))
    (r := fun i => (weakBckwdsDevSlabRows h L hξ hD (φ (κ (μ (ν i))))).kernelRate (p (μ (ν i)))
      ((z : R.flow.SpaceTime).time : ℝ))
    (r' := fun i => (weakBckwdsDevSlabRows h L hξ hD (φ (κ (μ (ν i))))).kernelRate (p (μ (ν i)))
      (v (μ (ν i))))
    (hev.mono fun i hi => ⟨hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1⟩)
  have key' := key.abs
  rw [abs_zero] at key'
  filter_upwards [key'.eventually (gt_mem_nhds hη)] with i hi
  have e1 : ∀ s : ℝ, (weakBckwdsDevSlabRows h L hξ hD (φ (κ (μ (ν i))))).T -
      ((weakBckwdsDevSlabRows h L hξ hD (φ (κ (μ (ν i))))).T + s) = -s := fun s => by ring
  refine le_of_eq_of_le ?_ hi.le
  congr 1
  rw [LimitRow.radialKernelDefect, LimitRow.radialKernelDefect, kernelPotential, kernelPotential,
    e1, e1]
  ring

end RicciFlow.Bamler.Structure
