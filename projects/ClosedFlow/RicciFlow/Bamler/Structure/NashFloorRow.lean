/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashSupportRowPrimeSmooth
import RicciFlow.Bamler.Structure.NashFloorConjugateComparison
import RicciFlow.Bamler.MetricFlow.RicciFlowConcentration

/-! # The uniform Nash floor at the row points of restriction-branch rows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_conv_P_star` (l.4476) and
`Prop_NN_variation_bound`, for Claim `Cl_rrm_RRstar_conv` (a) (l.4764); Bamler I,
Corollary 5.11 and Theorem 5.9.

* `NashSupportRow'.wassersteinOnePrimal_conjugate_kernel_eq`: in a restriction-branch row the
  distance `d_{W_1}(μ_s, ν_{z; s})` between the distinguished measure of `P` and the kernel of a
  point `z` of `P` is the distance `d_{W_1}(ν_{p, top; s}, ν_{q, t(z); s})` in the row flow,
  `p` the pole and `q` the row point of `z`.
* `waitingTransportNashBudget_mono`: the Nash budget is monotone in the waiting-time ratio.
* `nashSupportRowUniformNashFloor`: `NashSupportRowUniformNashFloorStatement E`. The rows'
  distinguished measures converge within the correspondence
  (`ConvergesWithinOnCompacts.conjugateFlowConvergesWithinOnCompacts`), so the row points lie
  in one P-star neighborhood `P*(p_k; A, -(top_k - s₃))` of the poles
  (`exists_eventually_wassersteinOnePrimal_conjugate_kernel_lt`). The waiting times
  `top_k - s₃` are at most `T - s₃`, and `pointedNashEntropy_ge_of_original_parabolicNeighborhood`
  with the pole bound gives one floor.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlow.Correspondence
open RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **The waiting-transport Nash budget is monotone in the waiting-time ratio.** -/
theorem waitingTransportNashBudget_mono (n : ℕ) (Y : ℝ) (D : ℝ≥0) {L L' : ℝ≥0}
    (hL : L ≤ L') : waitingTransportNashBudget n Y D L ≤ waitingTransportNashBudget n Y D L' := by
  have hL' : (L : ℝ) ≤ L' := by exact_mod_cast hL
  have h1 : (0 : ℝ) < 1 + L := by positivity
  have hlog : Real.log (1 + L) ≤ Real.log (1 + L') :=
    Real.log_le_log h1 (by linarith)
  have h2 : (0 : ℝ) < (1 + L) * (1 + 2 * (((n : ℝ≥0) / 2 : ℝ≥0) : ℝ) * L / n) := by
    positivity
  have hm : (1 + (L : ℝ)) * (1 + 2 * (((n : ℝ≥0) / 2 : ℝ≥0) : ℝ) * L / n) ≤
      (1 + (L' : ℝ)) * (1 + 2 * (((n : ℝ≥0) / 2 : ℝ≥0) : ℝ) * L' / n) := by
    gcongr
  have hlog2 := Real.log_le_log h2 hm
  unfold waitingTransportNashBudget nashTransportLowerBudget entropyScaleChangeLoss
  have hn : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hlog hn, mul_le_mul_of_nonneg_left hlog2 hn]

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

namespace NashSupportRow'

variable {τ₀ Y₀ : ℝ} {I : Set ℝ} {P : MetricFlowPair.{u} I}

/-- **The distinguished measure of a row against a kernel, in the row flow**, for any pair `P'`
equal to the restricted support pair. -/
theorem wassersteinOnePrimal_conjugate_kernel_eq_of_eq (ρ : NashSupportRow'.{u} E τ₀ Y₀ P)
    {P' : MetricFlowPair.{u} I} (hP' : P' = ρ.supportPair) (z : P'.flow.SpaceTime) (q : ρ.M)
    (hq : ∀ z' : ρ.supportPair.flow.SpaceTime, HEq z z' → q = z'.point.val)
    (s : P'.times) (hs : s ≤ z.time) :
    wassersteinOnePrimal (P'.conjugate.probability s)
        (P'.flow.kernelProbability s z.time hs z.point) =
      wassersteinOnePrimal
        ((metricFlowOfRicciFlowOn ρ.ordConnected ρ.isRicciFlowOn ρ.isKernel).kernelProbability
          ⟨s, ρ.ambient_subset (P'.subset s.2)⟩ ⟨ρ.top, ρ.isGreatest.1⟩
          (ρ.isGreatest.2 (ρ.ambient_subset (P'.subset s.2))) ρ.pole)
        ((metricFlowOfRicciFlowOn ρ.ordConnected ρ.isRicciFlowOn ρ.isKernel).kernelProbability
          ⟨s, ρ.ambient_subset (P'.subset s.2)⟩ ⟨z.time, ρ.ambient_subset (P'.subset z.time.2)⟩
          hs q) := by
  subst hP'
  have hqz : q = z.point.val := hq z HEq.rfl
  subst hqz
  let O := metricFlowOfRicciFlowOn ρ.ordConnected ρ.isRicciFlowOn ρ.isKernel
  let ν := O.conjugateHeatKernelOfGreatest ρ.isGreatest ρ.pole
  let G := (ofConjugateHeatFlowSupport ν).flow
  let s' : ρ.D := ⟨s, s.2.2⟩
  let t' : ρ.D := ⟨z.time, z.time.2.2⟩
  have hp : (((ofConjugateHeatFlowSupport ν).conjugate.probability s').map Subtype.val :
      ProbabilityMeasure (O.Slice s')) =
      O.kernelProbability s' ⟨ρ.top, ρ.isGreatest.1⟩ (ρ.isGreatest.2 s'.2) ρ.pole :=
    Subtype.ext ((ofConjugateHeatFlowSupport_map_probability ν s').trans
      (O.conjugateHeatKernelOfGreatest_probability ρ.isGreatest ρ.pole s'))
  have hk : ((G.kernelProbability s' t' hs z.point).map Subtype.val :
      ProbabilityMeasure (O.Slice s')) = O.kernelProbability s' t' hs z.point.val :=
    Subtype.ext (ofConjugateHeatFlowSupport_map_kernel ν s' t' hs z.point)
  have h := wassersteinOnePrimal_map_eq_of_complete_source
    ((ofConjugateHeatFlowSupport ν).conjugate.probability s')
    (G.kernelProbability s' t' hs z.point)
    (isometry_subtype_coe : Isometry (Subtype.val : G.Slice s' → O.Slice s'))
  rw [hp, hk] at h
  exact h.symm

/-- **The distinguished measure of a row against a kernel, in the row flow.** -/
theorem wassersteinOnePrimal_conjugate_kernel_eq (ρ : NashSupportRow'.{u} E τ₀ Y₀ P)
    (z : P.flow.SpaceTime) (s : P.times) (hs : s ≤ z.time) :
    wassersteinOnePrimal (P.conjugate.probability s)
        (P.flow.kernelProbability s z.time hs z.point) =
      wassersteinOnePrimal
        ((metricFlowOfRicciFlowOn ρ.ordConnected ρ.isRicciFlowOn ρ.isKernel).kernelProbability
          ⟨s, ρ.ambient_subset (P.subset s.2)⟩ ⟨ρ.top, ρ.isGreatest.1⟩
          (ρ.isGreatest.2 (ρ.ambient_subset (P.subset s.2))) ρ.pole)
        ((metricFlowOfRicciFlowOn ρ.ordConnected ρ.isRicciFlowOn ρ.isKernel).kernelProbability
          ⟨s, ρ.ambient_subset (P.subset s.2)⟩ ⟨z.time, ρ.ambient_subset (P.subset z.time.2)⟩
          hs (ρ.point z)) :=
  ρ.wassersteinOnePrimal_conjugate_kernel_eq_of_eq ρ.realize.1 z (ρ.point z) (ρ.realize.2 z) s hs

end NashSupportRow'

/-- **The uniform Nash floor at the row points** (`NashSupportRowUniformNashFloorStatement`;
Bamler III `Lem_conv_P_star` with `Prop_NN_variation_bound`, Bamler I, Corollary 5.11). Fix
limit times `s₁ < a < b < t(x_∞)`. The rows' distinguished measures `ν_{p_k; s}` and the
kernels of the row points converge within the correspondence, so
`d_{W_1}(ν_{p_k; a}, ν_{x_k; a}) < A₀` eventually; with `Tm_k = top_k - a ≤ T - a` this puts
`x_k` in `P*(p_k; A₀, -Tm_k, 0)` in the row flow, and the original waiting-time budget
`pointedNashEntropy_ge_of_original_parabolicNeighborhood`, monotone in `Tm_k`, gives the floor
for every `r² ≤ δ = min(τ₀, (a - s₁)/2)`. -/
theorem nashSupportRowUniformNashFloor : NashSupportRowUniformNashFloorStatement.{u} E := by
  intro I P A C W hS τ₀ Y₀ hτ₀ ρ hTop X hconv
  obtain ⟨T, hT⟩ := hTop
  have htI : ((X none).time : ℝ) ∈ I none := (P none).subset (X none).time.2
  obtain ⟨s₁, hs₁, hs₁t⟩ := hS.leftOpen none _ htI
  set t : ℝ := ((X none).time : ℝ) with ht
  set a : ℝ := s₁ + (t - s₁) / 3 with ha
  set b : ℝ := s₁ + 2 * (t - s₁) / 3 with hb
  have hs₁a : s₁ < a := by linarith
  have hab : a < b := by linarith
  have hbt : b < t := by linarith
  have hIcc : Icc s₁ b ⊆ I none := fun r hr =>
    (hS.ordConnected none).out hs₁ htI ⟨hr.1, hr.2.trans hbt.le⟩
  have hrows : ∀ᶠ k in atTop, Icc s₁ b ⊆ I (some k) :=
    (hS.converges s₁ b hIcc).2.1.mono fun _ hk => hk.1
  have hwin : Icc a b ⊆ (P none).times := fun r hr =>
    hS.fullyDefined none (hIcc ⟨hs₁a.le.trans hr.1, hr.2⟩)
  have hC : ∀ a' b' : ℝ, Icc a' b' ⊆ (P none).times → volume (Icc a' b' \ A) = 0 :=
    fun a' b' h => (hS.converges a' b' (h.trans (P none).subset)).1
  have hfin : ∀ᶠ k in atTop, ∀ (s : (P (some k)).times) (hs : s ≤ (X (some k)).time),
      wassersteinOnePrimal ((P (some k)).conjugate.probability s)
        ((P (some k)).flow.kernelProbability s (X (some k)).time hs (X (some k)).point) ≠ ∞ :=
    Eventually.of_forall fun k s hs => by
      rw [(ρ k).wassersteinOnePrimal_conjugate_kernel_eq (X (some k)) s hs]
      exact kernelProbability_wassersteinOnePrimal_ne_top _
        (isHConcentrated_metricFlowOfRicciFlowOn (ρ k).ordConnected (ρ k).isRicciFlowOn
          (ρ k).isKernel) _ _ _ _ _ _ _
  obtain ⟨A₀, hA⟩ := exists_eventually_wassersteinOnePrimal_conjugate_kernel_lt (C := C) hC
    (fun o => (P o).conjugate) hS.converges.conjugateFlowConvergesWithinOnCompacts X hconv
    hab hwin hbt hfin
  let δ : ℝ≥0 := ⟨min τ₀ ((a - s₁) / 2), le_min hτ₀.le (by linarith)⟩
  have hδ : (0 : ℝ) < δ := lt_min hτ₀ (by linarith)
  have hδτ : (δ : ℝ) ≤ τ₀ := min_le_left _ _
  have hδs : (δ : ℝ) ≤ (a - s₁) / 2 := min_le_right _ _
  let Tmax : ℝ≥0 := (T - a).toNNReal
  refine ⟨(δ : ℝ), hδ, waitingTransportNashBudget (Module.finrank ℝ E) Y₀
    (A₀ / NNReal.sqrt δ) (Tmax / δ), fun r hr hrδ => ?_⟩
  have htime : Tendsto (fun k => ((X (some k)).time : ℝ)) atTop (𝓝 t) :=
    ((Correspondence.pointConvergesWithin_iff _ _ _ _).1 hconv).1
  filter_upwards [hA, hrows, htime.eventually (eventually_gt_nhds hbt)] with k hkA hkI hkt
  have htkD : ((X (some k)).time : ℝ) ∈ (ρ k).D :=
    (ρ k).ambient_subset ((P (some k)).subset (X (some k)).time.2)
  have htop : ((X (some k)).time : ℝ) ≤ (ρ k).top := (ρ k).isGreatest.2 htkD
  have hatop : a ≤ (ρ k).top := by linarith
  let Tm : ℝ≥0 := ((ρ k).top - a).toNNReal
  have hTm : (ρ k).top - (Tm : ℝ) = a := by
    rw [Real.coe_toNNReal _ (sub_nonneg.mpr hatop)]
    ring
  have haP : (ρ k).top - (Tm : ℝ) ∈ (P (some k)).times := by
    rw [hTm]
    exact hS.fullyDefined (some k) (hkI ⟨hs₁a.le, hab.le⟩)
  have hle : (⟨_, haP⟩ : (P (some k)).times) ≤ (X (some k)).time :=
    show (ρ k).top - (Tm : ℝ) ≤ (X (some k)).time by rw [hTm]; linarith
  have hW := hkA ⟨_, haP⟩ hTm.le hle
  rw [(ρ k).wassersteinOnePrimal_conjugate_kernel_eq (X (some k)) ⟨_, haP⟩ hle] at hW
  have hs₁D : s₁ ∈ (ρ k).D := (ρ k).ambient_subset (hkI ⟨le_rfl, (hs₁a.trans hab).le⟩)
  have ha'D : min s₁ ((ρ k).top - τ₀) ∈ (ρ k).D := by
    rcases min_choice s₁ ((ρ k).top - τ₀) with h | h <;> rw [h]
    · exact hs₁D
    · exact (ρ k).noncollapsed_mem
  have hslab : Icc (min s₁ ((ρ k).top - τ₀)) (ρ k).top ⊆ (ρ k).D := fun r hr =>
    (ρ k).ordConnected.out ha'D (ρ k).isGreatest.1 hr
  have hwait : min s₁ ((ρ k).top - τ₀) ≤ (ρ k).top - Tm - 2 * (δ : ℝ) := by
    rw [hTm]
    linarith [min_le_left s₁ ((ρ k).top - τ₀)]
  have hmem : (⟨⟨_, htkD⟩, (ρ k).point (X (some k))⟩ :
      (metricFlowOfRicciFlowOn (ρ k).ordConnected (ρ k).isRicciFlowOn
        (ρ k).isKernel).SpaceTime) ∈
      (metricFlowOfRicciFlowOn (ρ k).ordConnected (ρ k).isRicciFlowOn
        (ρ k).isKernel).parabolicNeighborhood ⟨⟨(ρ k).top, (ρ k).isGreatest.1⟩, (ρ k).pole⟩
        A₀ Tm 0 (hslab ⟨by linarith only [hwait, δ.coe_nonneg], sub_le_self _ Tm.coe_nonneg⟩) :=
    ⟨show (ρ k).top - (Tm : ℝ) ≤ (X (some k)).time from hle, by simpa using htop, hW⟩
  have hN := pointedNashEntropy_ge_of_original_parabolicNeighborhood
    (ρ k).toNashSupportRow.solution (ρ k).ordConnected subset_rfl (ρ k).isRicciFlowOn
    (ρ k).isKernel ⟨(ρ k).top, (ρ k).isGreatest.1⟩ ⟨_, htkD⟩ A₀ Tm δ
    (by exact_mod_cast hδ) hslab hwait hδτ (min_le_right _ _) hr hrδ (ρ k).pole
    ((ρ k).point (X (some k))) hmem (ρ k).noncollapsed
  have hmono : Tm / δ ≤ Tmax / δ := by
    gcongr
    exact Real.toNNReal_le_toNNReal (by linarith [hT k])
  exact (neg_le_neg (waitingTransportNashBudget_mono _ _ _ hmono)).trans hN

/-- **Claim `Cl_rrm_RRstar_conv` (a), primed**, with no remaining children. -/
theorem rowRadiusFloorSmooth' : RowRadiusFloorSmoothStatement'.{u} E :=
  rowRadiusFloorSmooth'_of_children nashSupportRowUniformNashFloor

/-- **Theorem 15.45(b), primed, over Theorem 15.45(a) (primed) alone.** -/
theorem thm1545b'_of_entropyConvergence (ha : NashTransferEntropyConvergenceStatement'.{u} E) :
    Thm1545bStatement'.{u} E :=
  thm1545b'_of_nashFloor ha nashSupportRowUniformNashFloor

end RicciFlow.Bamler.Structure
