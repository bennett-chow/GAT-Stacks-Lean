/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkEarlyDriftGenSplit
import RicciFlow.Bamler.Structure.CentredLimitWindowLinkKernelFloorProof

/-! # (κ1b-2-i-b-Gen) step 4 of the early-drift chain in dimension `n`, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 7127–7131 (positivity of the
base-changed kernel on `ℛ`, line 7131); Bamler II, arXiv:2008.09298v2, Theorem 9.31.

Port of `centredLimitWindowLinkKernelFloor_of_cylinderSubconverge`
(`CentredLimitWindowLinkKernelFloorProof.lean:255`) to the Gen vocabulary of
`CentredLimitWindowLinkEarlyDriftGenSplit.lean` (`h.limitRow ↦ h.pastLimitRow`,
`h.poleSource ↦ h.pastPoleSource`, `(z m).time ↦ s m`). The limit-row lemmas
`lkf_kernel_tendsto` and `lkf_limitKernel_pos` are stated for any `Z : ℕ → LimitRow E Y` and are
reused unchanged.

* `lkfg_centred_floor`: port of `lkf_centred_floor`;
* `centredLimitWindowLinkKernelFloorGen_of_cylinderSubconverge`: step 4 (Gen),
  `CentredLimitWindowLinkKernelFloorGen_of_cylinderSubconvergeStepStatement E n`;
* `centredLimitWindowLinkEarlyDriftOfStepCaptureGen_of_rateDecayStep`: (κ1b-2-P-Gen) over step 5
  (Gen) alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The centred floor at converging points -/

/-- **A kernel floor at the centre for row points converging to `ℛ` before it** (port of
`lkf_centred_floor`). Along a subsequence `κ` with `(pₘ, sₘ) → x₀` within `C` (shifted time
`-1/2`), row points `xₘ` at shifted times `tₘ` converging within `C` to a regular point `x∞` with
`𝔱(x∞) < -1/2` have `K(pₘ, sₘ; xₘ, sₘ + 1/2 + tₘ) ≥ c > 0` eventually. -/
theorem lkfg_centred_floor [NeZero (Module.finrank ℝ E)] {n : ℕ}
    {Ψ : FiberFloorPack.{u} E (n - 2)} {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ} {s : ℕ → ℝ} {p : ∀ i, (X i).data.M}
    {B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ} {δ D : ℕ → ℝ}
    (h : CentredSplitRowsGen n Ψ A X y s p B δ D) (Y : ℝ) (hent : h.PastPoleEntropy Y)
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))}
    (hlim : IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C) {κ : ℕ → ℕ} (hκ : StrictMono κ)
    {x₀ xinf : R.flow.SpaceTime}
    (hx₀ : CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun m => p (φ (κ m))) x₀)
    (hx : xinf ∈ R.flow.regularPart) (hxt : (xinf.time : ℝ) < -1 / 2) {ts : ℕ → ℝ}
    {xs : ∀ m, (X (φ (κ m))).data.M} (hc : CentredLimitPointsConverge C κ ts xs xinf) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m in atTop,
      c ≤ (h.pastPoleSource (φ (κ m))).kernel (p (φ (κ m))) (s (φ (κ m))) (xs m)
        (s (φ (κ m)) + 1 / 2 + ts m) := by
  obtain ⟨as, has, hac⟩ := centredLimitPointsConverge_toSubseq hx₀
  obtain ⟨bs, hbs, hbc⟩ := centredLimitPointsConverge_toSubseq hc
  have hZ' := isLimitRowSlabLimit_subseq hlim hκ
  have hx0t : (x₀.time : ℝ) = -1 / 2 :=
    tendsto_nhds_unique hac.tendsto_time
      (tendsto_const_nhds.congr fun k => ((has k).1).symm)
  have key := lkf_kernel_tendsto (h.pastLimitRow_tolerance_tendsto Y hent) hZ' hx
    (by rw [hx0t]; exact hxt) (by rw [hx0t]; norm_num) as bs hac hbc
  have hpos := lkf_limitKernel_pos hlim.2.1 hx (show (xinf.time : ℝ) < x₀.time by
    rw [hx0t]; exact hxt)
  refine ⟨R.flow.regularPartHeatKernel x₀ xinf / 2, half_pos hpos,
    (key.eventually (lt_mem_nhds (half_lt_self hpos))).mono fun m hm => le_of_lt ?_⟩
  rw [(has m).1, (has m).2, (hbs m).1, (hbs m).2] at hm
  have he : s (φ (κ m)) + 1 / 2 + -1 / 2 = s (φ (κ m)) := by ring
  refine hm.trans_eq ?_
  change (h.pastPoleSource (φ (κ m))).kernel (p (φ (κ m))) (s (φ (κ m)) + 1 / 2 + -1 / 2)
    (xs m) (s (φ (κ m)) + 1 / 2 + ts m) = _
  rw [he]

/-! ## Step 4 (Gen) -/

/-- **Step 4 (Gen), proved**: (κ1b-2-i-b-1-Gen) ⟹ (κ1b-2-i-b-Gen) (port of
`centredLimitWindowLinkKernelFloor_of_cylinderSubconverge`). By contradiction, a subsequence of
cylinder points with kernel `< 1/(k+1)`; the cylinder subconvergence gives a further subsequence
converging to a regular point before the centre, where `lkfg_centred_floor` gives a positive
floor. -/
theorem centredLimitWindowLinkKernelFloorGen_of_cylinderSubconverge {n : ℕ} :
    CentredLimitWindowLinkKernelFloorGen_of_cylinderSubconvergeStepStatement.{u} E n := by
  intro h1 _ hEps hdim hn2 _ A X y s p B δ D h Y hent φ R C hlim hflat κ hκ c₀ q₀ hq₀ hc₀d hc₀t
    hp κ' hκ' c q hq yinf hcd hci hcq hsm hid hy0 hconv hcpt hext Lc hreach ψ hψ yS hcoord
    hgram hhess Φ hΦ hΦ0 hadd hvec x q' hlink ε hε hε8 r hr0 hr1 hrev
  by_contra hne
  have hfreq : ∀ k : ℕ, ∃ᶠ j in atTop, ¬ ∀ τ ∈ Icc (-5 / 8 : ℝ) (-1 / 2 - ε),
      ∀ s' ∈ Icc ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + τ - (r / 2) ^ 2)
        ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + τ),
      ∀ w' ∈ riemannianBallOf ((X (φ ((κ ∘ κ' ∘ ψ) j))).data.S.base.metric
          ((h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) j))).T + τ))
          (Lc.chart ((κ ∘ κ' ∘ ψ) j) x) (r / 2),
        1 / ((k : ℝ) + 1) ≤ (h.pastPoleSource (φ ((κ ∘ κ' ∘ ψ) j))).kernel
          (p (φ ((κ ∘ κ' ∘ ψ) j))) (s (φ ((κ ∘ κ' ∘ ψ) j))) w' s' := fun k =>
    Filter.not_eventually.mp fun hk => hne ⟨_, by positivity, hk⟩
  obtain ⟨μ, hμ, hμP⟩ := Filter.extraction_forall_of_frequently hfreq
  push Not at hμP
  choose sq hsq s'q hs'q wq hwq hlt using hμP
  obtain ⟨μ', hμ', xinf, hxreg, hxt, hxc⟩ := h1 hEps hdim hn2 A X y s p B δ D h Y hent φ R
    C hlim hflat κ hκ c₀ q₀ hq₀ hc₀d hc₀t hp κ' hκ' c q hq yinf hcd hci hcq hsm hid hy0 hconv
    hcpt hext Lc hreach ψ hψ yS hcoord hgram hhess Φ hΦ hΦ0 hadd hvec x q' hlink ε hε hε8 r
    hr0 hr1 hrev μ hμ sq s'q wq hsq hs'q hwq
  have hκ₂ : StrictMono ((κ ∘ κ' ∘ ψ) ∘ μ ∘ μ') :=
    (hκ.comp (hκ'.comp hψ)).comp (hμ.comp hμ')
  have hp' : CentredLimitPointsConverge C ((κ ∘ κ' ∘ ψ) ∘ μ ∘ μ') (fun _ => -1 / 2)
      (fun j => p (φ (((κ ∘ κ' ∘ ψ) ∘ μ ∘ μ') j))) (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) :=
    centredLimitPointsConverge_comp hp (hκ'.comp (hψ.comp (hμ.comp hμ')))
  obtain ⟨c₁, hc₁, hev⟩ := lkfg_centred_floor h Y hent hlim hκ₂ hp' hxreg hxt hxc
  have hsmall : ∀ᶠ j in atTop, 1 / ((μ' j : ℝ) + 1) < c₁ :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hμ'.tendsto_atTop).eventually
      (gt_mem_nhds hc₁)
  obtain ⟨j, hj1, hj2⟩ := (hev.and hsmall).exists
  have hb := hlt (μ' j)
  have he : s (φ ((κ ∘ κ' ∘ ψ) (μ (μ' j)))) + 1 / 2 +
      (s'q (μ' j) - (h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) (μ (μ' j))))).T) = s'q (μ' j) := by
    change s (φ ((κ ∘ κ' ∘ ψ) (μ (μ' j)))) + 1 / 2 +
      (s'q (μ' j) - (s (φ ((κ ∘ κ' ∘ ψ) (μ (μ' j)))) + 1 / 2)) = s'q (μ' j)
    ring
  change c₁ ≤ (h.pastPoleSource (φ ((κ ∘ κ' ∘ ψ) (μ (μ' j))))).kernel
    (p (φ ((κ ∘ κ' ∘ ψ) (μ (μ' j))))) (s (φ ((κ ∘ κ' ∘ ψ) (μ (μ' j))))) (wq (μ' j))
    (s (φ ((κ ∘ κ' ∘ ψ) (μ (μ' j)))) + 1 / 2 +
      (s'q (μ' j) - (h.pastLimitRow Y hent (φ ((κ ∘ κ' ∘ ψ) (μ (μ' j))))).T)) at hj1
  rw [he] at hj1
  linarith

/-! ## (κ1b-2-P-Gen) over step 5 alone -/

/-- **(κ1b-2-P-Gen) over the rate-decay step (step 5, Gen) alone**, with steps 1, 2, 3, 6
(`CentredLimitWindowLinkEarlyDriftGenSplit.lean`) and step 4 (above) proved. -/
theorem centredLimitWindowLinkEarlyDriftOfStepCaptureGen_of_rateDecayStep {n : ℕ}
    (h5 : CentredLimitWindowLinkRateDecayGen_of_kernelFloorStepStatement.{u} E n) :
    CentredLimitWindowLinkEarlyDriftOfStepCaptureStatementGen.{u} E n :=
  centredLimitWindowLinkEarlyDriftOfStepCaptureGen_of_children
    centredLimitWindowLinkKernelFloorGen_of_cylinderSubconverge h5

end RicciFlow.Bamler.Structure
