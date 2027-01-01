/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusProof
import RicciFlow.Bamler.Structure.OriginalTransportEntropy
import RicciFlow.Bamler.Structure.SelfsimilarBounds

/-! # The entropy floor at the chart points, over the transport child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`,
the Claim `eq_tdrrm_q_bound` (lines 5810–5812).

`CodimTwoTdrrmRowEntropyFloorStatementGen E n` (`CodimTwoTdrrmRowRadiusProof.lean`) is closed
here (`codimTwoTdrrmRowEntropyFloor_of_transport`) over one child:

* `CodimTwoTdrrmRowTransportStatementGen E n` (`Lem_nu_Pstar_bound`): for every `z` there is
  `A` with `d_{W₁}(ν_{xᵢ, Tᵢ; Tᵢ - a}, δ_{x'ᵢ}) ≤ A` at time `Tᵢ - a` on late rows.

Proved here, with one budget `Y' = waitingTransportNashBudget n (Y + 1) 1 2` for all `z`:

1. the pole entropy at the large scale `D = max 1 (max q∞(z) A²)`: almost selfsimilarity with
   `δᵢ → 0` gives `𝒩_{xᵢ, Tᵢ}(D) ≥ -(Y + δᵢ) ≥ -(Y + 1)` on late rows
   (`IsAlmostSelfsimilar.pointedNashEntropy_ge`, the converse direction of
   `Prop_NN_almost_constant_selfsimilar`);
2. the waiting-time and transport bound (Bamler I, Corollary 5.11 with Proposition 5.2,
   `pointedNashEntropy_ge_of_transport_and_waiting_time_on_interval`) at the comparison time
   `Tᵢ - a`, with transport constant `A / √D ≤ 1`, waiting ratio `a / D ≤ 2`, at every scale
   `ρ² ≤ D`, in particular for `ρ ≤ √q∞(z)`.

Scales `√q∞(z) > 1` are covered, as in the source, because `D ≥ q∞(z)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (`Lem_nu_Pstar_bound` at the chart points).** Along an `𝔽`-limit of bad rows with
tolerances tending to zero, for `a ∈ (1, 2)` and chart points `x'ᵢ = ψᵢ(z)` converging within
`C` to the limit point of `z`, there is for every `z` a bound `A` such that on late rows the
`W₁`-distance at time `Tᵢ - a` between the pole's conjugate kernel `ν_{xᵢ, Tᵢ; Tᵢ - a}` and
`ν_{x'ᵢ, Tᵢ - a; Tᵢ - a} = δ_{x'ᵢ}` is at most `A`.

Why true. This is `Lem_nu_Pstar_bound` (`(x'ᵢ, Tᵢ - a) ∈ P*(xᵢ, Tᵢ; r)` for one `r`), from the
convergence within `C` of the points and of the conjugate heat flows (`Lem_conv_P_star`,
`exists_eventually_wassersteinOnePrimal_conjugate_kernel_lt`), the limit `W₁`-distance being
finite. -/
def CodimTwoTdrrmRowTransportStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2,
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (σ i)) (-a)
        (MetricFlow.SliceManifold.metric R.flow (-a) n),
      (∀ z, LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C σ (fun _ => -a)
        (fun i => L.chart i z) (sliceManifoldInclusion R.flow (-a) n z)) →
      ∀ z, ∃ A : ℝ, ∀ᶠ i in atTop,
        ∀ h₁ : splittingStart (X (φ (σ i))).T (X (φ (σ i))).tolerance 1 ≤
          (X (φ (σ i))).T + -a,
        ∀ h₂ : (X (φ (σ i))).T + -a ≤ (X (φ (σ i))).T,
          (riemannianWassersteinOne ((X (φ (σ i))).S.base.metric ((X (φ (σ i))).T + -a))
            (conjugateKernelProbability (X (φ (σ i))).S.base.metric (X (φ (σ i))).K
              (X (φ (σ i))).toLimitRow.heatKernel h₁ h₂ le_rfl (X (φ (σ i))).p)
            (conjugateKernelProbability (X (φ (σ i))).S.base.metric (X (φ (σ i))).K
              (X (φ (σ i))).toLimitRow.heatKernel h₁ le_rfl h₂
              (L.chart i z))).toReal ≤ A

/-- **The pole entropy at a fixed large scale.** On late rows of a subsequence, the pole entropy
at scale `D ≥ 1` is at least `-(Y + 1)`. -/
theorem CodimTwoBadRowGen.eventually_pole_entropy_ge {n : ℕ} {Y : ℝ}
    [NeZero (Module.finrank ℝ E)] {X : ℕ → CodimTwoBadRowGen.{u} E n Y} {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0))
    (hss : ∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p)
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) {D : ℝ} (hD : 1 ≤ D) :
    ∀ᶠ i in atTop, -(Y + 1) ≤
      pointedNashEntropy (X (ψ i)).S.base.metric (X (ψ i)).K ((X (ψ i)).T - D) (X (ψ i)).T
        (X (ψ i)).p := by
  have hD0 : 0 < D := by linarith
  have hsmall : ∀ᶠ i in atTop, δ (ψ i) < D⁻¹ :=
    (hδ.comp hψ).eventually (gt_mem_nhds (inv_pos.mpr hD0))
  filter_upwards [hψ.eventually hss, hsmall] with i hi hδi
  set Z := X (ψ i)
  have hδpos : 0 < δ (ψ i) := hi.epsilon_pos
  have hδ1 : δ (ψ i) < 1 := hi.epsilon_lt_one
  have hwin := hi.time_domain
  have hstartT : splittingStart Z.T (δ (ψ i)) 1 < Z.T := by
    simp only [splittingStart, one_pow, mul_one]
    have := inv_pos.mpr hδpos
    linarith
  have hK := Z.kernel _ _ hstartT hwin
  have hg := metricFamilyLocallySmoothOn_of_locallySmoothOn Z.flow.metric_local_extension hwin
  have hflow : Ioo (splittingStart Z.T (δ (ψ i)) 1) Z.T ⊆ Z.D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hwin)).trans Z.regular
  have hS : IsSolutionOn Z.S := Z.flow.isSolutionOn_of_ordConnected Z.interval hstartT hwin
  have hanchor : -Y ≤ pointedNashEntropy Z.S.family.metric Z.K (Z.T - 1 ^ 2) Z.T Z.p := by
    rw [one_pow]
    exact Z.entropy
  have hDinv : D ≤ (δ (ψ i))⁻¹ := by
    have h := (inv_lt_inv₀ (inv_pos.mpr hD0) hδpos).mpr hδi
    rw [inv_inv] at h
    exact h.le
  have ht : Z.T - D ∈ Icc (splittingStart Z.T (δ (ψ i)) 1) (splittingEnd Z.T (δ (ψ i)) 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one, mem_Icc]
    constructor <;> linarith
  have h := hi.pointedNashEntropy_ge hS hK hg le_rfl le_rfl hflow hwin hanchor ht
  have h' : -(Y + δ (ψ i)) ≤
      pointedNashEntropy Z.S.base.metric Z.K (Z.T - D) Z.T Z.p := h
  linarith

/-- **The entropy floor at the chart points, over the transport child.** -/
theorem codimTwoTdrrmRowEntropyFloor_of_transport {n : ℕ}
    (htr : CodimTwoTdrrmRowTransportStatementGen.{u} E n) :
    CodimTwoTdrrmRowEntropyFloorStatementGen.{u} E n := by
  intro _ hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ L hpt χ hχ yinf q hy hq
  have hpos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  refine ⟨waitingTransportNashBudget (Module.finrank ℝ E) (Y + 1) 1 2, fun z _ => ?_⟩
  obtain ⟨A, hA⟩ := htr hdim Y X htol φ R C hRC a ha σ hσ L hpt z
  set D : ℝ := max 1 (max (q z) (A ^ 2)) with hDdef
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD0 : 0 < D := by linarith
  have hqD : q z ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hAD : A ^ 2 ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hψ : Tendsto (fun i => φ (σ (χ i))) atTop atTop :=
    (hRC.1.comp (hσ.comp hχ)).tendsto_atTop
  filter_upwards [hχ.tendsto_atTop.eventually hA,
    CodimTwoBadRowGen.eventually_pole_entropy_ge hδ hss hψ hD1,
    CodimTwoBadRowGen.eventually_splittingStart_le htol hψ (a + 2 * D) 1 1,
    CodimTwoBadRowGen.eventually_splittingStart_le htol hψ D 1 1] with i hAi hNi hw1 hw2
    ρ hρ
  set Z := X (φ (σ (χ i))) with hZ
  have hslab : Icc (splittingStart Z.T Z.tolerance 1) Z.T ⊆ Z.D.carrier := Z.window
  have hwait : splittingStart Z.T Z.tolerance 1 ≤ (Z.T + -a) - 2 * D := by
    simp only [splittingStart, one_pow, mul_one, inv_one] at hw1 ⊢
    linarith
  have hpast : splittingStart Z.T Z.tolerance 1 ≤ Z.T - D := by
    simp only [splittingStart, one_pow, mul_one, inv_one] at hw2 ⊢
    linarith
  have hrT : Z.T + -a ≤ Z.T := by linarith [ha.1]
  have hL : Z.T - (Z.T + -a) ≤ ((2 : ℝ≥0) : ℝ) * D := by
    push_cast
    linarith [ha.2]
  have hρ2 : ρ ^ 2 ≤ D := by
    have h1 : ρ ^ 2 ≤ Real.sqrt (q z) ^ 2 := pow_le_pow_left₀ hρ.1.le hρ.2 2
    rw [Real.sq_sqrt (le_of_lt ‹0 < q z›)] at h1
    exact h1.trans hqD
  have h₁ : splittingStart Z.T Z.tolerance 1 ≤ Z.T + -a := by
    have : 0 ≤ D := hD0.le
    linarith
  have hWD : (riemannianWassersteinOne (Z.S.base.metric (Z.T + -a))
      (conjugateKernelProbability Z.S.base.metric Z.K Z.toLimitRow.heatKernel h₁ hrT le_rfl Z.p)
      (conjugateKernelProbability Z.S.base.metric Z.K Z.toLimitRow.heatKernel h₁ le_rfl hrT
        (L.chart (χ i) z))).toReal ≤ ((1 : ℝ≥0) : ℝ) * Real.sqrt D := by
    have hA' : A ≤ Real.sqrt D := by
      calc A ≤ |A| := le_abs_self A
        _ ≤ Real.sqrt D := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt hAD
    push_cast
    linarith [hAi h₁ hrT]
  exact pointedNashEntropy_ge_of_transport_and_waiting_time_on_interval 1 2 Z.S Z.interval
    Z.regular Z.flow Z.kernel hslab hD0 hwait hrT le_rfl hpast ⟨le_rfl, hrT⟩ hL hρ.1 hρ2 hpos
    Z.p (L.chart (χ i) z) hWD hNi

end RicciFlow.Bamler.Structure
