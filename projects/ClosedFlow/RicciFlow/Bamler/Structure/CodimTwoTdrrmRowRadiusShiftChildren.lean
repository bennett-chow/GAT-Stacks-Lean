/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusShift
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowSplitLargeProof
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioEntropy

/-! **OFF-ROUTE for Prop 16.1 (Lane C, 2026-11-30).** `CodimTwoTdrrmRowSplitLargeStatementGen`,
`StaticSplitTransfer`, the interim shift sibling (C1–C4, incl. the l.5826 source-gap leaf C4)
and the shift leaves are not on the Prop 16.1 route: the Claim `eq_tdrrm_q_bound` is proved by
the local radius floor (`codimTwoTdrrmQBound_of_local`, `CodimTwoTdrrmQBoundLocalProof.lean`).
Kept for reference; not deleted. -/

/-! # Children C1 and C2 of the time-shift RowRadius sibling, over the shift nodes

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the Claim `eq_tdrrm_q_bound`
(lines 5810–5824).

* `codimTwoTdrrmRowShiftSplit_of_children` proves `CodimTwoTdrrmRowShiftSplitStatementGen`
  (C1) over the existing nodes `CodimTwoTdrrmRowShiftTransportStatementGen` and
  `CodimTwoTdrrmRowShiftRadialMassStatementGen` (`CodimTwoTdrrmRowSplitLargeProof.lean`). It is
  the body of `codimTwoTdrrmRowSplitLarge_of_children` with the tolerance `ε` itself (no
  halving), no lower scale `ρ₀`, and without the final static-transfer step.
* `codimTwoTdrrmRowShiftEntropyFloor_of_transport` proves
  `CodimTwoTdrrmRowShiftEntropyFloorStatementGen` (C2) over
  `CodimTwoTdrrmRowShiftTransportStatementGen`, porting `codimTwoTdrrmRatioEntropyFloor`
  (`CodimTwoTdrrmRowRadiusRatioEntropy.lean`) with
  `Y' = waitingTransportNashBudget n (Y + 1) 1 2`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-- **C1, over the shifted transport and shifted radial mass nodes.** `β = β₀ / 2` with
`β₀ = splittingExtensionScaleFactor n (splittingExtensionWeakTolerance ε)`; the comparison
time is `Tᵢ - s`, `s = max a (ε q∞(z))`, and the pole scale is `r = √(s / ε)`. -/
theorem codimTwoTdrrmRowShiftSplit_of_children {n : ℕ}
    (htr : CodimTwoTdrrmRowShiftTransportStatementGen.{u} E n)
    (hmass : CodimTwoTdrrmRowShiftRadialMassStatementGen.{u} E n) :
    CodimTwoTdrrmRowShiftSplitStatementGen.{u} E n := by
  intro _ hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ L hpt χ hχ yinf q hy hq
    ε hε
  set nE := Module.finrank ℝ E with hnE
  have hnN : 0 < nE := Nat.pos_of_ne_zero (NeZero.ne _)
  have hnpos : (0 : ℝ) < nE := by exact_mod_cast hnN
  set η := splittingExtensionWeakTolerance ε with hη
  have hηspec := splittingExtensionWeakTolerance_spec hε.1
  set β₀ := splittingExtensionScaleFactor nE η with hβ₀
  have hβ0 : 0 < β₀ := (splittingExtensionScaleFactor_spec nE
    (show η ∈ Ioc (0 : ℝ) 1 from ⟨hηspec.1.1, hηspec.1.2.trans (by norm_num)⟩)).1.1
  refine ⟨β₀ / 2, half_pos hβ0, fun z hz ρ hρ => ?_⟩
  -- the comparison time `-s`
  set s : ℝ := max a (ε * q z) with hsdef
  have has : a ≤ s := le_max_left _ _
  have hs : 0 < s := (zero_lt_one.trans ha.1).trans_le has
  have hzΛ : q z ≤ ε⁻¹ * s := by
    rw [inv_mul_eq_div, le_div_iff₀ hε.1, mul_comm]
    exact le_max_right _ _
  -- the pole scale `r = √(s / ε)`
  have hsε : 0 < s / ε := div_pos hs hε.1
  set r : ℝ := Real.sqrt (s / ε) with hrdef
  have hr0 : 0 < r := Real.sqrt_pos.mpr hsε
  have hr2 : r ^ 2 = s / ε := Real.sq_sqrt hsε.le
  have hεr : ε * r ^ 2 = s := by
    rw [hr2, mul_comm, div_mul_cancel₀ s hε.1.ne']
  have hqr : Real.sqrt (q z) ≤ r := by
    rw [hrdef]
    apply Real.sqrt_le_sqrt
    calc q z ≤ ε⁻¹ * s := hzΛ
      _ = s / ε := by ring
  -- the scale ratio `ℓ = ρ / (β₀ r)`
  set ℓ := ρ / (β₀ * r) with hℓ
  have hℓ0 : 0 < ℓ := div_pos hρ.1 (mul_pos hβ0 hr0)
  have hℓr : ℓ * r = ρ / β₀ := by
    rw [hℓ]
    field_simp
  have hℓr_le : ℓ * r ≤ Real.sqrt (q z) / 2 := by
    rw [hℓr, div_le_iff₀ hβ0]
    nlinarith [hρ.2]
  have hℓ1 : ℓ < 1 := by
    have h : ℓ * r < 1 * r := by
      have := Real.sqrt_nonneg (q z)
      nlinarith
    exact lt_of_mul_lt_mul_right h hr0.le
  have hℓq : (ℓ * r) ^ 2 ≤ q z / 2 := by
    have h3 : (ℓ * r) ^ 2 ≤ (Real.sqrt (q z) / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hℓr_le 2
    have h4 : (Real.sqrt (q z) / 2) ^ 2 = q z / 4 := by
      rw [div_pow, Real.sq_sqrt hz.le]
      norm_num
    rw [h4] at h3
    linarith
  -- the transport radius `A r`
  obtain ⟨A₀, hA₀⟩ := htr hdim Y X htol φ R C hRC a ha σ hσ L hpt z s has
  set A : ℝ := max (A₀ + 1) 2 * (1 + r⁻¹) with hAdef
  have hAm : 2 ≤ max (A₀ + 1) 2 := le_max_right _ _
  have hrinv : 0 < r⁻¹ := inv_pos.mpr hr0
  have hA2 : 2 ≤ A := by
    rw [hAdef]
    nlinarith
  have hAr : A * r = max (A₀ + 1) 2 * (r + 1) := by
    rw [hAdef]
    field_simp
  have hAr1 : A₀ + 1 < A * r := by
    rw [hAr]
    nlinarith [le_max_left (A₀ + 1) 2]
  have hArs : s ≤ (A * r) ^ 2 := by
    have hss_le : s ≤ s / ε := by
      rw [le_div_iff₀ hε.1]
      nlinarith [hε.2]
    have h1 : 2 * r ≤ A * r := by
      rw [hAr]
      nlinarith
    have h2 : (2 * r) ^ 2 = 4 * (s / ε) := by
      rw [mul_pow, hr2]
      norm_num
    have h3 : (2 * r) ^ 2 ≤ (A * r) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    linarith
  -- the radial mass and the threshold
  obtain ⟨τ₀, hτ₀, hM⟩ := hmass hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ L
    hpt χ hχ yinf q hy hq z hz s has r hr0
  have hℓr0 : ℓ * r ≠ 0 := (mul_pos hℓ0 hr0).ne'
  set τ := min τ₀ ((ℓ * r) ^ 2 / (8 * (nE : ℝ))) with hτ
  have hτ0 : 0 < τ := lt_min hτ₀ (by positivity)
  set ζ := τ / (ℓ * r) ^ 2 with hζ
  have hζ0 : 0 < ζ := div_pos hτ0 (by positivity)
  have hτrange : τ ∈ Icc (ζ * (ℓ * r) ^ 2) ((ℓ * r) ^ 2 / (8 * (nE : ℝ))) :=
    ⟨le_of_eq (div_mul_cancel₀ τ (pow_ne_zero 2 hℓr0)), min_le_right _ _⟩
  have hθ := (splittingExtensionThreshold_spec nE (Y + 1) A hε.1 hℓ0 hβ0 hζ0).2.2.2.1
  set δ' : ℝ := min (splittingExtensionThreshold nE (Y + 1) A ε ℓ β₀ ζ) (1 / 2) with hδ'
  have hδ'0 : 0 < δ' := lt_min hθ (by norm_num)
  have hδ'1 : δ' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hsmall : δ' ≤ splittingExtensionThreshold nE (Y + 1) A ε ℓ β₀ ζ := min_le_left _ _
  have hψ : Tendsto (fun i => φ (σ (χ i))) atTop atTop :=
    (hRC.1.comp (hσ.comp hχ)).tendsto_atTop
  have hpole := codimTwoTdrrmRatioPoleScale_of_selfsimilar
    (codimTwoTdrrmRatioPoleSelfsimilarScale (E := E) (n := n))
  filter_upwards [hψ.eventually (hpole hdim Y X y δ htol hδ hsplitY hst hss r hr0 δ'
      ⟨hδ'0, hδ'1⟩),
    CodimTwoBadRowGen.eventually_pole_entropy_ge_pos hδ hss hψ (pow_pos hr0 2),
    CodimTwoBadRowGen.eventually_splittingStart_le_sub htol hψ ((A * r) ^ 2),
    CodimTwoBadRowGen.eventually_splittingStart_le_sub htol hψ (δ'⁻¹ * r ^ 2),
    hχ.tendsto_atTop.eventually hA₀, hM τ ⟨hτ0, min_le_left _ _⟩]
    with i hP hanc hks hka hWi hMi
  obtain ⟨hyr, hstr, hssr⟩ := hP
  set Z := X (φ (σ (χ i))) with hZ
  have hstart : splittingStart Z.T Z.tolerance 1 < Z.T := Z.toLimitRow.start_lt
  have h₁ : splittingStart Z.T Z.tolerance 1 ≤ Z.T + -s := by linarith
  have h₂ : Z.T + -s ≤ Z.T := by linarith
  have ha' : splittingStart Z.T Z.tolerance 1 ≤ splittingStart Z.T δ' r := hka
  let p₀ : SlabPoint Z.M (splittingStart Z.T Z.tolerance 1) Z.T :=
    (Z.p, ⟨Z.T, hstart.le, le_rfl⟩)
  let p₁ : SlabPoint Z.M (splittingStart Z.T Z.tolerance 1) Z.T :=
    (L.chart (χ i) z, ⟨Z.T + -s, h₁, h₂⟩)
  have hK := Z.toLimitRow.heatKernel
  have hg := Z.toLimitRow.locallySmooth
  have hS := Z.toLimitRow.isSolutionOn
  have hflow := Z.toLimitRow.regularSlab
  have hbefore : Z.T + -s ≤ Z.T - ε * r ^ 2 := by
    rw [hεr]
    linarith
  have hext := IsStrongSplittingMap.exists_strongSplittingMap_succ_of_almostRadial
    (p₀ := p₀) (p₁ := p₁) (A := A) (Y := Y + 1) (ℓ := ℓ) (ζ := ζ) (τ := τ) (β := β₀)
    hyr hssr hstr hS hK hg ha' hflow hε.1 hβ0 le_rfl ⟨hℓ0, hℓ1⟩ hζ0 hsmall hanc hbefore
    hτrange
  dsimp only at hext
  -- the transport ball
  have hSR : ∀ t ∈ Ioo (splittingStart Z.T Z.tolerance 1) Z.T, ∀ (w : Z.M)
      (v : TangentSpace 𝓘(ℝ, E) w),
      -2 * ricciTensor (Z.S.base.metric t) w v v ≤
        deriv (fun u => (Z.S.base.metric u).inner w v v) t := by
    intro t ht w v
    have hh := (metricDerivAt Z.S hS ⟨t, hflow ht⟩ w v v).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  have hAa : Z.T - (A * r) ^ 2 ≤ Z.T + -s := by linarith
  have hmono := distanceAt_mono Z.S.base.metric Z.K hK hg hSR p₀ p₁ hks hAa h₂ le_rfl
  have hW := hWi h₁ h₂
  have hAsq := sq_nonneg (A * r)
  have hmem : p₁ ∈ transportBall Z.S.base.metric Z.K hK p₀ (A * r) := by
    refine ⟨hks, ?_, hAa, ?_, ?_⟩
    · change Z.T - (A * r) ^ 2 ≤ Z.T
      linarith
    · change Z.T + -s ≤ Z.T + (A * r) ^ 2
      linarith
    · exact lt_of_le_of_lt hmono (lt_of_le_of_lt hW (by linarith))
  obtain ⟨v, hv⟩ := hext hmem (hℓq.trans hMi)
  have hρeq : β₀ * (ℓ * r) = ρ := by
    rw [hℓr]
    field_simp
  have hdimk : ((n : ℤ)).toNat = codimTwoSplitDim n + 1 := by
    have : 1 ≤ n := by omega
    simp only [codimTwoSplitDim]
    omega
  rw [← hρeq]
  exact ⟨fun j => v (finCongr hdimk j), hv.reindex (finCongr hdimk).toEmbedding⟩


/-- **C2, over the shifted transport node.** The port of `codimTwoTdrrmRatioEntropyFloor`. -/
theorem codimTwoTdrrmRowShiftEntropyFloor_of_transport {n : ℕ}
    (htr : CodimTwoTdrrmRowShiftTransportStatementGen.{u} E n) :
    CodimTwoTdrrmRowShiftEntropyFloorStatementGen.{u} E n := by
  intro _ hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ L hpt χ hχ yinf q hy hq
  have hpos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  refine ⟨waitingTransportNashBudget (Module.finrank ℝ E) (Y + 1) 1 2, ?_⟩
  intro z hz s hs
  obtain ⟨A, hA⟩ := htr hdim Y X htol φ R C hRC a ha σ hσ L hpt z s hs
  set D : ℝ := max 1 (max (q z) (max (A ^ 2) s)) with hDdef
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD0 : 0 < D := by linarith
  have hqD : q z ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hAD : A ^ 2 ≤ D :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hsD : s ≤ D :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have has0 : 0 < s := (zero_lt_one.trans ha.1).trans_le hs
  have hψ : Tendsto (fun i => φ (σ (χ i))) atTop atTop :=
    (hRC.1.comp (hσ.comp hχ)).tendsto_atTop
  filter_upwards [hχ.tendsto_atTop.eventually hA,
    CodimTwoBadRowGen.eventually_pole_entropy_ge_pos hδ hss hψ hD0,
    CodimTwoBadRowGen.eventually_splittingStart_le_sub htol hψ (s + 2 * D),
    CodimTwoBadRowGen.eventually_splittingStart_le_sub htol hψ D] with i hAi hNi hw1 hw2
    ρ hρ
  set Z := X (φ (σ (χ i))) with hZ
  have hslab : Icc (splittingStart Z.T Z.tolerance 1) Z.T ⊆ Z.D.carrier := Z.window
  have hwait : splittingStart Z.T Z.tolerance 1 ≤ (Z.T + -s) - 2 * D := by linarith
  have hrT : Z.T + -s ≤ Z.T := by linarith
  have hL : Z.T - (Z.T + -s) ≤ ((2 : ℝ≥0) : ℝ) * D := by
    push_cast
    linarith
  have hρ2 : ρ ^ 2 ≤ D := by
    have h1 : ρ ^ 2 ≤ Real.sqrt (q z) ^ 2 := pow_le_pow_left₀ hρ.1.le hρ.2 2
    rw [Real.sq_sqrt hz.le] at h1
    exact h1.trans hqD
  have h₁ : splittingStart Z.T Z.tolerance 1 ≤ Z.T + -s := by linarith
  have hWD : (riemannianWassersteinOne (Z.S.base.metric (Z.T + -s))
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
    Z.regular Z.flow Z.kernel hslab hD0 hwait hrT le_rfl hw2 ⟨le_rfl, hrT⟩ hL hρ.1 hρ2 hpos
    Z.p (L.chart (χ i) z) hWD hNi

end RicciFlow.Bamler.Structure
