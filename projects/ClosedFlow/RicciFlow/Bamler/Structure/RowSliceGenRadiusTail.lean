/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGenDefects

/-! # The dimension-`n` level-two radius tail over its row children (drafts)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`
(lines 5742–5856), case `k = n - Δ`, `Δ = 2`.

Dimension-`n` siblings of `RowSliceRadiusClaimTailLevelTwoStatement` and
`RowSliceRadiusTailLevelTwoStatement` (`RowSliceRadiusTailLevelTwoProof`,
`ConeLimitRowMaximalSliceLevelTwo`), with `k + 2 = n`, and the dimension-`n` glue:

* the radius tail over the Claim tail and the small-`q` tail
  (`rowSliceRadiusTailGen'_of_children`);
* the Claim tail over the good-set and radial-mass children
  (`rowSliceRadiusClaimTailGen'_of_children`), through
  `IsStrongSplittingMap.exists_strongSplittingMap_succ_of_almostRadial` with the window
  `τ' = ℓ²/(8n)` (the ratio `ζ = 1/(8n)` in place of `1/32`) and alternative (ii) of the
  working assumption at `Δ = 2` (strongly `(n + 1 - 2) = (k + 1)`-split and static).

`rowSliceRadiusTailGen'_of_leaves` collects the dimension-`n` radius tail over its seven open
leaves (the gradient defect is proved, the drift defect is glued over two leaves).

Each `…Gen'` statement is a **draft (Lane A); Lane C reviews and freezes**.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## Bridges at `n = 4`, `k = 2` -/

theorem rowSliceRadiusClaimTailLevelTwoStatementGen'_four :
    RowSliceRadiusClaimTailLevelTwoStatementGen'.{u} E 4 2 ↔
      RowSliceRadiusClaimTailLevelTwoStatement.{u} E :=
  ⟨fun h hdim => h hdim rfl, fun h hdim _ => h hdim⟩

theorem rowSliceRadiusTailLevelTwoStatementGen'_four :
    RowSliceRadiusTailLevelTwoStatementGen'.{u} E 4 2 ↔
      RowSliceRadiusTailLevelTwoStatement.{u} E :=
  ⟨fun h hdim => h hdim rfl, fun h hdim _ => h hdim⟩

/-! ## Glue in dimension `n` -/

/-- **The dimension-`n` radius tail over the Claim tail and the small-`q` tail.** -/
theorem rowSliceRadiusTailGen'_of_children {n k : ℕ}
    (hclaim : RowSliceRadiusClaimTailLevelTwoStatementGen'.{u} E n k)
    (hsmall : RowSliceSmallRadialTailLevelTwoStatementGen'.{u} E n k) :
    RowSliceRadiusTailLevelTwoStatementGen'.{u} E n k := by
  intro hdim hnk hWA A X δ y hrows htime hself t hage ε hε
  obtain ⟨s, hs, hS⟩ :=
    hsmall hdim hnk hWA A X δ y hrows htime hself t hage (ε / 2) (half_pos hε)
  obtain ⟨ρ, hρ, hR⟩ :=
    hclaim hdim hnk hWA A X δ y hrows htime hself t hage (ε / 2) (half_pos hε) s hs
  refine ⟨ρ, hρ, (hR.and hS).mono fun i hi => ?_⟩
  let q := almostRadialPotential (X i).data.S.base.metric (X i).kernel (X i).time 1
    (X i).data.basepoint (y i) (t i)
  have hsub : {x | curvatureRadius (X i).data.S x (t i) < ENNReal.ofReal ρ} ⊆
      {x | curvatureRadius (X i).data.S x (t i) < ENNReal.ofReal ρ ∧ s < q x} ∪
        {x | q x ≤ s} := by
    intro x hx
    by_cases hq : s < q x
    · exact Or.inl ⟨hx, hq⟩
    · exact Or.inr (not_lt.mp hq)
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hi.1 hi.2
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- **The dimension-`n` Claim tail over the good-set and radial-mass children**, at
`k = n - 2`. Off the two bad sets, a slice point with `q > s` is strongly `(k + 1)`-split at
scale `r = β ℓ` with tolerance `ε` (`exists_strongSplittingMap_succ_of_almostRadial` with
`τ = ℓ²/(8n)`, ratio `ζ = 1/(8n)`), static at that scale and has the entropy floor;
alternative (ii) of the working assumption at `Δ = 2` then gives `r_Rm ≥ ε r`. -/
theorem rowSliceRadiusClaimTailGen'_of_children {n k : ℕ}
    (hgood : RowSliceClaimGoodSetLevelTwoStatementGen'.{u} E n k)
    (hmass : RowSliceClaimRadialMassLevelTwoStatementGen'.{u} E n k) :
    RowSliceRadiusClaimTailLevelTwoStatementGen'.{u} E n k := by
  intro hdim hnk hWA A X δ y hrows htime hself t hage η hη s hs
  have _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hζ : (0 : ℝ) < 1 / (8 * n) := div_pos one_pos (mul_pos (by norm_num) hnpos)
  obtain ⟨ℓ, hℓ, hB⟩ :=
    hmass hdim A X δ y hrows htime hself t hage (η / 2) (half_pos hη) s hs
  obtain ⟨A', Y, hA⟩ := hgood hdim A X δ y hrows htime hself t hage (η / 2) (half_pos hη)
  obtain ⟨ε₀, hε₀, hWAY⟩ := hWA Y
  set ε := min ε₀ (1 / 2) with hεdef
  have hε : ε ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hε₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hεle : ε ∈ Ioc (0 : ℝ) ε₀ := ⟨hε.1, min_le_left _ _⟩
  have hη' := splittingExtensionWeakTolerance_spec hε.1
  have hβspec := splittingExtensionScaleFactor_spec (Module.finrank ℝ E)
    ⟨hη'.1.1, hη'.1.2.trans (by norm_num)⟩
  set β := splittingExtensionScaleFactor (Module.finrank ℝ E)
    (splittingExtensionWeakTolerance ε) with hβdef
  have hβ : 0 < β := hβspec.1.1
  have hβ1 : β ≤ 1 := hβspec.1.2.trans (hη'.1.2.trans (by norm_num))
  set r := β * (ℓ * 1) with hrdef
  have hr : r ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨mul_pos hβ (by linarith [hℓ.1]), ?_⟩
    rw [hrdef, mul_one]
    nlinarith [mul_le_mul hβ1 hℓ.2.le hℓ.1.le zero_le_one]
  refine ⟨ε * r, mul_pos hε.1 hr.1, ?_⟩
  have hthr := (splittingExtensionThreshold_spec (Module.finrank ℝ E) A A' hε.1 hℓ.1 hβ
    hζ).2.2.2.1
  have hδev : ∀ᶠ i in atTop, δ i <
      splittingExtensionThreshold (Module.finrank ℝ E) A A' ε ℓ β (1 / (8 * n)) :=
    hrows.tolerance_tendsto.eventually (gt_mem_nhds hthr)
  have hwin := hrows.eventually_window hage (φ := id) tendsto_id hε.1 r
  filter_upwards [hA ε hε r hr, hB, hδev, hwin] with i hAi hBi hδi hwi
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    ((add_le_add hBi hAi).trans_eq ?_))
  rotate_left
  · rw [← ENNReal.ofReal_add (half_pos hη).le (half_pos hη).le, add_halves]
  intro x hx
  obtain ⟨hrad, hq⟩ := hx
  by_contra hnot
  obtain ⟨hT, hE, hS⟩ := Classical.not_not.mp fun h => hnot (Or.inr h)
  have hmassx := not_lt.mp fun h => hnot (Or.inl ⟨hq, h⟩)
  have hτrange : ℓ ^ 2 / (8 * (n : ℝ)) ∈ Icc ((1 / (8 * n)) * (ℓ * 1) ^ 2)
      ((ℓ * 1) ^ 2 / (8 * (Module.finrank ℝ E : ℝ))) := by
    rw [hdim, mul_one]
    exact ⟨le_of_eq (by ring), le_rfl⟩
  have hanchor : -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
      ((X i).time - 1 ^ 2) (X i).time (X i).data.basepoint := by
    rw [one_pow]
    exact hrows.entropy i
  have hbefore : t i ≤ (X i).time - ε * 1 ^ 2 := by
    have h := (hage i).1
    rw [one_pow, mul_one]
    linarith [hε.2]
  have key := IsStrongSplittingMap.exists_strongSplittingMap_succ_of_almostRadial
    (p₀ := hrows.slabPole i) (p₁ := hrows.slabSlicePoint hage i x) (τ := ℓ ^ 2 / (8 * n))
    (hrows.split i) (hself i) (hrows.static i) (X i).data.isSolution (X i).isKernel
    ((X i).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular (hrows.regular i))
    (hrows.kernel_start i) (fun s hs => hrows.regular i ⟨hs.1.le, hs.2.le⟩)
    hε.1 hβ le_rfl hℓ hζ hδi.le hanchor hbefore hτrange
  obtain ⟨v, hv⟩ := key (by rw [mul_one]; exact hT) (by rw [mul_one]; exact hmassx)
  have hidx : ((Module.finrank ℝ E : ℤ) + 1 - ((2 : ℕ) : ℤ)).toNat = k + 1 := by
    omega
  have hsplit : IsStronglySplit (hrows.rowPointSource hage i x).data.S.base.metric
      (hrows.rowPointSource hage i x).kernel (hrows.rowPointSource hage i x).time ε r
      (hrows.rowPointSource hage i x).data.basepoint
      ((Module.finrank ℝ E : ℤ) + 1 - ((2 : ℕ) : ℤ)) := by
    unfold IsStronglySplit
    rw [hidx]
    exact ⟨v, hv⟩
  have hbound := hWAY ε hεle (hrows.rowPointSource hage i x) r hr.1 hwi.1 hwi.2 hE
    (Or.inr ⟨hS, hsplit⟩)
  exact absurd hbound (not_le.mpr hrad)

/-- **The dimension-`n` level-two radius tail over the three row sub-children and the four
averaged children of the small-`q` tail**, at `k = n - 2`. -/
theorem rowSliceRadiusTailGen'_of_rowChildren {n k : ℕ}
    (hgood : RowSliceClaimGoodSetLevelTwoStatementGen'.{u} E n k)
    (hmass : RowSliceClaimRadialMassLevelTwoStatementGen'.{u} E n k)
    (hbound : RowSliceRadialTestSliceBoundStatementGen'.{u} E n k)
    (hmeas : RowSliceRadialTestMeasurableLevelTwoStatementGen'.{u} E n k)
    (hdrift : RowSliceDriftDefectAveragedLevelTwoStatementGen'.{u} E n k)
    (hgrad : RowSliceGradientDefectAveragedLevelTwoStatementGen'.{u} E n k)
    (hreg : RowSliceSmallMassTimeRegularityLevelTwoStatementGen'.{u} E n k) :
    RowSliceRadiusTailLevelTwoStatementGen'.{u} E n k :=
  rowSliceRadiusTailGen'_of_children (rowSliceRadiusClaimTailGen'_of_children hgood hmass)
    (rowSliceSmallRadialTailGen'_of_averagedChildren hbound hmeas hdrift hgrad hreg)

/-- **The dimension-`n` level-two radius tail over its seven open leaves**, at `k = n - 2`:
the good set, the radial mass, the slice bound, the measurability, the pointwise drift bound,
the pairing moment and the time regularity. The gradient defect is
`rowSliceGradientDefectAveragedGen'`; the drift defect is
`rowSliceDriftDefectAveragedGen'_of_children`. -/
theorem rowSliceRadiusTailGen'_of_leaves {n k : ℕ}
    (hgood : RowSliceClaimGoodSetLevelTwoStatementGen'.{u} E n k)
    (hmass : RowSliceClaimRadialMassLevelTwoStatementGen'.{u} E n k)
    (hbound : RowSliceRadialTestSliceBoundStatementGen'.{u} E n k)
    (hmeas : RowSliceRadialTestMeasurableLevelTwoStatementGen'.{u} E n k)
    (hpt : RowSliceDriftPointwiseLevelTwoStatementGen'.{u} E n k)
    (hpair : RowSlicePairingMomentAveragedLevelTwoStatementGen'.{u} E n k)
    (hreg : RowSliceSmallMassTimeRegularityLevelTwoStatementGen'.{u} E n k) :
    RowSliceRadiusTailLevelTwoStatementGen'.{u} E n k :=
  rowSliceRadiusTailGen'_of_rowChildren hgood hmass hbound hmeas
    (rowSliceDriftDefectAveragedGen'_of_children hpt hpair) rowSliceGradientDefectAveragedGen'
    hreg

end RicciFlow.Bamler.Structure
