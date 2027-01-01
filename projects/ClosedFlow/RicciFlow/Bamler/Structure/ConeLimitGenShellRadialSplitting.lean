/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenShellProperShells
import RicciFlow.Bamler.Structure.ConeLimitRowRadialSplitting

/-! # Splitting from the almost radial function at row shell points, dimension `n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the Claim in the proof of
`Thm_limit_from_almost_cone`, with `Prop_extending_splitting_maps_almost_radial`. The mirror
of `ConeLimitRowRadialSplitting` over `SplitStaticLimitGen`. The proved row proposition
`exists_strongSplittingMap_succ_of_almostRadial` is dimension generic; the backward scale of
the radial mass child is `τ ≤ ℓ² / (8n)` (for `n = 4` this is the `ℓ² / 32` of the
four-dimensional child). The row slab points `slabPole`, `slabSlicePoint` are reused.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open scoped Manifold ContDiff Topology ENNReal BigOperators
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]


/-! ## The children -/

/-- **Transport proximity** (the source's use of `Lem_nu_Pstar_bound` in the Claim).
On late rows, the row point `(chart i z, t i)` of a shell point `z` lies in a transport
ball `P*(pole; A')` of the pole, for some radius `A'` depending on `z`. (The row potential
at `chart i z` converges to the limit potential, which is bounded on the shell; with the
entropy floor this bounds the transport distance to the pole.) -/
def RowShellTransportStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n → k < n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (hrows : SplitStaticRows k A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ (t : ℕ → ℝ) (hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2)
    (L : SplitStaticLimitGen n k X y t) (a b R : ℝ), 0 < a →
  ∀ z ∈ L.shell a b R, ∃ A' : ℝ, 0 < A' ∧ ∀ᶠ i in atTop,
    hrows.slabSlicePoint hage (L.subsequence i) (L.chart i z) ∈
      transportBall (X (L.subsequence i)).data.S.base.metric (X (L.subsequence i)).kernel
        (X (L.subsequence i)).isKernel (hrows.slabPole (L.subsequence i)) A'

/-- **Radial mass at the row point** (the source's local concentration step in the
Claim). There is `ℓ₀ > 0` such that for every `ℓ ≤ ℓ₀` and every shell point `z`
(where `q∞(z) ≥ a > 0`), some backward scale `τ ∈ (0, ℓ² / (8n)]` has, on late rows,
averaged mass of the positive part of the row almost radial function at least `ℓ²`
against the conjugate heat kernel based at `(chart i z, t i)`. -/
def RowShellRadialMassStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k : ℕ) : Prop :=
  Module.finrank ℝ E = n → k < n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (_hrows : SplitStaticRows k A X δ y),
  (∀ i, (X i).time = 0) →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ (t : ℕ → ℝ) (_hage : ∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2)
    (L : SplitStaticLimitGen n k X y t) (a b R : ℝ), 0 < a →
  ∃ ℓ₀ : ℝ, 0 < ℓ₀ ∧ ∀ ℓ ∈ Ioc (0 : ℝ) ℓ₀, ∀ z ∈ L.shell a b R,
    ∃ τ ∈ Ioc (0 : ℝ) (ℓ ^ 2 / (8 * n)), ∀ᶠ i in atTop,
      ℓ ^ 2 ≤ τ⁻¹ * ∫ s in (t (L.subsequence i) - 2 * τ)..(t (L.subsequence i) - τ),
        ∫ x, max (almostRadialPotential (X (L.subsequence i)).data.S.base.metric
          (X (L.subsequence i)).kernel (X (L.subsequence i)).time 1
          (X (L.subsequence i)).data.basepoint (y (L.subsequence i)) s x) 0
        ∂conjugateKernelMeasure (X (L.subsequence i)).data.S.base.metric
          (X (L.subsequence i)).kernel (t (L.subsequence i)) (L.chart i z) s

/-! ## The closure -/

/-- **`RowRadialSplittingStatementGen` closed over its two children**, through the proved
row proposition `exists_strongSplittingMap_succ_of_almostRadial`. -/
theorem rowRadialSplitting_of_childrenGen {n k : ℕ}
    (htrans : RowShellTransportStatementGen.{u} E n k)
    (hmass : RowShellRadialMassStatementGen.{u} E n k) :
    RowRadialSplittingStatementGen.{u} E n k := by
  intro hdim hk A X δ y hrows htime hself t hage L a b R ha ε hε
  have _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨ℓ₀, hℓ₀, hm⟩ := hmass hdim hk A X δ y hrows htime hself t hage L a b R ha
  have hη := splittingExtensionWeakTolerance_spec hε.1
  have hβspec := splittingExtensionScaleFactor_spec (Module.finrank ℝ E)
    ⟨hη.1.1, hη.1.2.trans (by norm_num)⟩
  set β := splittingExtensionScaleFactor (Module.finrank ℝ E)
    (splittingExtensionWeakTolerance ε) with hβdef
  have hβ : 0 < β := hβspec.1.1
  refine ⟨β * min ℓ₀ (1 / 2), mul_pos hβ (lt_min hℓ₀ (by norm_num)), fun r hr z hz => ?_⟩
  set ℓ := r / β with hℓdef
  have hℓpos : 0 < ℓ := div_pos hr.1 hβ
  have hℓle : ℓ ≤ min ℓ₀ (1 / 2) := (div_le_iff₀' hβ).mpr hr.2
  have hℓ1 : ℓ < 1 := hℓle.trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  obtain ⟨τ, hτ, hτev⟩ := hm ℓ ⟨hℓpos, hℓle.trans (min_le_left _ _)⟩ z hz
  obtain ⟨A', -, hAev⟩ := htrans hdim hk A X δ y hrows htime hself t hage L a b R ha z hz
  have hℓsq : 0 < ℓ ^ 2 := by positivity
  set ζ := τ / ℓ ^ 2 with hζdef
  have hζ : 0 < ζ := div_pos hτ.1 hℓsq
  have hthr := (splittingExtensionThreshold_spec (Module.finrank ℝ E) A A' hε.1 hℓpos hβ
    hζ).2.2.2.1
  have hδev : ∀ᶠ i in atTop, δ (L.subsequence i) <
      splittingExtensionThreshold (Module.finrank ℝ E) A A' ε ℓ β ζ :=
    L.strictMono.tendsto_atTop.eventually
      (hrows.tolerance_tendsto.eventually (gt_mem_nhds hthr))
  filter_upwards [hτev, hAev, hδev] with i hqi hAi hδi
  have hτrange : τ ∈ Icc (ζ * (ℓ * 1) ^ 2) ((ℓ * 1) ^ 2 / (8 * (Module.finrank ℝ E : ℝ))) := by
    rw [hdim, mul_one]
    refine ⟨?_, ?_⟩
    · rw [hζdef, div_mul_cancel₀ _ hℓsq.ne']
    · exact hτ.2
  have hanchor : -A ≤ pointedNashEntropy (X (L.subsequence i)).data.S.base.metric
      (X (L.subsequence i)).kernel ((X (L.subsequence i)).time - 1 ^ 2)
      (X (L.subsequence i)).time (X (L.subsequence i)).data.basepoint := by
    rw [one_pow]
    exact hrows.entropy _
  have hbefore : t (L.subsequence i) ≤ (X (L.subsequence i)).time - ε * 1 ^ 2 := by
    have h := (hage (L.subsequence i)).1
    rw [one_pow, mul_one]
    linarith [hε.2]
  have key := IsStrongSplittingMap.exists_strongSplittingMap_succ_of_almostRadial
    (p₀ := hrows.slabPole (L.subsequence i))
    (p₁ := hrows.slabSlicePoint hage (L.subsequence i) (L.chart i z))
    (hrows.split _) (hself _) (hrows.static _) (X (L.subsequence i)).data.isSolution
    (X (L.subsequence i)).isKernel
    ((X (L.subsequence i)).data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular
      (hrows.regular _))
    (hrows.kernel_start _) (fun s hs => hrows.regular _ ⟨hs.1.le, hs.2.le⟩)
    hε.1 hβ le_rfl ⟨hℓpos, hℓ1⟩ hζ hδi.le hanchor hbefore hτrange
  obtain ⟨v, hv⟩ := key (by rw [mul_one]; exact hAi) (by rw [mul_one]; exact hqi)
  have hidx : ((k : ℤ) + 1).toNat = k + 1 := by omega
  have hr' : β * (ℓ * 1) = r := by
    rw [mul_one, hℓdef]
    field_simp
  unfold IsStronglySplit
  rw [hidx]
  exact ⟨v, hr' ▸ hv⟩

end RicciFlow.Bamler.Structure
