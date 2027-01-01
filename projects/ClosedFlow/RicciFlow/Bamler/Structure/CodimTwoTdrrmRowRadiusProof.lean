/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmQBoundProof
import RicciFlow.Bamler.Structure.CodimTwoBadRowPointSource

/-! # The curvature bound of the Claim `eq_tdrrm_q_bound`, over three row children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`,
the Claim `eq_tdrrm_q_bound` (lines 5806–5830), with `k = n - 1`, `Δ = 1`.

The child `CodimTwoTdrrmRowRadiusStatementGen E n` of `CodimTwoTdrrmQBoundProof.lean` is
closed here (`codimTwoTdrrmRowRadius_of_children`) over three row children, read at the chart
points `x'ᵢ = ψ_{χ i}(z)` and the slice time `Tᵢ - a`, at scales comparable to `√q∞(z)`:

* `CodimTwoTdrrmRowEntropyFloorStatementGen` (entropy floor): one `Y'` with
  `𝒩_{x'ᵢ, Tᵢ-a}(ρ²) ≥ -Y'` for `ρ ≤ √q∞(z)` on late rows;
* `CodimTwoTdrrmRowStaticStatementGen` (propagation of staticity): for each `ε` there is `β`
  with `(x'ᵢ, Tᵢ - a)` scale-normalized `(ε, ρ)`-static for `ρ ≤ β √q∞(z)` on late rows;
* `CodimTwoTdrrmRowSplitStatementGen` (`Prop_extending_splitting_maps_almost_radial`): for each
  `ε` there is `β` with `(x'ᵢ, Tᵢ - a)` strongly `(n, ε, ρ)`-split for `ρ ≤ β √q∞(z)` on late
  rows.

The working assumption at `Δ = 1`, alternative (ii) (`n + 1 - 1 = n` coordinates), applies to
the bad rows themselves (`CodimTwoBadRowGen.workingAssumption`, `CodimTwoBadRowPointSource`:
a bad row lives on a connected manifold, so no restriction to a component is needed), at the
scale `ρ = β √q∞(z)`, `β ≤ 1`, and gives `r_Rm(x'ᵢ, Tᵢ - a) ≥ ε β √q∞(z)`: `c₀ = ε β`. Proved
here: the time windows on late rows and the assembly.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child (entropy floor at the chart points).** In the situation of
`CodimTwoTdrrmRowRadiusStatementGen`, there is one `Y'` such that for every `z ∈ ℛ_{-a}` with
`q∞(z) > 0`, on late rows, `𝒩_{x'ᵢ, Tᵢ - a}(ρ²) ≥ -Y'` for all `ρ ∈ (0, √q∞(z)]`.

Why true (the source's proof, lines 5810–5812). `Lem_nu_Pstar_bound` puts `(x'ᵢ, Tᵢ - a)` in
`P*(xᵢ, Tᵢ; r)` for one `r = r(z)`, which may be enlarged to `r ≥ √q∞(z)`; almost
selfsimilarity with tolerances `δᵢ → 0` gives `𝒩_{xᵢ, Tᵢ}(r²) ≥ -Y - 1` on late rows. The
entropy variation bound over `P*(xᵢ, Tᵢ; r)` (Bamler I, Corollary 5.11, the `W₁`-distance at
time `Tᵢ - r²` being `≤ r`) gives `𝒩_{x'ᵢ}(r²) ≥ -Y - 1 - C(n)`, and the Nash entropy is
nonincreasing in the scale, so `Y' = Y + 1 + C(n)` works for all `ρ ≤ √q∞(z) ≤ r`. -/
def CodimTwoTdrrmRowEntropyFloorStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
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
      ∀ χ : ℕ → ℕ, StrictMono χ →
      ∀ (yinf : Fin (codimTwoSplitDim n) → MetricFlow.SliceManifold R.flow (-a) n → ℝ)
        (q : MetricFlow.SliceManifold R.flow (-a) n → ℝ),
        L.CoordinateLimit y χ yinf →
        L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -a)) χ q →
        ∃ Y' : ℝ, ∀ z, 0 < q z → ∀ᶠ i in atTop, ∀ ρ ∈ Ioc (0 : ℝ) (Real.sqrt (q z)),
          -Y' ≤ pointedNashEntropy (X (φ (σ (χ i)))).S.base.metric (X (φ (σ (χ i)))).K
            ((X (φ (σ (χ i)))).T + -a - ρ ^ 2) ((X (φ (σ (χ i)))).T + -a)
            (L.chart (χ i) z)

variable (E) in
/-- **Child (propagation of staticity to the chart points).** In the situation of
`CodimTwoTdrrmRowRadiusStatementGen`, for every `ε ∈ (0, 1)` there is `β > 0` such that for
every `z ∈ ℛ_{-a}` with `q∞(z) > 0` and every `ρ ∈ (0, β √q∞(z)]`, the chart points
`(x'ᵢ, Tᵢ - a)` are scale-normalized `(ε, ρ)`-static on late rows.

Why true (the source, line 5818, "static at that scale"). The poles are `(δᵢ, 1)`-static with
`δᵢ → 0`, so the Ricci energy `∫∫ |Ric|² dν_{xᵢ}` over `[Tᵢ - δᵢ⁻¹, Tᵢ - δᵢ]` tends to zero;
`(x'ᵢ, Tᵢ - a)` lies in a fixed `P*`-neighbourhood of the pole, so its conjugate kernel is
controlled by the pole's on every fixed backward window, and the scale-normalized energy and
mean scalar curvature at the fixed scale `ρ` tend to zero (`R → 0` on `ℛ`). The pointwise
floor `R ≥ -ε ρ⁻²` holds on late rows by the minimum principle `R ≥ -n / (2 (t - t₀))`, the
row domains reaching back to `Tᵢ - tolerance⁻¹ → -∞`. The time window is in the domain on
late rows. -/
def CodimTwoTdrrmRowStaticStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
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
      ∀ χ : ℕ → ℕ, StrictMono χ →
      ∀ (yinf : Fin (codimTwoSplitDim n) → MetricFlow.SliceManifold R.flow (-a) n → ℝ)
        (q : MetricFlow.SliceManifold R.flow (-a) n → ℝ),
        L.CoordinateLimit y χ yinf →
        L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -a)) χ q →
        ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ β : ℝ, 0 < β ∧ ∀ z, 0 < q z →
          ∀ ρ ∈ Ioc (0 : ℝ) (β * Real.sqrt (q z)), ∀ᶠ i in atTop,
            IsScaleNormalizedAlmostStatic (X (φ (σ (χ i)))).S (X (φ (σ (χ i)))).K
              ((X (φ (σ (χ i)))).T + -a) ε ρ
              (L.chart (χ i) z)

variable (E) in
/-- **Child (splitting from the almost radial function,
`Prop_extending_splitting_maps_almost_radial`).** In the situation of
`CodimTwoTdrrmRowRadiusStatementGen`, for every `ε ∈ (0, 1)` there is `β > 0` such that for
every `z ∈ ℛ_{-a}` with `q∞(z) > 0` and every `ρ ∈ (0, β √q∞(z)]`, the chart points
`(x'ᵢ, Tᵢ - a)` are strongly `(n, ε, ρ)`-split on late rows.

Why true (the source, lines 5812–5826). Apply `Prop_extending_splitting_maps_almost_radial`
with `Y + 1`, `A = 1`, `β ≤ β̄(Y + 1, ε)` and `λ r = ρ / β < √q∞(z)` (strictly, after halving
`β`): the radial mass bound `eq_intint_bigger_la2` for small `τ'` follows from the smooth
convergence `qᵢ ∘ ψᵢ → q∞` near `z` and the local `H_n`-concentration of `ν_{x'ᵢ}`, since
`q∞(z) > (λ r)²`; the `n - 1` splitting maps of the rows together with the almost radial
function then give `n` strong splitting maps at `(x'ᵢ, Tᵢ - a)` and scale `β λ r = ρ`. -/
def CodimTwoTdrrmRowSplitStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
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
      ∀ χ : ℕ → ℕ, StrictMono χ →
      ∀ (yinf : Fin (codimTwoSplitDim n) → MetricFlow.SliceManifold R.flow (-a) n → ℝ)
        (q : MetricFlow.SliceManifold R.flow (-a) n → ℝ),
        L.CoordinateLimit y χ yinf →
        L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -a)) χ q →
        ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ β : ℝ, 0 < β ∧ ∀ z, 0 < q z →
          ∀ ρ ∈ Ioc (0 : ℝ) (β * Real.sqrt (q z)), ∀ᶠ i in atTop,
            IsStronglySplit (X (φ (σ (χ i)))).S.base.metric (X (φ (σ (χ i)))).K
              ((X (φ (σ (χ i)))).T + -a) ε ρ
              (L.chart (χ i) z) (n : ℤ)

/-! ## The time windows -/

/-- On late rows of a subsequence, the working-assumption window at the slice time `T - a`
starts after the row's slab start. -/
theorem CodimTwoBadRowGen.eventually_splittingStart_le {n : ℕ} {Y : ℝ}
    {X : ℕ → CodimTwoBadRowGen.{u} E n Y} (htol : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0))
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) (a ε r : ℝ) :
    ∀ᶠ i in atTop, splittingStart (X (ψ i)).T (X (ψ i)).tolerance 1 ≤
      splittingStart ((X (ψ i)).T + -a) ε r := by
  have hpos : ∀ i, 0 < (X i).tolerance := fun i => (X i).tolerance_mem.1
  have hw : Tendsto (fun i => (X i).tolerance) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨htol, Eventually.of_forall hpos⟩
  have hinv : Tendsto (fun i => ((X (ψ i)).tolerance)⁻¹) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp hw).comp hψ
  filter_upwards [hinv.eventually_ge_atTop (a + ε⁻¹ * r ^ 2)] with i hi
  simp only [splittingStart, one_pow, mul_one]
  linarith

/-! ## The assembly -/

/-- **The curvature bound of the Claim `eq_tdrrm_q_bound`, over the three row children.** -/
theorem codimTwoTdrrmRowRadius_of_children {n : ℕ}
    (hent : CodimTwoTdrrmRowEntropyFloorStatementGen.{u} E n)
    (hstatic : CodimTwoTdrrmRowStaticStatementGen.{u} E n)
    (hsplit : CodimTwoTdrrmRowSplitStatementGen.{u} E n) :
    CodimTwoTdrrmRowRadiusStatementGen.{u} E n := by
  intro hWA _ hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ L hpt χ hχ yinf q hy hq
  obtain ⟨Y', hY'⟩ := hent hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ L hpt χ hχ
    yinf q hy hq
  obtain ⟨ε₀, hε₀, hW⟩ := CodimTwoBadRowGen.workingAssumption (n := n) (Y := Y) hWA Y'
  set ε : ℝ := min ε₀ (1 / 2) with hεdef
  have hε : ε ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hε₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨β₁, hβ₁, hS⟩ := hstatic hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ L
    hpt χ hχ yinf q hy hq ε hε
  obtain ⟨β₂, hβ₂, hP⟩ := hsplit hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ L
    hpt χ hχ yinf q hy hq ε hε
  set β : ℝ := min (min β₁ β₂) 1 with hβdef
  have hβ : 0 < β := lt_min (lt_min hβ₁ hβ₂) one_pos
  refine ⟨ε * β, mul_pos hε.1 hβ, fun z hz => ?_⟩
  have hsq : 0 < Real.sqrt (q z) := Real.sqrt_pos.2 hz
  set ρ : ℝ := β * Real.sqrt (q z) with hρdef
  have hρ : 0 < ρ := mul_pos hβ hsq
  have hρ1 : ρ ≤ β₁ * Real.sqrt (q z) :=
    mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hsq.le
  have hρ2 : ρ ≤ β₂ * Real.sqrt (q z) :=
    mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hsq.le
  have hρ3 : ρ ≤ Real.sqrt (q z) := by
    have := mul_le_mul_of_nonneg_right (min_le_right (min β₁ β₂) 1) hsq.le
    rwa [one_mul] at this
  have hψ : Tendsto (fun i => φ (σ (χ i))) atTop atTop :=
    (hRC.1.comp (hσ.comp hχ)).tendsto_atTop
  have hidx : ((Module.finrank ℝ E : ℤ) + 1 - ((1 : ℕ) : ℤ)) = (n : ℤ) := by
    rw [hdim]
    push_cast
    ring
  filter_upwards [hY' z hz, hS z hz ρ ⟨hρ, hρ1⟩, hP z hz ρ ⟨hρ, hρ2⟩,
    CodimTwoBadRowGen.eventually_splittingStart_le htol hψ a ε ρ] with i h1 h2 h3 h4
  have hsT : (X (φ (σ (χ i)))).T + -a ≤ (X (φ (σ (χ i)))).T := by linarith [ha.1]
  have h3' : IsStronglySplit (X (φ (σ (χ i)))).S.base.metric (X (φ (σ (χ i)))).K
      ((X (φ (σ (χ i)))).T + -a) ε ρ
      (L.chart (χ i) z)
      ((Module.finrank ℝ E : ℤ) + 1 - ((1 : ℕ) : ℤ)) := by
    rw [hidx]
    exact h3
  have hbound := hW ε ⟨hε.1, min_le_left _ _⟩ (X (φ (σ (χ i)))) (L.chart (χ i) z)
    ((X (φ (σ (χ i)))).T + -a) ρ hρ hsT h4
    (h1 ρ ⟨hρ, hρ3⟩) (Or.inr ⟨h2, h3'⟩)
  have heq : ε * β * Real.sqrt (q z) = ε * ρ := by rw [hρdef]; ring
  rw [heq]
  exact hbound

end RicciFlow.Bamler.Structure
