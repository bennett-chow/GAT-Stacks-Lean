/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowEntropyFloorProof
import RicciFlow.Bamler.Structure.AlmostRadialStrongExtension
import RicciFlow.Bamler.Structure.ConeLimitGenShellTransport

/-! # Splitting at the chart points from the almost radial function, over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`,
the Claim `eq_tdrrm_q_bound` (lines 5812–5826), with
`Prop_extending_splitting_maps_almost_radial` (line 4198).

`CodimTwoTdrrmRowSplitStatementGen E n` (`CodimTwoTdrrmRowRadiusProof.lean`) is closed here
(`codimTwoTdrrmRowSplit_of_children`) over three children:

* `CodimTwoTdrrmRowTransportStatementGen E n` (`Lem_nu_Pstar_bound`, shared with the entropy
  floor, `CodimTwoTdrrmRowEntropyFloorProof.lean`);
* `CodimTwoTdrrmRowRadialMassStatementGen E n` (the radial mass bound `eq_intint_bigger_la2`
  for small `τ'`): `τ⁻¹ ∫_{t'-2τ}^{t'-τ} ∫ (qᵢ)₊ dν_{x'ᵢ} ≥ q∞(z)/2` on late rows, for every
  small `τ > 0`;
* `CodimTwoTdrrmRowSplitLargeStatementGen E n` (the large scales): for scales `ρ` bounded
  below by a fixed `ρ₀ > 0` and `ρ ≤ β √q∞(z)`.

**Why the large scales are a separate child.** `Prop_extending_splitting_maps_almost_radial`
requires `t₁ ≤ t₀ - ε r²`. With the pole at `t₀ = Tᵢ` and `t₁ = Tᵢ - a`, `a < 2`, the scale
`r` of the pole data is at most `√(a/ε)`, so the proposition reaches only the scales
`ρ = β ℓ r < β √(2/ε)`. The source applies the Claim at points of every time of the static
limit; at the fixed time `-a` of the frozen statement, the scales `ρ ≥ ρ₀` are isolated in
the child. Here the proposition is used at `r = 1` for the scales `ρ < β₀ / 2`, where
`β₀ = splittingExtensionScaleFactor n (splittingExtensionWeakTolerance ε)`.

Proved here: the transport-ball membership from the `W₁` bound (`distanceAt_mono`), the pole data
at the common tolerance `max(tolerance, δ)`, the parameter choices `ℓ = ρ / β₀ < 1/2`,
`τ = min τ₀ (ℓ² / 8n)`, `ζ = τ / ℓ²`, and the reindexing `Fin n ≃ Fin (codimTwoSplitDim n + 1)`.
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

variable (E) in
/-- **Child (the radial mass bound `eq_intint_bigger_la2` for small `τ'`).** In the situation
of `CodimTwoTdrrmRowRadiusStatementGen`, for every `z` with `q∞(z) > 0` there is `τ₀ > 0` such
that for every `τ ∈ (0, τ₀]`, on late rows,
`τ⁻¹ ∫_{t'-2τ}^{t'-τ} ∫ (qᵢ)₊ dν_{x'ᵢ, t'; t} dt ≥ q∞(z) / 2`, where `t' = Tᵢ - a`,
`x'ᵢ = ψᵢ(z)` and `qᵢ = 4 (Tᵢ - t)(fᵢ - 𝒩_{xᵢ,Tᵢ}(1)) - Σ yⱼ²` is the radial function of the
pole at scale `1`.

Why true (the source, lines 5826–5829). The radial functions converge locally smoothly on `ℛ`
(in space-time) to `q∞`, which is continuous and time independent; by the local
`H_n`-concentration of `ν_{x'∞; t}` (Bamler II, `Prop_loc_conc`) almost all of the mass of
`ν_{x'ᵢ, t'; t}`, `t ∈ [t' - 2τ, t' - τ]`, lies for small `τ` in a small neighbourhood of `x'ᵢ`
on which `qᵢ ≥ (3/4) q∞(z)`, while `(qᵢ)₊ ≥ 0` elsewhere. -/
def CodimTwoTdrrmRowRadialMassStatementGen (n : ℕ) : Prop :=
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
        ∀ z, 0 < q z → ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ ∈ Ioc (0 : ℝ) τ₀, ∀ᶠ i in atTop,
          q z / 2 ≤ τ⁻¹ * ∫ t in ((X (φ (σ (χ i)))).T + -a - 2 * τ)..((X (φ (σ (χ i)))).T + -a - τ),
            ∫ x, max (almostRadialPotential (X (φ (σ (χ i)))).S.base.metric
              (X (φ (σ (χ i)))).K (X (φ (σ (χ i)))).T 1 (X (φ (σ (χ i)))).p
              (y (φ (σ (χ i)))) t x) 0
              ∂conjugateKernelMeasure (X (φ (σ (χ i)))).S.base.metric (X (φ (σ (χ i)))).K
                ((X (φ (σ (χ i)))).T + -a) (L.chart (χ i) z) t

variable (E) in
/-- **Child (splitting at the chart points at scales bounded below).** In the situation of
`CodimTwoTdrrmRowRadiusStatementGen`, for every `ε ∈ (0, 1)` and every `ρ₀ > 0` there is
`β > 0` such that for every `z ∈ ℛ_{-a}` with `q∞(z) > 0` and every `ρ ∈ [ρ₀, β √q∞(z)]`, the
chart points `(x'ᵢ, Tᵢ - a)` are strongly `(n, ε, ρ)`-split on late rows.

Why true (route, owner note 2026-11-30). The route must NOT use the distance `≍ √q∞(z)` of
`x'∞` from the singular set: that is the conclusion of `CodimTwoTdrrmQBoundStatementGen`, which
this child feeds (circular). Nor does `Prop_extending_splitting_maps_almost_radial` apply
directly at the time `-a`: its condition `t₁ ≤ t₀ - ε r²` caps the scale at `ρ ≲ β √(2/ε)`.
Non-circular route: move `z` along `∂_t` to `(z_s, -s)` with `s ≳ ε q∞(z)` (the trajectories
are complete: backward by `Lem_tdrrm`, forward since `∂_t q = ∂_t y = 0`); apply the Claim at the
time `-s`, at pole scale `r ≤ √(s/ε)`; transport the resulting relatively compact ball back to
`-a` by staticity (`Ric = 0`); conclude row splitting by smooth convergence and Gaussian tails.
This needs the row radius bound at slice times `-s` outside `(1, 2)`, a scale change of the pole
data and a static transport step (open). -/
def CodimTwoTdrrmRowSplitLargeStatementGen (n : ℕ) : Prop :=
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
        ∀ ε ∈ Ioo (0 : ℝ) 1, ∀ ρ₀ : ℝ, 0 < ρ₀ → ∃ β : ℝ, 0 < β ∧ ∀ z, 0 < q z →
          ∀ ρ ∈ Icc ρ₀ (β * Real.sqrt (q z)), ∀ᶠ i in atTop,
            IsStronglySplit (X (φ (σ (χ i)))).S.base.metric (X (φ (σ (χ i)))).K
              ((X (φ (σ (χ i)))).T + -a) ε ρ
              (L.chart (χ i) z) (n : ℤ)

/-! ## One row at small scales -/

/-- **Strong `(k + 1)`-splitting at a row point at small scales** (one application of
`Prop_extending_splitting_maps_almost_radial` at the pole, at scale `r = 1`). If the pole is
strongly split, selfsimilar and static at the common tolerance `δ' ≥ tolerance` and scale `1`,
the point `(x, T - a)` lies at `W₁`-distance `< A` from the pole's kernel at time `T - a`, and
the radial mass bound holds at `τ = min τ₀ (ℓ² / 8n)` with `ℓ = ρ / β₀`, then `(x, T - a)` is
strongly `(k + 1, ε, ρ)`-split for `ρ < β₀`. -/
theorem CodimTwoBadRowGen.isStronglySplit_of_almostRadial [NeZero (Module.finrank ℝ E)]
    {n : ℕ} {Y : ℝ} (Z : CodimTwoBadRowGen.{u} E n Y) {k : ℕ} (yZ : Fin k → ℝ → Z.M → ℝ)
    {δ' ε ρ A τ₀ a : ℝ} (x : Z.M)
    (hy : IsStrongSplittingMap Z.S.base.metric Z.K Z.T δ' 1 Z.p yZ)
    (hss : IsAlmostSelfsimilar Z.S Z.K Z.T δ' 1 Z.p)
    (hst : IsAlmostStatic Z.S Z.K Z.T δ' 1 Z.p)
    (htolδ : Z.tolerance ≤ δ') (hε : ε ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Ioo (1 : ℝ) 2)
    (hρ : 0 < ρ)
    (hρβ : ρ < splittingExtensionScaleFactor (Module.finrank ℝ E)
      (splittingExtensionWeakTolerance ε))
    (hA2 : 2 ≤ A) (hτ₀ : 0 < τ₀)
    (hsmall : δ' ≤ splittingExtensionThreshold (Module.finrank ℝ E) Y A ε
      (ρ / splittingExtensionScaleFactor (Module.finrank ℝ E)
        (splittingExtensionWeakTolerance ε))
      (splittingExtensionScaleFactor (Module.finrank ℝ E) (splittingExtensionWeakTolerance ε))
      (min τ₀ ((ρ / splittingExtensionScaleFactor (Module.finrank ℝ E)
        (splittingExtensionWeakTolerance ε)) ^ 2 / (8 * (Module.finrank ℝ E : ℝ))) /
        (ρ / splittingExtensionScaleFactor (Module.finrank ℝ E)
          (splittingExtensionWeakTolerance ε)) ^ 2))
    (hks : splittingStart Z.T Z.tolerance 1 ≤ Z.T - A ^ 2)
    (h₁ : splittingStart Z.T Z.tolerance 1 ≤ Z.T + -a) (h₂ : Z.T + -a ≤ Z.T)
    (hW : (riemannianWassersteinOne (Z.S.base.metric (Z.T + -a))
      (conjugateKernelProbability Z.S.base.metric Z.K Z.toLimitRow.heatKernel h₁ h₂ le_rfl Z.p)
      (conjugateKernelProbability Z.S.base.metric Z.K Z.toLimitRow.heatKernel h₁ le_rfl h₂
        x)).toReal < A)
    (hmass : (ρ / splittingExtensionScaleFactor (Module.finrank ℝ E)
        (splittingExtensionWeakTolerance ε)) ^ 2 ≤
      (min τ₀ ((ρ / splittingExtensionScaleFactor (Module.finrank ℝ E)
        (splittingExtensionWeakTolerance ε)) ^ 2 / (8 * (Module.finrank ℝ E : ℝ))))⁻¹ *
        ∫ t in (Z.T + -a - 2 * min τ₀ ((ρ / splittingExtensionScaleFactor
            (Module.finrank ℝ E) (splittingExtensionWeakTolerance ε)) ^ 2 /
            (8 * (Module.finrank ℝ E : ℝ))))..(Z.T + -a - min τ₀ ((ρ /
            splittingExtensionScaleFactor (Module.finrank ℝ E)
            (splittingExtensionWeakTolerance ε)) ^ 2 / (8 * (Module.finrank ℝ E : ℝ)))),
          ∫ w, max (almostRadialPotential Z.S.base.metric Z.K Z.T 1 Z.p yZ t w) 0
            ∂conjugateKernelMeasure Z.S.base.metric Z.K (Z.T + -a) x t) :
    ∃ v : Fin (k + 1) → ℝ → Z.M → ℝ,
      IsStrongSplittingMap Z.S.base.metric Z.K (Z.T + -a) ε ρ x v := by
  set nE := Module.finrank ℝ E with hnE
  have hnpos : (0 : ℝ) < nE := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  set η := splittingExtensionWeakTolerance ε with hη
  have hηspec := splittingExtensionWeakTolerance_spec hε.1
  set β₀ := splittingExtensionScaleFactor nE η with hβ₀
  have hβspec := splittingExtensionScaleFactor_spec nE
    (show η ∈ Ioc (0 : ℝ) 1 from ⟨hηspec.1.1, hηspec.1.2.trans (by norm_num)⟩)
  have hβ0 : 0 < β₀ := hβspec.1.1
  set ℓ := ρ / β₀ with hℓ
  have hℓ0 : 0 < ℓ := div_pos hρ hβ0
  have hℓ1 : ℓ < 1 := (div_lt_one hβ0).mpr hρβ
  set τ := min τ₀ (ℓ ^ 2 / (8 * (nE : ℝ))) with hτ
  have hτ0 : 0 < τ := lt_min hτ₀ (by positivity)
  set ζ := τ / ℓ ^ 2 with hζ
  have hζ0 : 0 < ζ := div_pos hτ0 (by positivity)
  have hτrange : τ ∈ Icc (ζ * (ℓ * 1) ^ 2) ((ℓ * 1) ^ 2 / (8 * (nE : ℝ))) := by
    rw [mul_one]
    refine ⟨le_of_eq ?_, min_le_right _ _⟩
    rw [hζ]
    field_simp
  have hδpos : 0 < δ' := hss.epsilon_pos
  have hstart : splittingStart Z.T Z.tolerance 1 < Z.T := Z.toLimitRow.start_lt
  let p₀ : SlabPoint Z.M (splittingStart Z.T Z.tolerance 1) Z.T :=
    (Z.p, ⟨Z.T, hstart.le, le_rfl⟩)
  let p₁ : SlabPoint Z.M (splittingStart Z.T Z.tolerance 1) Z.T :=
    (x, ⟨Z.T + -a, h₁, h₂⟩)
  have hK := Z.toLimitRow.heatKernel
  have hg := Z.toLimitRow.locallySmooth
  have hS := Z.toLimitRow.isSolutionOn
  have hflow := Z.toLimitRow.regularSlab
  have ha' : splittingStart Z.T Z.tolerance 1 ≤ splittingStart Z.T δ' 1 := by
    simp only [splittingStart, one_pow, mul_one]
    have := inv_anti₀ Z.tolerance_mem.1 htolδ
    linarith
  have hanchor : -Y ≤ pointedNashEntropy Z.S.base.metric Z.K (Z.T - 1 ^ 2) Z.T Z.p := by
    rw [one_pow]
    exact Z.entropy
  have hbefore : Z.T + -a ≤ Z.T - ε * 1 ^ 2 := by
    have := ha.1
    have := hε.2
    nlinarith
  have hext := IsStrongSplittingMap.exists_strongSplittingMap_succ_of_almostRadial
    (p₀ := p₀) (p₁ := p₁) (A := A) (Y := Y) (ℓ := ℓ) (ζ := ζ) (τ := τ) (β := β₀)
    hy hss hst hS hK hg ha' hflow hε.1 hβ0 le_rfl ⟨hℓ0, hℓ1⟩ hζ0 hsmall hanchor hbefore hτrange
  dsimp only at hext
  -- the transport ball
  have hSR : ∀ s ∈ Ioo (splittingStart Z.T Z.tolerance 1) Z.T, ∀ (w : Z.M)
      (v : TangentSpace 𝓘(ℝ, E) w),
      -2 * ricciTensor (Z.S.base.metric s) w v v ≤
        deriv (fun q => (Z.S.base.metric q).inner w v v) s := by
    intro s hs w v
    have hh := (metricDerivAt Z.S hS ⟨s, hflow hs⟩ w v v).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  have hA0 : 0 < A := by linarith
  have hAa : Z.T - (A * 1) ^ 2 ≤ Z.T + -a := by
    rw [mul_one]
    nlinarith [ha.2]
  have hks' : splittingStart Z.T Z.tolerance 1 ≤ Z.T - (A * 1) ^ 2 := by
    rw [mul_one]
    exact hks
  have hmono := distanceAt_mono Z.S.base.metric Z.K hK hg hSR p₀ p₁ hks' hAa h₂ le_rfl
  have hmem : p₁ ∈ transportBall Z.S.base.metric Z.K hK p₀ (A * 1) := by
    refine ⟨hks', by nlinarith, hAa, ?_, ?_⟩
    · change Z.T + -a ≤ Z.T + (A * 1) ^ 2
      nlinarith [ha.1]
    · exact lt_of_lt_of_eq (lt_of_le_of_lt hmono hW) (mul_one A).symm
  obtain ⟨v, hv⟩ := hext hmem (by simpa only [mul_one] using hmass)
  refine ⟨v, ?_⟩
  have hρeq : β₀ * (ℓ * 1) = ρ := by
    rw [mul_one, hℓ]
    field_simp
  rw [← hρeq]
  exact hv

/-! ## The assembly -/

/-- **Splitting at the chart points, over the transport, radial mass and large-scale
children.** -/
theorem codimTwoTdrrmRowSplit_of_children {n : ℕ}
    (htr : CodimTwoTdrrmRowTransportStatementGen.{u} E n)
    (hmass : CodimTwoTdrrmRowRadialMassStatementGen.{u} E n)
    (hlarge : CodimTwoTdrrmRowSplitLargeStatementGen.{u} E n) :
    CodimTwoTdrrmRowSplitStatementGen.{u} E n := by
  intro _ hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ L hpt χ hχ yinf q hy hq
    ε hε
  set nE := Module.finrank ℝ E with hnE
  have hnpos : 0 < nE := Nat.pos_of_ne_zero (NeZero.ne _)
  set η := splittingExtensionWeakTolerance ε with hη
  have hηspec := splittingExtensionWeakTolerance_spec hε.1
  set β₀ := splittingExtensionScaleFactor nE η with hβ₀
  have hβ0 : 0 < β₀ := (splittingExtensionScaleFactor_spec nE
    (show η ∈ Ioc (0 : ℝ) 1 from ⟨hηspec.1.1, hηspec.1.2.trans (by norm_num)⟩)).1.1
  obtain ⟨βL, hβL, hL⟩ := hlarge hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ L
    hpt χ hχ yinf q hy hq ε hε (β₀ / 2) (half_pos hβ0)
  refine ⟨min (β₀ / 2) βL, lt_min (half_pos hβ0) hβL, fun z hz ρ hρ => ?_⟩
  have hsq : 0 ≤ Real.sqrt (q z) := Real.sqrt_nonneg _
  by_cases hsmallρ : ρ < β₀ / 2
  swap
  · exact hL z hz ρ ⟨le_of_not_gt hsmallρ,
      hρ.2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hsq)⟩
  -- small scales: `Prop_extending_splitting_maps_almost_radial` at `r = 1`
  have hρ0 : 0 < ρ := hρ.1
  obtain ⟨A₀, hA₀⟩ := htr hdim Y X htol φ R C hRC a ha σ hσ L hpt z
  set A : ℝ := max (A₀ + 1) 2 with hAdef
  have hA2 : 2 ≤ A := le_max_right _ _
  obtain ⟨τ₀, hτ₀, hM⟩ := hmass hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC a ha σ hσ L
    hpt χ hχ yinf q hy hq z hz
  set ℓ := ρ / β₀ with hℓ
  have hℓ0 : 0 < ℓ := div_pos hρ0 hβ0
  set τ := min τ₀ (ℓ ^ 2 / (8 * (nE : ℝ))) with hτ
  have hτ0 : 0 < τ := lt_min hτ₀ (by positivity)
  set ζ := τ / ℓ ^ 2 with hζ
  have hζ0 : 0 < ζ := div_pos hτ0 (by positivity)
  have hθ := (splittingExtensionThreshold_spec nE Y A hε.1 hℓ0 hβ0 hζ0).2.2.2.1
  have hψ : Tendsto (fun i => φ (σ (χ i))) atTop atTop :=
    (hRC.1.comp (hσ.comp hχ)).tendsto_atTop
  have hmax : Tendsto (fun i => max (X i).tolerance (δ i)) atTop (𝓝 0) := by
    have h := htol.max hδ
    rwa [max_self] at h
  have hℓq : ℓ ^ 2 ≤ q z / 2 := by
    have h1 : ρ ≤ β₀ / 2 * Real.sqrt (q z) :=
      hρ.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hsq)
    have h2 : ℓ ≤ Real.sqrt (q z) / 2 := by
      rw [hℓ, div_le_iff₀ hβ0]
      linarith
    have h3 : ℓ ^ 2 ≤ (Real.sqrt (q z) / 2) ^ 2 := pow_le_pow_left₀ hℓ0.le h2 2
    have h4 : (Real.sqrt (q z) / 2) ^ 2 = q z / 4 := by
      rw [div_pow, Real.sq_sqrt hz.le]
      norm_num
    rw [h4] at h3
    linarith
  filter_upwards [hψ.eventually hst, hψ.eventually hss,
    (hmax.comp hψ).eventually (ge_mem_nhds hθ),
    CodimTwoBadRowGen.eventually_splittingStart_le htol hψ (A ^ 2) 1 1,
    CodimTwoBadRowGen.eventually_splittingStart_le htol hψ a 1 1,
    hχ.tendsto_atTop.eventually hA₀, hM τ ⟨hτ0, min_le_left _ _⟩]
    with i hsti hssi hθi hks h1 hWi hMi
  set Z := X (φ (σ (χ i))) with hZ
  have htolpos : 0 < Z.tolerance := Z.tolerance_mem.1
  have hδ'1 : max Z.tolerance (δ (φ (σ (χ i)))) < 1 :=
    max_lt Z.tolerance_mem.2 hssi.epsilon_lt_one
  simp only [splittingStart, one_pow, mul_one, inv_one] at hks h1
  have hks' : splittingStart Z.T Z.tolerance 1 ≤ Z.T - A ^ 2 := by
    simp only [splittingStart, one_pow, mul_one]
    linarith
  have h₁ : splittingStart Z.T Z.tolerance 1 ≤ Z.T + -a := by
    simp only [splittingStart, one_pow, mul_one]
    linarith
  have h₂ : Z.T + -a ≤ Z.T := by linarith [ha.1]
  have hW := hWi h₁ h₂
  obtain ⟨v, hv⟩ := Z.isStronglySplit_of_almostRadial (y (φ (σ (χ i)))) (L.chart (χ i) z)
    ((hsplitY (φ (σ (χ i)))).mono htolpos (le_max_left _ _))
    (hssi.mono (le_max_right _ _) hδ'1) (hsti.mono (le_max_right _ _) hδ'1)
    (le_max_left _ _) hε ha hρ0 (by linarith) hA2 hτ₀ hθi hks' h₁ h₂
    (by linarith [le_max_left (A₀ + 1) 2]) (hℓq.trans hMi)
  have hdimk : ((n : ℤ)).toNat = codimTwoSplitDim n + 1 := by
    have : 1 ≤ n := by omega
    simp only [codimTwoSplitDim]
    omega
  exact ⟨fun j => v (finCongr hdimk j), hv.reindex (finCongr hdimk).toEmbedding⟩

end RicciFlow.Bamler.Structure
