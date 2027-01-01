/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoGoodRegionChildren

/-! # Tightness of the row measures at a good cone slice

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`,
lines 5889–5895 (the `𝔽`-limit and `ν^∞_t(𝒮_t) = 0` for almost every `t < 0`) and
lines 5944–5954 (the choice of a time `t ∈ (-2, -1)` with `ν^∞_t(𝒮_t) = 0` and the
exhaustion `ν^i_t(M_i \ V'_i) → 0`). Row time `Tᵢ - a` is limit time `-a`
(`slabConjugate_probability`).

The frozen child `CodimTwoConeTightnessStatementGen E n` is closed here
(`codimTwoConeTightnessGen_of_children`) over:

* reused, from `CodimTwoGoodRegionChildren.lean`: `exists_isBadRowSlabLimit` (proved) and
  the open child `CodimTwoLimitSingularNullGen E n` (`ν^∞_s(𝒮_s) = 0` for a.e. `s < 0`);
* new, at a single age `a ∈ (1, 2)`, since the frozen children
  `RegularPartSmoothConvergenceStatement` and `CodimTwoKernelTailGen` only cover the
  bands `[T - 2θ, T - θ]` with `θ ≤ 1/4` (ages at most `1/2`) and give band majorants,
  not a fixed slice:
  * `RegularPartSmallRadiusAtAgeStatement E n` (smooth convergence on `ℛ_{-a}`);
  * `CodimTwoKernelTailAtAgeGen E n` (kernel tail at age `a`), which bounds the
    potential tail through `f = -log K - (n/2) log(4πa)`;
  * `CodimTwoRadialNullAtAgeGen E n` (`{q∞ = 0}` is `ν^∞_{-a}`-null).

The selection of the age and of the subsequence, the bridge from the kernel tail to the
potential tail, and the union bound are proved.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-- The singular part of a limit pair is null at the time `t` for its distinguished
conjugate heat flow: `ν^∞_t(𝒮_t) = 0`. -/
def SingularNullAt (R : MetricFlowPair.{u} (Iic (0 : ℝ))) (t : ℝ) : Prop :=
  ∀ ht : t ∈ R.times,
    (R.conjugate.probability ⟨t, ht⟩ : Measure (R.flow.Slice ⟨t, ht⟩))
      {x | (⟨⟨t, ht⟩, x⟩ : R.flow.SpaceTime) ∈ R.flow.singularPart} = 0

/-! ## The new children -/

variable (E) in
/-- **Child (smooth convergence on `ℛ` at one slice, lines 5893–5895 and 5946–5949; Paper
II Theorems 9.31 and 9.58).** Along an `𝔽`-limit `(φ, R, C)` of bad rows with tolerances
tending to zero, at an age `a ∈ (1, 2)` with `ν^∞_{-a}(𝒮_{-a}) = 0`, the row points of
small curvature radius at time `Tᵢ - a` carry little mass: compact subsets of
`ℛ_{-a}` of almost full `ν^∞_{-a}`-mass are smooth limits of row regions of curvature
radius bounded below, and the slice measures converge there. -/
def RegularPartSmallRadiusAtAgeStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2, SingularNullAt R (-a) →
        ∀ η : ℝ, 0 < η → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ᶠ k in atTop,
          (X (φ k)).sliceMeasure ((X (φ k)).T - a)
            {x | curvatureRadius (X (φ k)).S x ((X (φ k)).T - a) < ENNReal.ofReal r₀} ≤
              ENNReal.ofReal η

variable (E) in
/-- **Child (kernel tail at one age; Paper I Gaussian and volume upper bounds).** Along
bad rows with tolerances tending to zero, at a fixed age `a ∈ (1, 2)`, the conjugate mass
of the set where the kernel density is below `δ` is uniformly small for small `δ`. This
is `CodimTwoKernelTailGen` at the age `a`, outside its bands `θ ≤ 1/4`. -/
def CodimTwoKernelTailAtAgeGen (n : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ a ∈ Ioo (1 : ℝ) 2, ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop,
      (X i).sliceMeasure ((X i).T - a) {x | (X i).K (X i).p (X i).T x ((X i).T - a) < δ} ≤
        ENNReal.ofReal η

variable (E) in
/-- **Child (`{q∞ = 0}` is null, lines 5917–5935 and 5944–5949).** Along an `𝔽`-limit
`(φ, R, C)` of bad rows with tolerances tending to zero, strong splitting maps, and almost
staticity and selfsimilarity at `δᵢ → 0`, at an age `a ∈ (1, 2)` with
`ν^∞_{-a}(𝒮_{-a}) = 0`, after a further subsequence the row points with
`qᵢ = 4τ(fᵢ - Wᵢ) - Σ (yʲᵢ)² < ρ` at time `Tᵢ - a` carry little mass for small `ρ`.
Source route: after a subsequence `qᵢ → q∞` locally smoothly on `ℛ`
(`Thm_limit_from_strong_splitting`); by `Thm_limit_from_almost_cone`, `∇²q∞` has rank one
on `ℛ_{-a}`, so `{q∞ = 0} ∩ ℛ_{-a}` is `ν^∞_{-a}`-null, and `𝒮_{-a}` is null. -/
def CodimTwoRadialNullAtAgeGen (n : ℕ) : Prop :=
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
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2, SingularNullAt R (-a) →
        ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ k in atTop,
          (X (φ (ψ k))).sliceMeasure ((X (φ (ψ k))).T - a)
            {x | (X (φ (ψ k))).radial (y (φ (ψ k))) ((X (φ (ψ k))).T - a) x < ρ} ≤
              ENNReal.ofReal η

/-! ## Glue -/

/-- A full-measure set of times meets `(-2, -1)`. -/
theorem exists_mem_Ioo_of_ae {P : ℝ → Prop} (h : ∀ᵐ s ∂(volume : Measure ℝ), P s) :
    ∃ s ∈ Ioo (-2 : ℝ) (-1), P s := by
  have hne : (volume.restrict (Ioo (-2 : ℝ) (-1))) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo]
    norm_num
  have : (ae (volume.restrict (Ioo (-2 : ℝ) (-1)))).NeBot := ae_neBot.mpr hne
  exact ((ae_restrict_mem measurableSet_Ioo).and (ae_restrict_of_ae h)).exists

/-- Points of large potential have small kernel density. -/
theorem CodimTwoBadRowGen.kernel_lt_of_potential_gt {n : ℕ} {Y : ℝ}
    (Z : CodimTwoBadRowGen.{u} E n Y) {t δ L : ℝ} (hδ : 0 < δ)
    (hL : -Real.log δ - (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (Z.T - t)) ≤ L)
    {x : Z.M} (hx : L < Z.potential t x) : Z.K Z.p Z.T x t < δ := by
  by_contra h
  push Not at h
  have hK : 0 < Z.K Z.p Z.T x t := hδ.trans_le h
  have hlog : Real.log δ ≤ Real.log (Z.K Z.p Z.T x t) := Real.log_le_log hδ h
  have hpot : Z.potential t x = -Real.log (Z.K Z.p Z.T x t) -
      (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (Z.T - t)) := rfl
  linarith

/-- **The tightness child over its children.** -/
theorem codimTwoConeTightnessGen_of_children {n : ℕ}
    (hNull : CodimTwoLimitSingularNullGen.{u} E n)
    (hRad : RegularPartSmallRadiusAtAgeStatement.{u} E n)
    (hTail : CodimTwoKernelTailAtAgeGen.{u} E n)
    (hQ : CodimTwoRadialNullAtAgeGen.{u} E n) :
    CodimTwoConeTightnessStatementGen.{u} E n := by
  intro hdim Y X y δ hlim hδ hsplit hstat hself s hs
  have : NeZero (Module.finrank ℝ E) :=
    ⟨fun h0 => (X 0).not_finrank_le_one hdim (by omega)⟩
  set X' : ℕ → CodimTwoBadRowGen.{u} E n Y := fun i => X (s i) with hX'
  have hlim' : Tendsto (fun i => (X' i).tolerance) atTop (𝓝 0) :=
    hlim.comp hs.tendsto_atTop
  obtain ⟨φ, R, C, hL⟩ := exists_isBadRowSlabLimit X' hlim'
  have hφ : StrictMono φ := hL.1
  obtain ⟨t, ht, hnt⟩ := exists_mem_Ioo_of_ae (hNull hdim Y X' hlim' φ R C hL)
  have hnull : SingularNullAt R (-(-t)) := by
    rw [neg_neg]
    exact fun hmem => hnt hmem (by linarith [ht.2])
  have ha : -t ∈ Ioo (1 : ℝ) 2 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨ψ, hψ, hq⟩ := hQ hdim Y X' (fun i => y (s i)) (fun i => δ (s i)) hlim'
    (hδ.comp hs.tendsto_atTop) (fun i => hsplit (s i)) (hs.tendsto_atTop.eventually hstat)
    (hs.tendsto_atTop.eventually hself) φ R C hL (-t) ha hnull
  have hr := hRad hdim Y X' hlim' φ R C hL (-t) ha hnull
  have hlimφψ : Tendsto (fun k => (X' (φ (ψ k))).tolerance) atTop (𝓝 0) :=
    hlim'.comp (hφ.comp hψ).tendsto_atTop
  refine ⟨-t, ha, φ ∘ ψ, hφ.comp hψ, ?_⟩
  intro η hη
  have hη3 : 0 < η / 3 := by positivity
  obtain ⟨ρq, hρq, hqk⟩ := hq (η / 3) hη3
  obtain ⟨r₀, hr₀, hrk⟩ := hr (η / 3) hη3
  obtain ⟨δ₀, hδ₀, htk⟩ := hTail hdim Y (fun k => X' (φ (ψ k))) hlimφψ (-t) ha (η / 3) hη3
  set c : ℝ := -Real.log δ₀ - (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * -t)
  set ρ : ℝ := min (min ρq r₀) (|c| + 1)⁻¹ with hρdef
  have hρ : 0 < ρ := lt_min (lt_min hρq hr₀) (by positivity)
  have hcρ : c ≤ ρ⁻¹ := by
    have h1 : ρ ≤ (|c| + 1)⁻¹ := min_le_right _ _
    have h2 : |c| + 1 ≤ ρ⁻¹ := by
      rw [le_inv_comm₀ (by positivity) hρ]
      exact h1
    linarith [le_abs_self c]
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [hqk, hψ.tendsto_atTop.eventually hrk, htk] with k hqk' hrk' htk'
  set Z := X' (φ (ψ k)) with hZ
  change Z.sliceMeasure (Z.T - -t) (Z.coneGoodSet (y (s (φ (ψ k)))) (Z.T - -t) ρ)ᶜ ≤
    ENNReal.ofReal η
  have hsub : (Z.coneGoodSet (y (s (φ (ψ k)))) (Z.T - -t) ρ)ᶜ ⊆
      ({x | curvatureRadius Z.S x (Z.T - -t) < ENNReal.ofReal r₀} ∪
        {x | Z.K Z.p Z.T x (Z.T - -t) < δ₀}) ∪
        {x | Z.radial (y (s (φ (ψ k)))) (Z.T - -t) x < ρq} := by
    intro x hx
    simp only [CodimTwoBadRowGen.coneGoodSet, mem_compl_iff, mem_ofPred_eq, not_and_or,
      not_le] at hx
    rcases hx with h | h | h
    · refine Or.inl (Or.inl ?_)
      exact h.trans_le (ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (min_le_right _ _)))
    · refine Or.inl (Or.inr ?_)
      refine Z.kernel_lt_of_potential_gt hδ₀ ?_ (hcρ.trans_lt h)
      have : Z.T - (Z.T - -t) = -t := by ring
      rw [this]
    · exact Or.inr (h.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  calc Z.sliceMeasure (Z.T - -t) (Z.coneGoodSet (y (s (φ (ψ k)))) (Z.T - -t) ρ)ᶜ
      ≤ Z.sliceMeasure (Z.T - -t)
          (({x | curvatureRadius Z.S x (Z.T - -t) < ENNReal.ofReal r₀} ∪
            {x | Z.K Z.p Z.T x (Z.T - -t) < δ₀}) ∪
            {x | Z.radial (y (s (φ (ψ k)))) (Z.T - -t) x < ρq}) := measure_mono hsub
    _ ≤ Z.sliceMeasure (Z.T - -t) {x | curvatureRadius Z.S x (Z.T - -t) < ENNReal.ofReal r₀} +
          Z.sliceMeasure (Z.T - -t) {x | Z.K Z.p Z.T x (Z.T - -t) < δ₀} +
          Z.sliceMeasure (Z.T - -t) {x | Z.radial (y (s (φ (ψ k)))) (Z.T - -t) x < ρq} :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) :=
        add_le_add (add_le_add hrk' htk') hqk'
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add hη3.le hη3.le, ← ENNReal.ofReal_add (by positivity) hη3.le]
        congr 1
        ring

end RicciFlow.Bamler.Structure
