/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoGoodRegion
import RicciFlow.Bamler.Structure.CodimTwoBadRowSource
import RicciFlow.Bamler.Structure.CodimTwoConeSliceLimit
import RicciFlow.Bamler.MetricFlow.RegularPart

/-! # The good-region child over its limit-step children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 5887–5914 (proof of
`Prop_eps_reg_codim_2`, Claim `Cl_eps_static`). The source passes to the `𝔽`-limit
`eq_F_convergence_codim_2` of the bad rows (here `exists_badRowSlabPair_limit`,
packaged as `IsBadRowSlabLimit`), uses the smooth convergence on the regular part `ℛ`
at times below the top, the flatness of `ℛ` (`Thm_limit_from_strong_splitting`), and
`ν^∞_t(𝒮_t) = 0` for almost every `t`. The good regions `U_i` are preimages of compact
subsets of `ℛ`; on the rows we use the concrete region

  `Z.regularScaleSet r₀ δ t = {x | r₀ ≤ r_Rm(x, t) ∧ δ ≤ K(p, T; x, t)}`.

Children (each one source ingredient):

* `CodimTwoLimitRegularFlatGen E n` (lines 5896–5897, Theorem 15.50): the scalar
  curvature of every regular chart of the limit vanishes at times `< 0`.
* `CodimTwoLimitSingularNullGen E n` (lines 5893–5894, `Thm_SS_dimension_bound_limit`):
  for almost every `s < 0`, `ν^∞_s(𝒮_s) = 0`.
* `RegularPartSmoothConvergenceStatement E n` (line 5895, Paper II Theorems 9.31 and
  9.58, at times strictly below the top): the smooth convergence on `ℛ` transports a
  vanishing limit scalar curvature to `|R| → 0` on the regular-scale sets of the band,
  and a null singular part to a small band mass of the small-radius sets.
* `CodimTwoKernelTailGen E n` (Paper I Gaussian and volume upper bounds): the kernel
  tail `{K < δ}` has uniformly small mass.

The glue `codimTwoGoodRegionGen_of_limitChildren` is proved.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-- The regular-scale set of a row at time `t`: points whose curvature radius is at
least `r₀` and at which the conjugate heat kernel based at the pole has density at
least `δ`. -/
def CodimTwoBadRowGen.regularScaleSet {n : ℕ} {Y : ℝ} (Z : CodimTwoBadRowGen.{u} E n Y)
    (r₀ δ t : ℝ) : Set Z.M :=
  {x | ENNReal.ofReal r₀ ≤ curvatureRadius Z.S x t ∧ δ ≤ Z.K Z.p Z.T x t}

/-! ## The limit of bad rows -/

/-- `(φ, R, C)` is an `𝔽`-limit of the bad rows `X`, exactly as produced by
`exists_badRowSlabPair_limit` (`eq_F_convergence_codim_2`). -/
def IsBadRowSlabLimit [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    (X : ℕ → CodimTwoBadRowGen.{u} E n Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
        (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))) : Prop :=
  StrictMono φ ∧ R.times = Iic 0 ∧ R.flow.IsFutureContinuous ∧
    (∀ J ⊆ Iic (0 : ℝ),
      R.CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 (fun _ => 1) 1) ∧
    R.HasSingletonSlice 0 ∧
    (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, TopologicalSpace.SeparableSpace (C.Space t)) ∧
    ConvergesWithinOnCompacts (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
      (fun k => (X (φ k)).slabPair) R) C ∅

/-- `exists_badRowSlabPair_limit` in the packaged form. -/
theorem exists_isBadRowSlabLimit [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C := by
  obtain ⟨φ, hφ, R, hR, hfc, hRb, hp, C, hCc, hCs, hconv⟩ := exists_badRowSlabPair_limit X hlim
  exact ⟨φ, R, C, hφ, hR, hfc, hRb, hp, hCc, hCs, hconv⟩

/-- The regular part of a limit pair has vanishing scalar curvature at times `< 0`, in
every regular chart. -/
def RegularScalarZeroBelowTop (R : MetricFlowPair.{u} (Iic (0 : ℝ))) : Prop :=
  ∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < 0 →
    ∀ y : c.Carrier, metricScalarAt (c.metric s) y = 0

/-- For almost every time `s < 0` the singular part of a limit pair is null for its
distinguished conjugate heat flow. -/
def SingularNullAeBelowTop (R : MetricFlowPair.{u} (Iic (0 : ℝ))) : Prop :=
  ∀ᵐ s ∂(volume : Measure ℝ), ∀ hs : s ∈ R.times, s < 0 →
    (R.conjugate.probability ⟨s, hs⟩ : Measure (R.flow.Slice ⟨s, hs⟩))
      {x | (⟨⟨s, hs⟩, x⟩ : R.flow.SpaceTime) ∈ R.flow.singularPart} = 0

/-! ## The children -/

variable (E) in
/-- **Child (flatness of `ℛ`, `Thm_limit_from_strong_splitting`, lines 5896–5897).**
Every `𝔽`-limit of bad rows with tolerances tending to zero has vanishing scalar
curvature on its regular part at times `< 0`. -/
def CodimTwoLimitRegularFlatGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → RegularScalarZeroBelowTop R

variable (E) in
/-- **Child (the singular part is null, lines 5893–5894).** Every `𝔽`-limit of bad rows
with tolerances tending to zero satisfies `ν^∞_s(𝒮_s) = 0` for almost every `s < 0`. -/
def CodimTwoLimitSingularNullGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → SingularNullAeBelowTop R

variable (E) in
/-- **Child (smooth convergence on `ℛ` below the top, line 5895; Paper II Theorems
9.31 and 9.58).** Along an `𝔽`-limit `(φ, R, C)` of bad rows with tolerances tending to
zero, for each band `[T - 2θ, T - θ]`:

1. if the regular part of `R` has vanishing scalar curvature below the top, then for
   fixed `r₀, δ > 0` the row scalar curvature tends to zero uniformly on the
   regular-scale sets of the band;
2. if the singular part of `R` is null for almost every time below the top, then for
   small `r₀` the conjugate mass of the points of curvature radius below `r₀` has an
   integrable majorant with small band integral. -/
def RegularPartSmoothConvergenceStatement (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ θ ∈ Ioc (0 : ℝ) (1 / 4),
        (RegularScalarZeroBelowTop R →
          ∀ r₀ : ℝ, 0 < r₀ → ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε →
            ∀ᶠ k in atTop, ∀ t ∈ Icc ((X (φ k)).T - 2 * θ) ((X (φ k)).T - θ),
              ∀ x ∈ (X (φ k)).regularScaleSet r₀ δ t,
                |metricScalarAt ((X (φ k)).S.base.metric t) x| ≤ ε) ∧
        (SingularNullAeBelowTop R →
          ∀ η : ℝ, 0 < η → ∃ r₀ : ℝ, 0 < r₀ ∧
            ∀ᶠ k in atTop, ∃ b : ℝ → ℝ,
              (∀ t ∈ Icc ((X (φ k)).T - 2 * θ) ((X (φ k)).T - θ),
                (conjugateKernelMeasure (X (φ k)).S.base.metric (X (φ k)).K (X (φ k)).T
                  (X (φ k)).p t).real
                  {x | curvatureRadius (X (φ k)).S x t < ENNReal.ofReal r₀} ≤ b t) ∧
              IntegrableOn b (Icc ((X (φ k)).T - 2 * θ) ((X (φ k)).T - θ)) ∧
              (∫ t in ((X (φ k)).T - 2 * θ)..((X (φ k)).T - θ), b t) ≤ η)

variable (E) in
/-- **Child (kernel tail; Paper I Gaussian and volume upper bounds).** Along bad rows
with tolerances tending to zero, the conjugate mass of the set where the kernel density
is below `δ` is, for small `δ`, uniformly small over the band. -/
def CodimTwoKernelTailGen (n : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ θ ∈ Ioc (0 : ℝ) (1 / 4), ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ i in atTop, ∀ t ∈ Icc ((X i).T - 2 * θ) ((X i).T - θ),
        (conjugateKernelMeasure (X i).S.base.metric (X i).K (X i).T (X i).p t).real
          {x | (X i).K (X i).p (X i).T x t < δ} ≤ η

/-! ## One row -/

/-- **One row.** If `|R| ≤ ε` on the regular-scale sets of the band, the kernel tail
has mass at most `η` and the small-radius set has mass majorant `b`, then the row has
measurable good regions with complementary mass majorant `η + b`. -/
theorem CodimTwoBadRowGen.exists_goodRegions_of_regularScale {n : ℕ} {Y : ℝ}
    (Z : CodimTwoBadRowGen.{u} E n Y) {θ r₀ δ ε η : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) (1 / 4))
    (b : ℝ → ℝ)
    (hflat : ∀ t ∈ Icc (Z.T - 2 * θ) (Z.T - θ), ∀ x ∈ Z.regularScaleSet r₀ δ t,
      |metricScalarAt (Z.S.base.metric t) x| ≤ ε)
    (htail : ∀ t ∈ Icc (Z.T - 2 * θ) (Z.T - θ),
      (conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p t).real
        {x | Z.K Z.p Z.T x t < δ} ≤ η)
    (hnull : ∀ t ∈ Icc (Z.T - 2 * θ) (Z.T - θ),
      (conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p t).real
        {x | curvatureRadius Z.S x t < ENNReal.ofReal r₀} ≤ b t)
    (hbi : IntegrableOn b (Icc (Z.T - 2 * θ) (Z.T - θ))) :
    ∃ (U : ℝ → Set Z.M) (b' : ℝ → ℝ),
      (∀ t, MeasurableSet (U t)) ∧
      (∀ t ∈ Icc (Z.T - 2 * θ) (Z.T - θ), ∀ x ∈ U t,
        |metricScalarAt (Z.S.base.metric t) x| ≤ ε) ∧
      (∀ t ∈ Icc (Z.T - 2 * θ) (Z.T - θ),
        (conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p t).real (U t)ᶜ ≤ b' t) ∧
      IntegrableOn b' (Icc (Z.T - 2 * θ) (Z.T - θ)) ∧
      (∫ t in (Z.T - 2 * θ)..(Z.T - θ), b' t) ≤
        θ * η + ∫ t in (Z.T - 2 * θ)..(Z.T - θ), b t := by
  set ν := fun t => conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p t with hνdef
  have hle : Z.T - 2 * θ ≤ Z.T - θ := by linarith [hθ.1]
  have hstart := Z.start_le_sub_one
  have hband (t : ℝ) (ht : t ∈ Icc (Z.T - 2 * θ) (Z.T - θ)) :
      splittingStart Z.T Z.tolerance 1 ≤ t ∧ t ≤ Z.T :=
    ⟨by linarith [ht.1, hθ.2], by linarith [ht.2, hθ.1]⟩
  refine ⟨fun t => (toMeasurable (ν t) (Z.regularScaleSet r₀ δ t)ᶜ)ᶜ, fun t => η + b t,
    fun t => (measurableSet_toMeasurable _ _).compl, ?_, ?_, ?_, ?_⟩
  · intro t ht x hx
    refine hflat t ht x ?_
    by_contra h
    exact hx (subset_toMeasurable _ _ h)
  · intro t ht
    have : IsProbabilityMeasure (ν t) :=
      Z.heatKernel.isProbabilityMeasure_conjugate (hband t ht).1 (hband t ht).2 le_rfl Z.p
    change (ν t).real (toMeasurable (ν t) (Z.regularScaleSet r₀ δ t)ᶜ)ᶜᶜ ≤ η + b t
    rw [compl_compl, measureReal_def, measure_toMeasurable, ← measureReal_def]
    have hsub : (Z.regularScaleSet r₀ δ t)ᶜ ⊆
        {x | Z.K Z.p Z.T x t < δ} ∪ {x | curvatureRadius Z.S x t < ENNReal.ofReal r₀} := by
      intro x hx
      simp only [CodimTwoBadRowGen.regularScaleSet, mem_compl_iff, mem_ofPred_eq,
        not_and_or, not_le] at hx
      rcases hx with h | h
      · exact Or.inr h
      · exact Or.inl h
    calc (ν t).real (Z.regularScaleSet r₀ δ t)ᶜ
        ≤ (ν t).real ({x | Z.K Z.p Z.T x t < δ} ∪
            {x | curvatureRadius Z.S x t < ENNReal.ofReal r₀}) := measureReal_mono hsub
      _ ≤ (ν t).real {x | Z.K Z.p Z.T x t < δ} +
            (ν t).real {x | curvatureRadius Z.S x t < ENNReal.ofReal r₀} :=
          measureReal_union_le _ _
      _ ≤ η + b t := add_le_add (htail t ht) (hnull t ht)
  · exact (integrableOn_const (by simp)).add hbi
  · have hbI : IntervalIntegrable b volume (Z.T - 2 * θ) (Z.T - θ) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr hbi
    rw [intervalIntegral.integral_add intervalIntegrable_const hbI,
      intervalIntegral.integral_const, smul_eq_mul]
    have : Z.T - θ - (Z.T - 2 * θ) = θ := by ring
    rw [this]

/-! ## Assembly -/

/-- **The good-region child over its limit-step children.** -/
theorem codimTwoGoodRegionGen_of_limitChildren {n : ℕ}
    (hSmooth : RegularPartSmoothConvergenceStatement.{u} E n)
    (hFlat : CodimTwoLimitRegularFlatGen.{u} E n)
    (hNull : CodimTwoLimitSingularNullGen.{u} E n)
    (hTail : CodimTwoKernelTailGen.{u} E n) :
    CodimTwoGoodRegionStatementGen.{u} E n := by
  rw [codimTwoGoodRegionGen_iff_subseq]
  intro hdim Y X hlim θ hθ ε hε
  have : NeZero (Module.finrank ℝ E) :=
    ⟨fun h0 => (X 0).not_finrank_le_one hdim (by omega)⟩
  obtain ⟨φ, R, C, hL⟩ := exists_isBadRowSlabLimit X hlim
  have hφ : StrictMono φ := hL.1
  have hlimφ : Tendsto (fun k => (X (φ k)).tolerance) atTop (𝓝 0) :=
    hlim.comp hφ.tendsto_atTop
  obtain ⟨hS1, hS2⟩ := hSmooth hdim Y X hlim φ R C hL θ hθ
  have hF := hS1 (hFlat hdim Y X hlim φ R C hL)
  have hN := hS2 (hNull hdim Y X hlim φ R C hL)
  obtain ⟨δ, hδ, hT⟩ := hTail hdim Y (fun k => X (φ k)) hlimφ θ hθ (ε / 2) (by positivity)
  obtain ⟨r₀, hr₀, hNk⟩ := hN (ε / 2) (by positivity)
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hT, hNk, hF r₀ hr₀ δ hδ ε hε] with k hTk hNk' hFk
  obtain ⟨b, hb, hbi, hbint⟩ := hNk'
  obtain ⟨U, b', hU, hgood, hb', hbi', hbint'⟩ :=
    (X (φ k)).exists_goodRegions_of_regularScale hθ b hFk hTk hb hbi
  refine ⟨U, b', hU, hgood, hb', hbi', ?_⟩
  have : θ * (ε / 2) ≤ ε / 2 := by nlinarith [hθ.1, hθ.2]
  linarith

/-- **The generic flat-limit scalar step over the limit-step children.** -/
theorem codimTwoFlatLimitScalarGen_of_limitChildren {n : ℕ}
    (hSmooth : RegularPartSmoothConvergenceStatement.{u} E n)
    (hFlat : CodimTwoLimitRegularFlatGen.{u} E n)
    (hNull : CodimTwoLimitSingularNullGen.{u} E n)
    (hTail : CodimTwoKernelTailGen.{u} E n) :
    CodimTwoFlatLimitScalarStatementGen.{u} E n :=
  codimTwoFlatLimitScalarGen_of_goodRegions
    (codimTwoGoodRegionGen_of_limitChildren hSmooth hFlat hNull hTail)

end RicciFlow.Bamler.Structure
