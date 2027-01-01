/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoConeTightness
import RicciFlow.Bamler.Structure.CodimTwoKernelTailAtAge
import RicciFlow.Bamler.Structure.LimitFromStrongSplitting

/-! # The radial function of a bad-row limit has a null zero set

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`,
lines 5915–5949. After a subsequence `qᵢ = 4τ(fᵢ - Wᵢ) - Σ (yʲᵢ)² → q∞` locally smoothly
on `ℛ` (`Thm_limit_from_strong_splitting`, line 5919); by `Thm_limit_from_almost_cone`
(`k = n - 1`, `Δ = 1`) one has `|∇q∞|² = 4q∞` and `∇²q∞ = 2(g∞ - Σ dy∞ ⊗ dy∞)`, of rank
one, on `ℛ`; and the row measures concentrate on the chart images of compact subsets of
`ℛ_t` at a time with `ν^∞_t(𝒮_t) = 0` (`eq_M_minus_V_i_0`, line 5945).

The frozen child `CodimTwoRadialNullAtAgeGen E n` is closed here
(`codimTwoRadialNullAtAgeGen_of_children`) over:

* reused: the open child `RegularPartSmallRadiusAtAgeStatement E n` and the proved
  `codimTwoKernelTailAtAgeGen` (both in the tightness files), which control the points of
  small curvature radius and of small kernel density;
* new: `CodimTwoRadialSliceLimitStatement E n`, the slice limit data
  `RadialSliceLimit` (the convergence `qᵢ → q∞` on compacta of `ℛ_{-a}`, the mass of
  regular-scale points outside the chart images, and the identities `q∞ ≥ 0`,
  `∇²q∞ ≠ 0` of `Thm_limit_from_almost_cone`);
* new, generic: `HessianZeroSetNullStatement`, the critical zero set of a `C²` function
  with nonzero Hessian is volume-null. This is the text of
  `RicciFlow.Geometry.Manifold.riemannianVolumeMeasure_zeroSet_eq_zero_of_hessTensorAt_ne_zero`
  (C1-03), which is not imported by this checkout.

Proved here: `dq∞ = 0` on `{q∞ = 0}` (minimum), `ν^∞({q∞ ≤ 0}) = 0` (absolute
continuity), the choice of the level and of a compact set of almost full mass
(continuity of the finite measure, σ-compactness), and the union bound.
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

/-! ## The generic zero-set child -/

/-- **Child (generic, C1-03).** On a Hausdorff σ-compact Riemannian manifold, if a `C²`
function `q` has `dq = 0` and a nonzero Hessian at every zero, then `{q = 0}` has
Riemannian volume zero. (Proof: at a critical point a nonzero Hessian gives a chart
derivative `∂_b(q ∘ φ⁻¹)` with nonzero differential, whose zero set is a `C¹`
hypersurface; second countability.) Identical in content to the accepted theorem
`riemannianVolumeMeasure_zeroSet_eq_zero_of_hessTensorAt_ne_zero` of the main
checkout. -/
def HessianZeroSetNullStatement : Prop :=
  ∀ (d : ℕ) (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric (𝓡 d) N) (q : N → ℝ), ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) 2 q →
    (∀ x, q x = 0 → mfderiv (𝓡 d) 𝓘(ℝ, ℝ) q x = 0) →
    (∀ x, q x = 0 → DifferentialGeometry.Geometry.Connection.hessTensorAt g q x ≠ 0) →
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 d) N g
      {x | q x = 0} = 0

/-! ## The slice limit data -/

/-- **The radial slice limit at age `a`** along `φ` (lines 5915–5949). The carrier is the
regular part `ℛ_{-a}` of the limit slice with its metric `g∞_{-a}`, `limitMeasure` is
`ν^∞_{-a}` on it (`= v dg∞` by condition (5) of a regular chart), `chart k` are the maps
`ψᵢ` of the smooth convergence on `ℛ` (Paper II, Theorems 9.31 and 9.58), and `q` is
`q∞`. Fields:

* `radial_converges`: `qᵢ ∘ ψᵢ → q∞` uniformly on compacta, along `φ ∘ subseq`
  (`Thm_limit_from_strong_splitting`, line 5919, and the convergence `Wᵢ → W∞`);
* `mass`: regular-scale row points outside the chart image of a compact `K` carry at most
  `ν^∞(Kᶜ) + ε` (`eq_M_minus_V_i_0`; uses `ν^∞_{-a}(𝒮_{-a}) = 0` and the convergence of
  the densities and volume forms on compacta);
* `nonneg`, `hess_ne_zero`: `q∞ = |∇q∞|²/4 ≥ 0` and `∇²q∞ = 2(g∞ - Σ dy∞ ⊗ dy∞) ≠ 0`
  (`Thm_limit_from_almost_cone`, rank `Δ = 1`). -/
structure RadialSliceLimit {n : ℕ} {Y : ℝ} (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (φ : ℕ → ℕ) (a : ℝ) where
  /-- The further subsequence. -/
  subseq : ℕ → ℕ
  strictMono : StrictMono subseq
  /-- The dimension of `ℛ_{-a}`. -/
  dim : ℕ
  /-- The regular part `ℛ_{-a}`. -/
  Carrier : Type u
  [topologicalSpace : TopologicalSpace Carrier]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin dim)) Carrier]
  [isManifold : IsManifold (𝓡 dim) ∞ Carrier]
  [t2Space : T2Space Carrier]
  [sigmaCompactSpace : SigmaCompactSpace Carrier]
  /-- The limit metric `g∞_{-a}`. -/
  metric : SmoothRiemannianMetric (𝓡 dim) Carrier
  /-- The limit measure `ν^∞_{-a}` on `ℛ_{-a}`. -/
  limitMeasure : @Measure Carrier (borel Carrier)
  limitMeasure_ne_top : limitMeasure univ ≠ ⊤
  absolutelyContinuous : limitMeasure ≪
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure (𝓡 dim) Carrier metric
  /-- The maps `ψᵢ` into the rows. -/
  chart : ∀ k, Carrier → (X (φ (subseq k))).M
  /-- The limit radial function `q∞`. -/
  q : Carrier → ℝ
  q_smooth : ContMDiff (𝓡 dim) 𝓘(ℝ, ℝ) ∞ q
  radial_converges : ∀ K : Set Carrier, IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
    ∀ z ∈ K, |(X (φ (subseq k))).radial (y (φ (subseq k))) ((X (φ (subseq k))).T - a)
      (chart k z) - q z| ≤ ε
  mass : ∀ r₀ δ₀ : ℝ, 0 < r₀ → 0 < δ₀ → ∀ K : Set Carrier, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k in atTop, (X (φ (subseq k))).sliceMeasure ((X (φ (subseq k))).T - a)
      ((X (φ (subseq k))).regularScaleSet r₀ δ₀ ((X (φ (subseq k))).T - a) \ chart k '' K) ≤
        limitMeasure Kᶜ + ENNReal.ofReal ε
  nonneg : ∀ z, 0 ≤ q z
  hess_ne_zero : ∀ z, DifferentialGeometry.Geometry.Connection.hessTensorAt metric q z ≠ 0

attribute [instance] RadialSliceLimit.topologicalSpace RadialSliceLimit.chartedSpace
  RadialSliceLimit.isManifold RadialSliceLimit.t2Space RadialSliceLimit.sigmaCompactSpace

variable (E) in
/-- **Child (radial slice limit, lines 5915–5949).** Along an `𝔽`-limit `(φ, R, C)` of
bad rows with tolerances tending to zero, strong splitting maps, and almost staticity and
selfsimilarity at `δᵢ → 0`, at an age `a ∈ (1, 2)` with `ν^∞_{-a}(𝒮_{-a}) = 0`, a radial
slice limit exists: `qᵢ → q∞` on `ℛ_{-a}` after a subsequence
(`Thm_limit_from_strong_splitting`, Paper II 9.31/9.58), the rows concentrate on chart
images of compacta (`eq_M_minus_V_i_0`), and `q∞ ≥ 0`, `∇²q∞ ≠ 0`
(`Thm_limit_from_almost_cone`). -/
def CodimTwoRadialSliceLimitStatement (n : ℕ) : Prop :=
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
        Nonempty (RadialSliceLimit X y φ a)

/-! ## Glue -/

/-- A nonnegative function on a boundaryless manifold has vanishing differential at its
zeros. -/
theorem mfderiv_eq_zero_of_nonneg_of_eq_zero {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] {q : N → ℝ} (hq : ∀ z, 0 ≤ q z) {x : N}
    (hx : q x = 0) : mfderiv (𝓡 d) 𝓘(ℝ, ℝ) q x = 0 := by
  by_cases hd : MDifferentiableAt (𝓡 d) 𝓘(ℝ, ℝ) q x
  · have hmin : IsLocalMin (writtenInExtChartAt (𝓡 d) 𝓘(ℝ, ℝ) x q)
        ((extChartAt (𝓡 d) x) x) := by
      refine Filter.Eventually.of_forall fun w => ?_
      simp [writtenInExtChartAt, hx, hq]
    have h0 : fderivWithin ℝ (writtenInExtChartAt (𝓡 d) 𝓘(ℝ, ℝ) x q) (range (𝓡 d))
        ((extChartAt (𝓡 d) x) x) = 0 := by
      rw [ModelWithCorners.range_eq_univ, fderivWithin_univ]
      exact hmin.fderiv_eq_zero
    simp only [mfderiv, hd, ↓reduceIte]
    rw [h0]
    simp
  · exact mfderiv_zero_of_not_mdifferentiableAt hd

namespace RadialSliceLimit

variable {n : ℕ} {Y : ℝ} {X : ℕ → CodimTwoBadRowGen.{u} E n Y}
  {y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ} {φ : ℕ → ℕ} {a : ℝ}

/-- `ν^∞({q∞ ≤ 0}) = 0`: `{q∞ ≤ 0} = {q∞ = 0}` is volume-null, and `ν^∞ ≪ dg∞`. -/
theorem limitMeasure_nonpos_eq_zero (hZ : HessianZeroSetNullStatement.{u})
    (S : RadialSliceLimit X y φ a) : S.limitMeasure {z | S.q z ≤ 0} = 0 := by
  have hvol := hZ S.dim S.Carrier S.metric S.q (S.q_smooth.of_le (by norm_cast))
    (fun z hz => mfderiv_eq_zero_of_nonneg_of_eq_zero S.nonneg hz)
    (fun z _ => S.hess_ne_zero z)
  have hsub : {z | S.q z ≤ 0} ⊆ {z | S.q z = 0} := fun z hz =>
    le_antisymm hz (S.nonneg z)
  exact S.absolutelyContinuous (measure_mono_null hsub hvol)

/-- A compact set of almost full limit mass on which `q∞` is bounded below. -/
theorem exists_isCompact_le_q (hZ : HessianZeroSetNullStatement.{u})
    (S : RadialSliceLimit X y φ a) {η : ℝ} (hη : 0 < η) :
    ∃ K : Set S.Carrier, IsCompact K ∧ ∃ c : ℝ, 0 < c ∧ (∀ z ∈ K, c ≤ S.q z) ∧
      S.limitMeasure Kᶜ ≤ ENNReal.ofReal η := by
  let _ : MeasurableSpace S.Carrier := borel _
  have _ : BorelSpace S.Carrier := ⟨rfl⟩
  have hcont : Continuous S.q := S.q_smooth.continuous
  have hfin : ∀ s : Set S.Carrier, S.limitMeasure s ≠ ⊤ := fun s =>
    ne_top_of_le_ne_top S.limitMeasure_ne_top (measure_mono (subset_univ s))
  have hη2 : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 2) := ENNReal.ofReal_pos.mpr (by positivity)
  -- the level
  have hA : Tendsto (fun m : ℕ => S.limitMeasure {z | S.q z ≤ 1 / ((m : ℝ) + 1)}) atTop
      (𝓝 (S.limitMeasure (⋂ m : ℕ, {z | S.q z ≤ 1 / ((m : ℝ) + 1)}))) := by
    refine tendsto_measure_iInter_atTop
      (fun m => (measurableSet_le hcont.measurable measurable_const).nullMeasurableSet)
      ?_ ⟨0, hfin _⟩
    intro m m' hmm' z hz
    change S.q z ≤ 1 / ((m : ℝ) + 1)
    refine le_trans (show S.q z ≤ 1 / ((m' : ℝ) + 1) from hz)
      (one_div_le_one_div_of_le (by positivity) ?_)
    exact_mod_cast Nat.add_le_add_right hmm' 1
  have hI : S.limitMeasure (⋂ m : ℕ, {z | S.q z ≤ 1 / ((m : ℝ) + 1)}) = 0 := by
    refine measure_mono_null ?_ (S.limitMeasure_nonpos_eq_zero hZ)
    intro z hz
    simp only [mem_iInter, mem_ofPred_eq] at hz
    by_contra hpos
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (not_le.mp (show ¬S.q z ≤ 0 from hpos))
    exact absurd (hz m) (not_le.mpr hm)
  rw [hI] at hA
  obtain ⟨m, hm⟩ := (hA.eventually (gt_mem_nhds hη2)).exists
  -- the compact set
  have hB : Tendsto (fun j => S.limitMeasure (compactCovering S.Carrier j)ᶜ) atTop
      (𝓝 (S.limitMeasure (⋂ j, (compactCovering S.Carrier j)ᶜ))) :=
    tendsto_measure_iInter_atTop
      (fun j => (isCompact_compactCovering S.Carrier j).isClosed.measurableSet.compl
        |>.nullMeasurableSet)
      (fun i j hij => compl_subset_compl.mpr (compactCovering_subset S.Carrier hij))
      ⟨0, hfin _⟩
  rw [← compl_iUnion, iUnion_compactCovering, compl_univ, measure_empty] at hB
  obtain ⟨j, hj⟩ := (hB.eventually (gt_mem_nhds hη2)).exists
  set c : ℝ := 1 / ((m : ℝ) + 1) with hc
  refine ⟨compactCovering S.Carrier j ∩ {z | c ≤ S.q z},
    (isCompact_compactCovering S.Carrier j).inter_right (isClosed_le continuous_const hcont),
    c, by positivity, fun z hz => hz.2, ?_⟩
  have hsub : (compactCovering S.Carrier j ∩ {z | c ≤ S.q z})ᶜ ⊆
      (compactCovering S.Carrier j)ᶜ ∪ {z | S.q z ≤ c} := by
    intro z hz
    simp only [compl_inter, mem_union, mem_compl_iff, mem_ofPred_eq, not_le] at hz ⊢
    exact hz.imp id le_of_lt
  calc S.limitMeasure (compactCovering S.Carrier j ∩ {z | c ≤ S.q z})ᶜ
      ≤ S.limitMeasure ((compactCovering S.Carrier j)ᶜ ∪ {z | S.q z ≤ c}) := measure_mono hsub
    _ ≤ S.limitMeasure (compactCovering S.Carrier j)ᶜ + S.limitMeasure {z | S.q z ≤ c} :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hj.le hm.le
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end RadialSliceLimit

/-- **The radial zero-set child over its children.** -/
theorem codimTwoRadialNullAtAgeGen_of_children {n : ℕ}
    (hRad : RegularPartSmallRadiusAtAgeStatement.{u} E n)
    (hS : CodimTwoRadialSliceLimitStatement.{u} E n)
    (hZ : HessianZeroSetNullStatement.{u}) :
    CodimTwoRadialNullAtAgeGen.{u} E n := by
  intro _ hdim Y X y δ hlim hδ hsplit hstat hself φ R C hL a ha hnull
  obtain ⟨S⟩ := hS hdim Y X y δ hlim hδ hsplit hstat hself φ R C hL a ha hnull
  refine ⟨S.subseq, S.strictMono, fun η hη => ?_⟩
  have hη4 : 0 < η / 4 := by positivity
  obtain ⟨r₀, hr₀, hrk⟩ := hRad hdim Y X hlim φ R C hL a ha hnull (η / 4) hη4
  have hlimφψ : Tendsto (fun k => (X (φ (S.subseq k))).tolerance) atTop (𝓝 0) :=
    hlim.comp (hL.1.comp S.strictMono).tendsto_atTop
  obtain ⟨δ₀, hδ₀, htk⟩ := codimTwoKernelTailAtAgeGen.{u} (E := E) n hdim Y
    (fun k => X (φ (S.subseq k))) hlimφψ a ha (η / 4) hη4
  obtain ⟨K, hK, c, hc, hKc, hνK⟩ := S.exists_isCompact_le_q hZ hη4
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [S.strictMono.tendsto_atTop.eventually hrk, htk,
    S.radial_converges K hK (c / 2) (by positivity), S.mass r₀ δ₀ hr₀ hδ₀ K hK (η / 4) hη4]
    with k h1 h2 h3 h4
  set Z := X (φ (S.subseq k)) with hZdef
  have hsub : {x | Z.radial (y (φ (S.subseq k))) (Z.T - a) x < c / 2} ⊆
      ({x | curvatureRadius Z.S x (Z.T - a) < ENNReal.ofReal r₀} ∪
        {x | Z.K Z.p Z.T x (Z.T - a) < δ₀}) ∪
        (Z.regularScaleSet r₀ δ₀ (Z.T - a) \ S.chart k '' K) := by
    intro x hx
    by_cases hr : curvatureRadius Z.S x (Z.T - a) < ENNReal.ofReal r₀
    · exact Or.inl (Or.inl hr)
    by_cases hk : Z.K Z.p Z.T x (Z.T - a) < δ₀
    · exact Or.inl (Or.inr hk)
    refine Or.inr ⟨⟨not_lt.mp hr, not_lt.mp hk⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    have h5 := (abs_le.mp (h3 z hz)).1
    have h6 := hKc z hz
    have h7 : Z.radial (y (φ (S.subseq k))) (Z.T - a) (S.chart k z) < c / 2 := hx
    linarith
  calc Z.sliceMeasure (Z.T - a) {x | Z.radial (y (φ (S.subseq k))) (Z.T - a) x < c / 2}
      ≤ Z.sliceMeasure (Z.T - a)
          (({x | curvatureRadius Z.S x (Z.T - a) < ENNReal.ofReal r₀} ∪
            {x | Z.K Z.p Z.T x (Z.T - a) < δ₀}) ∪
            (Z.regularScaleSet r₀ δ₀ (Z.T - a) \ S.chart k '' K)) := measure_mono hsub
    _ ≤ Z.sliceMeasure (Z.T - a) {x | curvatureRadius Z.S x (Z.T - a) < ENNReal.ofReal r₀} +
          Z.sliceMeasure (Z.T - a) {x | Z.K Z.p Z.T x (Z.T - a) < δ₀} +
          Z.sliceMeasure (Z.T - a) (Z.regularScaleSet r₀ δ₀ (Z.T - a) \ S.chart k '' K) :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) +
          (ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4)) :=
        add_le_add (add_le_add h1 h2) (h4.trans (add_le_add_left hνK _))
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add hη4.le hη4.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end RicciFlow.Bamler.Structure
