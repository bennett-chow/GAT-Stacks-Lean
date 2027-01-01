/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CanonicalSplittingRegularityGeneric
import RicciFlow.Bamler.Structure.CodimTwoSelfsimilarRescaling

/-! # The cone and half-space contradiction of Prop 16.1, generic model

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Prop_eps_reg_codim_2`, lines 5886 and 5915–5976, in the model-generic frame of
`CanonicalSplittingRegularityGeneric.lean`. The proofs are those of
`CodimTwoStaticCone.lean` and `CodimTwoSelfsimilarRescaling.lean` with
`finrank E = n` in place of `finrank_euclideanSpace_fin`.

* `CodimTwoConeSliceGen`: the cone limit at a good slice, charts into the model `E`.
* Open children `CodimTwoConeSliceLimitStatementGen E n` and
  `CodimTwoHalfSpaceDegreeStatementGen E n`, each with a bridge to the canonical
  child at `E = ℝⁿ`.
* Proved: `codimTwoSelfsimilarRescalingGen` (step 1), the link count (step 3), and
  `codimTwoStaticConeContradictionGen_of_children`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

section Gen
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

namespace CodimTwoBadRowGen

variable {n : ℕ} {Y : ℝ}

/-- The unit entropy `Wᵢ = 𝒩_{xᵢ, 0}(1)`. -/
def unitEntropy (X : CodimTwoBadRowGen.{u} E n Y) : ℝ :=
  pointedNashEntropy X.S.base.metric X.K (X.T - 1) X.T X.p

/-- The kernel potential `fᵢ` at time `t`. -/
def potential (X : CodimTwoBadRowGen.{u} E n Y) (t : ℝ) (x : X.M) : ℝ :=
  kernelPotential X.S.base.metric X.K t X.T X.p x

/-- The conjugate heat kernel measure `νᵢ_t` of the pole. -/
def sliceMeasure (X : CodimTwoBadRowGen.{u} E n Y) (t : ℝ) : Measure X.M :=
  conjugateKernelMeasure X.S.base.metric X.K X.T X.p t

/-- The squared gradient norm `|∇u|²` at time `t`. -/
def gradSq (X : CodimTwoBadRowGen.{u} E n Y) (t : ℝ) (u : X.M → ℝ) (x : X.M) : ℝ :=
  (X.S.base.metric t).inner x (gradientFun (X.S.base.metric t) u x)
    (gradientFun (X.S.base.metric t) u x)

/-- The source's `qᵢ = 4τ (fᵢ - Wᵢ) - Σ (yʲ)²` at time `t`. -/
def radial (X : CodimTwoBadRowGen.{u} E n Y) (y : Fin (codimTwoSplitDim n) → ℝ → X.M → ℝ)
    (t : ℝ) (x : X.M) : ℝ :=
  4 * (X.T - t) * (X.potential t x - X.unitEntropy) - ∑ j, y j t x ^ 2

end CodimTwoBadRowGen

/-- `CodimTwoConeSlice` for generic bad rows: the charts land in manifolds modelled
on `E`. -/
structure CodimTwoConeSliceGen {n : ℕ} {Y : ℝ} (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) where
  /-- The selected subsequence. -/
  subsequence : ℕ → ℕ
  /-- Order is retained. -/
  strictMono : StrictMono subsequence
  /-- The limit `W∞` of the unit entropies. -/
  entropy : ℝ
  /-- The unit entropies converge to `W∞`. -/
  entropy_converges :
    Tendsto (fun i => (X (subsequence i)).unitEntropy) atTop (𝓝 entropy)
  /-- The age `|t|` of the good slice. -/
  age : ℝ
  /-- The slice lies in `(-2, -1)` relative to the pole time. -/
  age_mem : age ∈ Ioo (1 : ℝ) 2
  /-- The `0`-dimensional link. -/
  Link : Type
  /-- The link is finite. -/
  [fintype : Fintype Link]
  /-- The link is nonempty. -/
  link_nonempty : Nonempty Link
  /-- `eq_vol_link`: `#N = vol N = e^{W∞} vol S⁰`. -/
  link_card : (Fintype.card Link : ℝ) = 2 * Real.exp entropy
  /-- The charts of the copies `ℝ₊ × ℝ^{n-1}` into the rows. -/
  chart : ∀ i, Link → ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n)) →
    (X (subsequence i)).M
  /-- The charts are smooth on the open half-space. -/
  chart_smooth : ∀ i (a : Link),
    ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n)))
      𝓘(ℝ, E) ∞ (chart i a) {z | 0 < z.1}
  /-- On compact sets the charts are eventually jointly injective. -/
  chart_injOn : ∀ K : Set (ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n))),
    IsCompact K → K ⊆ {z | 0 < z.1} → ∀ᶠ i in atTop,
      InjOn (fun w : Link × (ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n))) =>
        chart i w.1 w.2) (univ ×ˢ K)
  /-- Smooth convergence of the splitting coordinates to `y∞`. -/
  coordinate_converges : ∀ (a : Link) (j : Fin (codimTwoSplitDim n)),
    MapCInfConvergenceOnCompacts {z | 0 < z.1}
      (fun i z => y (subsequence i) j ((X (subsequence i)).T - age) (chart i a z))
      (fun z => z.2 j)
  /-- Smooth convergence of the potentials to `W∞ + (s² + |y|²)/(4 age)`. -/
  potential_converges : ∀ a : Link,
    MapCInfConvergenceOnCompacts {z | 0 < z.1}
      (fun i z => (X (subsequence i)).potential ((X (subsequence i)).T - age) (chart i a z))
      (fun z => entropy + (z.1 ^ 2 + ‖z.2‖ ^ 2) / (4 * age))
  /-- Tightness of the slice measures on the regular part. -/
  mass : ∀ η : ℝ, 0 < η →
    ∃ K : Set (ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n))),
      IsCompact K ∧ K ⊆ {z | 0 < z.1} ∧ ∀ᶠ i in atTop,
        (X (subsequence i)).sliceMeasure ((X (subsequence i)).T - age)
          (⋃ a, chart i a '' K)ᶜ ≤ ENNReal.ofReal η
  /-- The `L^{4n}` bounds on `∇yʲ` and the `L²` bound on `∇q` at the slice. -/
  gradient_bound : ∃ C : ℝ, ∀ᶠ i in atTop,
    (∀ j, ∫⁻ x, ENNReal.ofReal ((X (subsequence i)).gradSq ((X (subsequence i)).T - age)
        (y (subsequence i) j ((X (subsequence i)).T - age)) x ^ (2 * n))
        ∂(X (subsequence i)).sliceMeasure ((X (subsequence i)).T - age) ≤
      ENNReal.ofReal C) ∧
    ∫⁻ x, ENNReal.ofReal ((X (subsequence i)).gradSq ((X (subsequence i)).T - age)
        ((X (subsequence i)).radial (y (subsequence i)) ((X (subsequence i)).T - age)) x)
        ∂(X (subsequence i)).sliceMeasure ((X (subsequence i)).T - age) ≤
      ENNReal.ofReal C

attribute [instance] CodimTwoConeSliceGen.fintype

variable (E) in
/-- **Child (step 1, selfsimilar rescaling, line 5886)**, generic form. -/
def CodimTwoSelfsimilarRescalingStatementGen (n : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∃ (X' : ℕ → CodimTwoBadRowGen.{u} E n Y) (δ' : ℕ → ℝ),
      Tendsto (fun i => (X' i).tolerance) atTop (𝓝 0) ∧ Tendsto δ' atTop (𝓝 0) ∧
      (∀ᶠ i in atTop, IsAlmostStatic (X' i).S (X' i).K (X' i).T (δ' i) 1 (X' i).p) ∧
      ∀ᶠ i in atTop, IsAlmostSelfsimilar (X' i).S (X' i).K (X' i).T (δ' i) 1 (X' i).p

variable (E) in
/-- **Child (step 2, the cone limit at a good slice, lines 5915–5935 and
5950–5954)**, generic form of `CodimTwoConeSliceLimitStatement`. -/
def CodimTwoConeSliceLimitStatementGen (n : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    Nonempty (CodimTwoConeSliceGen X y)

variable (E) in
/-- **Child (step 4, the degree argument, lines 5947–5976)**, generic form of
`CodimTwoHalfSpaceDegreeStatement`. -/
def CodimTwoHalfSpaceDegreeStatementGen (n : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    ∀ L : CodimTwoConeSliceGen X y, Fintype.card L.Link = 1 → False

/-! ## Step 3: the link is one point -/

/-- Under a uniform negative entropy gap the link has one point (lines 5937–5945). -/
theorem CodimTwoConeSliceGen.card_link_eq_one {n : ℕ} {Y : ℝ}
    {X : ℕ → CodimTwoBadRowGen.{u} E n Y}
    {y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ}
    (L : CodimTwoConeSliceGen X y) {κ : ℝ} (hκ : 0 < κ)
    (hgap : ∀ᶠ i in atTop, (X i).unitEntropy < -κ) :
    Fintype.card L.Link = 1 := by
  have hsub : ∀ᶠ i in atTop, (X (L.subsequence i)).unitEntropy < -κ :=
    L.strictMono.tendsto_atTop.eventually hgap
  have hle : L.entropy ≤ -κ :=
    le_of_tendsto L.entropy_converges (hsub.mono fun _ h => h.le)
  have : Nonempty L.Link := L.link_nonempty
  exact card_eq_one_of_card_eq_two_mul_exp L.link_card (by linarith)

/-! ## Step 1: selfsimilar rescaling -/

/-- One generic bad row whose tolerance and staticity parameter are at most
`η L(η)²` rescales to a bad row at tolerance `η` that is `(η, 1)`-static and
`(η, 1)`-selfsimilar. -/
theorem CodimTwoBadRowGen.exists_selfsimilar_rescaling {n : ℕ} {Y : ℝ}
    (hfin : Module.finrank ℝ E = n)
    (X : CodimTwoBadRowGen.{u} E n Y) {δ η : ℝ} (hη : η ∈ Ioo (0 : ℝ) 1)
    (hst : IsAlmostStatic X.S X.K X.T δ 1 X.p)
    (htol : X.tolerance ≤ η * codimTwoScaleFloor n Y η ^ 2)
    (hδ : δ ≤ η * codimTwoScaleFloor n Y η ^ 2) :
    ∃ X' : CodimTwoBadRowGen.{u} E n Y, X'.tolerance = η ∧
      IsAlmostStatic X'.S X'.K X'.T η 1 X'.p ∧
      IsAlmostSelfsimilar X'.S X'.K X'.T η 1 X'.p := by
  have hn : 2 ≤ n := by
    by_contra hlow
    have htop := curvatureRadius_eq_top_of_finrank_le_one X.S
      (by rw [hfin]; omega) X.p X.T
    exact (lt_top_iff_ne_top.mp (X.bad.trans ENNReal.ofReal_lt_top)) htop
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hε := X.tolerance_mem
  -- the unit slab `[T - 1, T]`
  have hat : splittingStart X.T X.tolerance 1 < X.T :=
    (splitting_time_order hε.1 hε.2 one_pos).1.trans (splitting_time_order hε.1 hε.2 one_pos).2
  have hS : IsSolutionOn X.S := X.flow.isSolutionOn_of_ordConnected X.interval hat X.window
  have hstart : splittingStart X.T X.tolerance 1 ≤ X.T - 1 := by
    have h1 : 1 ≤ X.tolerance⁻¹ := (one_le_inv₀ hε.1).mpr hε.2.le
    simp only [splittingStart, one_pow, mul_one]
    linarith
  have hslab : Icc (X.T - 1) X.T ⊆ X.D.carrier :=
    (Icc_subset_Icc hstart le_rfl).trans X.window
  have hlt : X.T - 1 < X.T := by linarith
  have hK1 := X.kernel (X.T - 1) X.T hlt hslab
  have hg1 : MetricFamilyLocallySmoothOn X.S.base.metric (X.T - 1) X.T :=
    metricFamilyLocallySmoothOn_of_locallySmoothOn X.flow.metric_local_extension hslab
  have hreg1 : Ioo (X.T - 1) X.T ⊆ X.D.regular :=
    ((isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hslab)).trans X.regular
  have hanchor : -Y ≤ pointedNashEntropy X.S.base.metric X.K (X.T - 1 ^ 2) X.T X.p := by
    rw [one_pow]
    exact X.entropy
  -- the selfsimilar radius
  obtain ⟨ρ, hρ, hss⟩ := exists_selfsimilar_scale_in_uniform_interval X.S hS hK1 hg1 le_rfl
    hreg1 hslab (by rw [one_pow]) hη one_pos (σ := 1 / 2) ⟨by norm_num, by norm_num⟩ X.p hanchor
  rw [hfin, mul_one] at hρ
  have hL := codimTwoScaleFloor_pos n Y η
  have hLρ : codimTwoScaleFloor n Y η ≤ ρ := hρ.1
  have hρpos : 0 < ρ := hL.trans_le hLρ
  have hρ1 : ρ ≤ 1 := hρ.2
  have hbudget : η * codimTwoScaleFloor n Y η ^ 2 ≤ η * ρ ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hLρ 2) hη.1.le
  have hbε : X.tolerance * 1 ^ 2 ≤ η * ρ ^ 2 := by rw [one_pow, mul_one]; linarith
  have hbδ : δ * 1 ^ 2 ≤ η * ρ ^ 2 := by rw [one_pow, mul_one]; linarith
  have hst' : IsAlmostStatic X.S X.K X.T η ρ X.p :=
    hst.restrict_radius hρpos hρ1 hbδ hη.2
  -- the parabolic rescaling by `ρ⁻²` about the pole
  let c : ℝ := ρ⁻¹ ^ 2
  have hc : 0 < c := pow_pos (inv_pos.mpr hρpos) 2
  have hTD : X.T ∈ X.D.carrier := hslab ⟨hlt.le, le_rfl⟩
  have hsqrt : Real.sqrt c * ρ = 1 := by
    rw [Real.sqrt_sq (inv_nonneg.mpr hρpos.le), inv_mul_cancel₀ hρpos.ne']
  have hcρ : c * ρ ^ 2 = 1 := by
    simp only [c]
    rw [← mul_pow, inv_mul_cancel₀ hρpos.ne', one_pow]
  have h0 : c * (X.T - X.T) = 0 := by ring
  have h1 : c * (X.T - ρ ^ 2 - X.T) = 0 - 1 := by linear_combination -hcρ
  let Shat := parabolicSolution X.S X.T c hc hTD
  let Khat := rescaledKernel (Module.finrank ℝ E) X.K c X.T
  have hKhat : IsEvolvingHeatKernelOn Shat.base.metric (parabolicInterval X.D X.T c hTD).carrier
      Khat :=
    X.kernel.parabolic_rescale X.flow.metric_local_extension c hc X.T
  have hflowhat : RicciFlow.Geometry.Flow.IsRicciFlowOn Shat.base.metric
      (parabolicInterval X.D X.T c hTD).carrier :=
    X.flow.parabolic c hc X.T
  have hwinhat : Icc (splittingStart 0 η 1) 0 ⊆ (parabolicInterval X.D X.T c hTD).carrier := by
    apply parabolicInterval_Icc_subset_carrier X.T c hc hTD
    have hs : X.T + splittingStart 0 η 1 / c = splittingStart X.T η ρ := by
      simp only [splittingStart, c, one_pow, mul_one, zero_sub, inv_pow, div_inv_eq_mul]
      ring
    rw [hs, zero_div, add_zero]
    exact hst'.time_domain
  -- entropy: `𝒩(ρ²) ≥ 𝒩(1) ≥ -Y`
  have hmono : pointedNashEntropy X.S.base.metric X.K (X.T - 1) X.T X.p ≤
      pointedNashEntropy X.S.base.metric X.K (X.T - ρ ^ 2) X.T X.p := by
    have hanti := pointedNashEntropy_antitoneOn_scale X.S hS hK1 hg1 le_rfl hreg1 hslab
      (by omega) X.p
    have hm1 : (1 : ℝ) ∈ Ioc 0 (X.T - (X.T - 1)) := ⟨one_pos, by linarith⟩
    have hmρ : ρ ^ 2 ∈ Ioc 0 (X.T - (X.T - 1)) :=
      ⟨pow_pos hρpos 2, by nlinarith⟩
    exact hanti hmρ hm1 (by nlinarith)
  have hentropy : pointedNashEntropy Shat.base.metric Khat (0 - 1) 0 X.p =
      pointedNashEntropy X.S.base.metric X.K (X.T - ρ ^ 2) X.T X.p := by
    have h := pointedNashEntropy_parabolic_rescale (s := X.T - ρ ^ 2) (t := X.T) hK1
      (by nlinarith) (by nlinarith [pow_pos hρpos 2]) le_rfl c hc X.T X.p
    rw [h0, h1] at h
    exact h
  -- strong splitting at `(η, ρ)`, rescaled
  have hsplithat : IsStronglySplit Shat.base.metric Khat 0 η 1 X.p ((n : ℤ) - 1) := by
    obtain ⟨y, hy⟩ := X.split
    have h := IsStronglySplit.rescaled ⟨y, hy.restrict_radius hε.1 hρpos hρ1 hbε⟩ hc X.T hη
      hρpos
    rw [h0, hsqrt] at h
    exact h
  -- the bad radius
  have hbadhat : curvatureRadius Shat X.p 0 < ENNReal.ofReal η := by
    have hradius : curvatureRadius Shat X.p 0 =
        ENNReal.ofReal (Real.sqrt c) * curvatureRadius X.S X.p X.T := by
      rw [curvatureRadius_parabolicSolution]
      simp only [parabolicTime, zero_div, add_zero]
    have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    have hsc' : Real.sqrt c = ρ⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hρpos.le)
    have hle : Real.sqrt c * X.tolerance ≤ η := by
      rw [hsc', inv_mul_le_iff₀ hρpos]
      nlinarith [mul_nonneg (mul_nonneg hη.1.le hρpos.le) (sub_nonneg.mpr hρ1)]
    rw [hradius, mul_comm]
    calc curvatureRadius X.S X.p X.T * ENNReal.ofReal (Real.sqrt c) <
          ENNReal.ofReal X.tolerance * ENNReal.ofReal (Real.sqrt c) :=
          ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr hsc).ne' ENNReal.ofReal_ne_top X.bad
      _ = ENNReal.ofReal (X.tolerance * Real.sqrt c) := (ENNReal.ofReal_mul hε.1.le).symm
      _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal (by rw [mul_comm]; exact hle)
  let X' : CodimTwoBadRowGen.{u} E n Y :=
    { M := X.M
      D := parabolicInterval X.D X.T c hTD
      S := Shat
      interval := parabolicInterval_ordConnected X.interval X.T c hc hTD
      regular := parabolicInterval_interior_subset_regular X.regular X.T c hc hTD
      flow := hflowhat
      K := Khat
      kernel := hKhat
      p := X.p
      T := 0
      tolerance := η
      tolerance_mem := hη
      window := hwinhat
      entropy := by rw [hentropy]; exact X.entropy.trans hmono
      split := hsplithat
      bad := hbadhat }
  refine ⟨X', rfl, ?_, ?_⟩
  · have h := hst'.rescaled_unit_of_radius_le_one hρ1 X.T hTD
    rw [h0] at h
    exact h
  · have hKss := X.kernel (splittingStart X.T η ρ) X.T
      (lt_of_lt_of_le (splitting_time_order hη.1 hη.2 hρpos).1
        (splitting_time_order hη.1 hη.2 hρpos).2.le) hss.time_domain
    have h := hss.rescaled hKss le_rfl le_rfl hc X.T hTD
    rw [h0, hsqrt] at h
    exact h

/-- **Child `CodimTwoSelfsimilarRescalingStatementGen` filled** (line 5886). -/
theorem codimTwoSelfsimilarRescalingGen (n : ℕ) :
    CodimTwoSelfsimilarRescalingStatementGen.{u} E n := by
  intro hfin Y X δ htol hδ hst
  let φ : ℝ → ℝ := fun η => η * codimTwoScaleFloor n Y η ^ 2
  have hφ : ∀ η ∈ Ioo (0 : ℝ) 1, 0 < φ η := fun η hη =>
    mul_pos hη.1 (pow_pos (codimTwoScaleFloor_pos n Y η) 2)
  have ha : Tendsto (fun i => max (X i).tolerance (δ i)) atTop (𝓝 0) := by
    simpa only [max_self] using htol.max hδ
  obtain ⟨η, hη, hηlim, hηev⟩ := exists_slow_tolerance_sequence φ hφ ha
  have hrow (i : ℕ) : ∃ X' : CodimTwoBadRowGen.{u} E n Y,
      (IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p ∧
        max (X i).tolerance (δ i) ≤ φ (η i)) →
      X'.tolerance = η i ∧ IsAlmostStatic X'.S X'.K X'.T (η i) 1 X'.p ∧
        IsAlmostSelfsimilar X'.S X'.K X'.T (η i) 1 X'.p := by
    by_cases h : IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p ∧
        max (X i).tolerance (δ i) ≤ φ (η i)
    · obtain ⟨X', hX'⟩ := (X i).exists_selfsimilar_rescaling hfin (hη i) h.1
        ((le_max_left _ _).trans h.2) ((le_max_right _ _).trans h.2)
      exact ⟨X', fun _ => hX'⟩
    · exact ⟨X i, fun h' => absurd h' h⟩
  choose X' hX' using hrow
  have hev : ∀ᶠ i in atTop, (X' i).tolerance = η i ∧
      IsAlmostStatic (X' i).S (X' i).K (X' i).T (η i) 1 (X' i).p ∧
      IsAlmostSelfsimilar (X' i).S (X' i).K (X' i).T (η i) 1 (X' i).p :=
    (hst.and hηev).mono fun i hi => hX' i hi
  refine ⟨X', η, ?_, hηlim, hev.mono fun _ h => h.2.1, hev.mono fun _ h => h.2.2⟩
  exact hηlim.congr' (hev.mono fun _ h => h.1.symm)

/-! ## Assembly -/

/-- **The cone and half-space contradiction (lines 5915–5976) over its children**,
generic model. -/
theorem codimTwoStaticConeContradictionGen_of_children {n : ℕ}
    (hSelf : CodimTwoSelfsimilarRescalingStatementGen.{u} E n)
    (hCone : CodimTwoConeSliceLimitStatementGen.{u} E n)
    (hDeg : CodimTwoHalfSpaceDegreeStatementGen.{u} E n) :
    CodimTwoStaticConeContradictionStatementGen.{u} E n := by
  intro hdim Y X δ htol hδ hst _
  obtain ⟨X', δ', htol', hδ', hst', hss'⟩ := hSelf hdim Y X δ htol hδ hst
  obtain ⟨κ, hκ, hgap⟩ := CodimTwoBadRowGen.exists_negative_entropy_gap X' htol'
  have hsplit (i : ℕ) : ∃ z : Fin (codimTwoSplitDim n) → ℝ → (X' i).M → ℝ,
      IsStrongSplittingMap (X' i).S.base.metric (X' i).K (X' i).T (X' i).tolerance 1
        (X' i).p z := (X' i).split
  choose y hy using hsplit
  obtain ⟨L⟩ := hCone hdim Y X' y δ' htol' hδ' hy hst' hss'
  exact hDeg hdim Y X' y htol' hy L (L.card_link_eq_one hκ hgap)

/-- The cone contradiction over the two open generic children; step 1 is filled. -/
theorem codimTwoStaticConeContradictionGen_of_open_children {n : ℕ}
    (hCone : CodimTwoConeSliceLimitStatementGen.{u} E n)
    (hDeg : CodimTwoHalfSpaceDegreeStatementGen.{u} E n) :
    CodimTwoStaticConeContradictionStatementGen.{u} E n :=
  codimTwoStaticConeContradictionGen_of_children (codimTwoSelfsimilarRescalingGen n) hCone hDeg

end Gen

/-! ## Bridges at `ℝⁿ` -/

section Bridge
variable {n : ℕ} {Y : ℝ}

/-- A canonical cone slice as a generic one, along the same rows. -/
def CodimTwoConeSlice.toGen {X : ℕ → CodimTwoBadRow.{u} n Y}
    {y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ} (L : CodimTwoConeSlice X y) :
    CodimTwoConeSliceGen (fun i => (X i).toGen) y :=
  ⟨L.subsequence, L.strictMono, L.entropy, L.entropy_converges, L.age, L.age_mem, L.Link,
    L.link_nonempty, L.link_card, L.chart, L.chart_smooth, L.chart_injOn,
    L.coordinate_converges, L.potential_converges, L.mass, L.gradient_bound⟩

/-- A generic cone slice at `ℝⁿ` as a canonical one, along the same rows. -/
def CodimTwoConeSliceGen.toCanonical
    {X : ℕ → CodimTwoBadRowGen.{u} (EuclideanSpace ℝ (Fin n)) n Y}
    {y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ} (L : CodimTwoConeSliceGen X y) :
    CodimTwoConeSlice (fun i => (X i).toCanonical) y :=
  ⟨L.subsequence, L.strictMono, L.entropy, L.entropy_converges, L.age, L.age_mem, L.Link,
    L.link_nonempty, L.link_card, L.chart, L.chart_smooth, L.chart_injOn,
    L.coordinate_converges, L.potential_converges, L.mass, L.gradient_bound⟩

end Bridge

/-- At `E = ℝⁿ` the generic selfsimilar child is the canonical one. -/
theorem codimTwoSelfsimilarRescalingStatementGen_euclidean_iff (n : ℕ) :
    CodimTwoSelfsimilarRescalingStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n ↔
      CodimTwoSelfsimilarRescalingStatement.{u} n := by
  constructor
  · intro h Y X δ htol hδ hst
    obtain ⟨X', δ', h1, h2, h3, h4⟩ :=
      h finrank_euclideanSpace_fin Y (fun i => (X i).toGen) δ htol hδ hst
    exact ⟨fun i => (X' i).toCanonical, δ', h1, h2, h3, h4⟩
  · intro h _ Y X δ htol hδ hst
    obtain ⟨X', δ', h1, h2, h3, h4⟩ := h Y (fun i => (X i).toCanonical) δ htol hδ hst
    exact ⟨fun i => (X' i).toGen, δ', h1, h2, h3, h4⟩

/-- At `E = ℝⁿ` the generic cone-slice child is `CodimTwoConeSliceLimitStatement n`. -/
theorem codimTwoConeSliceLimitStatementGen_euclidean_iff (n : ℕ) :
    CodimTwoConeSliceLimitStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n ↔
      CodimTwoConeSliceLimitStatement.{u} n := by
  constructor
  · intro h Y X y δ htol hδ hy hst hss
    obtain ⟨L⟩ := h finrank_euclideanSpace_fin Y (fun i => (X i).toGen) y δ htol hδ hy hst hss
    exact ⟨L.toCanonical⟩
  · intro h _ Y X y δ htol hδ hy hst hss
    obtain ⟨L⟩ := h Y (fun i => (X i).toCanonical) y δ htol hδ hy hst hss
    exact ⟨L.toGen⟩

/-- At `E = ℝⁿ` the generic degree child is `CodimTwoHalfSpaceDegreeStatement n`. -/
theorem codimTwoHalfSpaceDegreeStatementGen_euclidean_iff (n : ℕ) :
    CodimTwoHalfSpaceDegreeStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n ↔
      CodimTwoHalfSpaceDegreeStatement.{u} n := by
  constructor
  · intro h Y X y htol hy L hL
    exact h finrank_euclideanSpace_fin Y (fun i => (X i).toGen) y htol hy L.toGen hL
  · intro h _ Y X y htol hy L hL
    exact h Y (fun i => (X i).toCanonical) y htol hy L.toCanonical hL

end RicciFlow.Bamler.Structure
