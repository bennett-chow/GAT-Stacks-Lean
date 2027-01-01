/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.HLimGenForwardWindowCompactness
import RicciFlow.Bamler.Structure.HLimGenOpenLeaves

/-! # hLim general-`n` port, row 5: the forward flat extension of the centred charts

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, TeX line 7147 (pseudolocality,
Perelman §10). Plan `the project notes`, §2 row 5.

`ForwardFlatChartsStatementGen E n` is `ForwardFlatChartsStatement` with the model `ℝ⁴`
replaced by `ℝⁿ`, `Module.finrank ℝ E = 4` by `Module.finrank ℝ E = n`, and the Gen premise
`2 ≤ n` (needed by pseudolocality; the convention of `CentredSplitStaticEntropyLimitStatementGen`).

`forwardFlatChartsGen_of_children` proves it over two frozen binders of
`HLimGenOpenLeaves.lean`:

* `ForwardWindowShiStatementGen E n` (row 3, open at every `n`, including `n = 4`);
* `ChartsInitialGeometryStatementGen E n` (row 18 part; proved at `n = 4`,
  `chartsInitialGeometryGen_four`, port pending);

and on the proved row 4 (`forwardWindowCompactnessGen`). Proved here with no further input:
the slice lemma, slice-to-coefficient convergence, and Perelman's pseudolocality on the rows
in dimension `n` (`centre_curvature_le_of_initialGeometry_gen`, the n=4 proof with
`closed_pseudolocality` at `finrank = n ≥ 2`).

`forwardFlatChartsStatementGen_four`: at `n = 4` the Gen statement is the n=4 one. The n=4
files are unchanged.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Geometry.ModelChange
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The statement -/

/-- **Row 5: forward flat extension by pseudolocality, in dimension `n`.** Sibling of
`ForwardFlatChartsStatement`. Rows regular on `[Tᵢ - 3, Tᵢ + 3]`, with centred charts from
`ℝⁿ` in which the metrics converge to the Euclidean metric on the past window
`[Tᵢ - 1/8, Tᵢ - 1/16]` on every compact set, converge on the two-sided window
`[Tᵢ - 1/8, Tᵢ + 1/8]`, jointly and on every slice. -/
def ForwardFlatChartsStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  (∀ i, Icc (T i - 3) (T i + 3) ⊆ (X i).domain.regular) →
  CentredChartsRegularGen X n p U χ →
  FlatWindowConvergesGen X n T χ (-1 / 8) (-1 / 16) →
  FlatWindowConvergesGen X n T χ (-1 / 8) (1 / 8) ∧
    ∀ σ ∈ Icc (-1 / 8 : ℝ) (1 / 8), FlatSliceConvergesGen X n (fun i => T i + σ) χ

/-- At `n = 4` the Gen statement is `ForwardFlatChartsStatement`. -/
theorem forwardFlatChartsStatementGen_four :
    ForwardFlatChartsStatementGen.{u} E 4 ↔ ForwardFlatChartsStatement.{u} E :=
  ⟨fun h hd => h hd (by norm_num), fun h hd _ => h hd⟩

/-! ## Slices of joint convergence -/

section Slices
variable {n : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E} {S : ℕ → ℝ} {p : ∀ i, (X i).data.M}
  {U : ℕ → Set (EuclideanSpace ℝ (Fin n))} {χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}

/-- **Slices of joint convergence**, in dimension `n` (copy of `FlatWindowConverges.slice`). -/
theorem FlatWindowConvergesGen.slice
    (hreg : ∀ i, Icc (S i - 1) (S i + 1) ⊆ (X i).domain.regular)
    (hch : CentredChartsRegularGen X n p U χ) {a b : ℝ} (h : FlatWindowConvergesGen X n S χ a b)
    {σ : ℝ} (hσ : σ ∈ Icc a b) (hσ1 : σ ∈ Ioo (-1 : ℝ) 1) :
    FlatSliceConvergesGen X n (fun i => S i + σ) χ := by
  intro K hK m ε hε
  obtain ⟨k0, hk0⟩ := h K hK m ε hε
  filter_upwards [eventually_ge_atTop k0, hch.2.1 K hK] with i hi hKU x hx v w hv hw
  have hmem : ((σ, x, v, w) : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n)) ∈ Ioo (-1 : ℝ) 1 ×ˢ (U i ×ˢ univ) :=
    ⟨hσ1, hKU hx, mem_univ _⟩
  have hs := RicciFlow.Analysis.Calculus.norm_iteratedFDeriv_slice_le
    (isOpen_Ioo.prod ((hch.1 i).1.prod isOpen_univ)) (flatDefect_contDiffOn_gen hreg hch i)
    σ v w x hmem m
  refine hs.trans ?_
  exact hk0 i hi m le_rfl (σ, x, v, w)
    ⟨hσ, hx, mem_closedBall_zero_iff.2 hv, mem_closedBall_zero_iff.2 hw⟩

/-- **Slice convergence is coefficient convergence** in charts from `ℝⁿ`. -/
theorem euclideanChartsConverge_of_sliceGen (hch : CentredChartsRegularGen X n p U χ)
    (h : FlatSliceConvergesGen X n S χ) : EuclideanChartsConverge X n S p U χ := by
  refine ⟨hch.1, hch.2.1, hch.2.2, fun K hK m ε hε => ?_⟩
  filter_upwards [h K hK m ε hε] with i hi x hx a b
  have e : inner ℝ (EuclideanSpace.single a (1 : ℝ)) (EuclideanSpace.single b (1 : ℝ)) =
      if a = b then (1 : ℝ) else 0 := by
    rw [EuclideanSpace.inner_single_left, PiLp.single_apply]
    by_cases hab : a = b <;> simp [hab]
  have := hi x hx (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) (by simp) (by simp)
  rwa [e] at this

end Slices

/-! ## Pseudolocality on the rows in dimension `n` -/

/-- **Perelman's pseudolocality on the rows, in dimension `n ≥ 2`** (copy of
`ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry`, whose proof uses `finrank = 4`
only as `2 ≤ finrank`). -/
theorem ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry_gen {n : ℕ}
    (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hb1 : b ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ r : ℝ, 0 < r ∧ ∀ (X : ClosedUnitRicciSource.{u} E) (s : ℝ),
      Icc (s - 2) (s + 2) ⊆ X.domain.regular → ∀ y : X.data.M,
      RicciFlow.Pseudolocality.InitialGeometry (modelChangedMetric (X.data.S.base.metric s))
        (y : ModelChanged E X.data.M) r δ →
      ∀ t ∈ Ioc (0 : ℝ) 1,
        RicciFlow.Pseudolocality.curvatureNorm (X.data.S.base.metric (s + t)) y ≤ a / t + b := by
  obtain ⟨δ, e, hδ, -, he, -, hP⟩ :=
    RicciFlow.Pseudolocality.closed_pseudolocality.{u} (Module.finrank ℝ E) (by omega) a ha
  have heb : 0 < e * b := mul_pos he hb
  have hεr : e * b * (e * b)⁻¹ = 1 := mul_inv_cancel₀ heb.ne'
  refine ⟨δ, hδ, (e * b)⁻¹, inv_pos.mpr heb, fun X s hwin y hinit t ht => ?_⟩
  have hS' := isSolutionOn_timeShift X.data.isSolution s
  have hflowE : RicciFlow.Geometry.Flow.IsRicciFlowOn
      (fun σ => X.data.S.base.metric (σ + s)) (Ioo (-2) 2) :=
    isRicciFlowOn_of_isOpen_subset_regular hS' isOpen_Ioo
      (fun σ hσ => hwin ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
  have hflowR : RicciFlow.Geometry.Flow.IsRicciFlowOn
      (fun σ => modelChangedMetric (X.data.S.base.metric (σ + s))) (Icc (-1) 1) :=
    isRicciFlowOn_modelChanged (by norm_num)
      (hflowE.mono (Icc_subset_Ioo (by norm_num) (by norm_num)))
  have hinit' : RicciFlow.Pseudolocality.InitialGeometry
      ((fun σ => modelChangedMetric (X.data.S.base.metric (σ + s))) 0)
      (y : ModelChanged E X.data.M) (e * b)⁻¹ δ := by
    simpa only [zero_add] using hinit
  have hEst := hP (ModelChanged E X.data.M)
    (fun σ => modelChangedMetric (X.data.S.base.metric (σ + s))) y (e * b)⁻¹ (e * b)
    (inv_pos.mpr heb) heb (mul_le_of_le_one_right he.le hb1)
    (by rw [hεr, one_pow]; exact hflowR.mono (Icc_subset_Icc (by norm_num) le_rfl)) hinit'
  have hy : (y : ModelChanged E X.data.M) ∈ riemannianBallOf
      (modelChangedMetric (X.data.S.base.metric (t + s))) y (e * (e * b)⁻¹) :=
    lt_of_eq_of_lt (riemannianEDistOf_self _ _)
      (ENNReal.ofReal_pos.mpr (mul_pos he (inv_pos.mpr heb)))
  have hbound := hEst t (by rw [hεr, one_pow]; exact ht) y hy
  have hcn := curvatureNorm_modelChanged (X.data.S.base.metric (t + s))
    (y : ModelChanged E X.data.M)
  have hcoef : 1 / (e * (e * b)⁻¹) ^ 2 = b ^ 2 := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ he.ne', one_mul, inv_pow, one_div, inv_inv]
  have hb2 : b ^ 2 ≤ b := by nlinarith
  calc RicciFlow.Pseudolocality.curvatureNorm (X.data.S.base.metric (s + t)) y
      = RicciFlow.Pseudolocality.curvatureNorm (X.data.S.base.metric (t + s)) y := by
        rw [add_comm s t]
    _ = RicciFlow.Pseudolocality.curvatureNorm
        (modelChangedMetric (X.data.S.base.metric (t + s))) (y : ModelChanged E X.data.M) :=
        hcn.symm
    _ ≤ a / t + 1 / (e * (e * b)⁻¹) ^ 2 := hbound
    _ = a / t + b ^ 2 := by rw [hcoef]
    _ ≤ a / t + b := by linarith

/-! ## Pseudolocality seeded by the past slices -/

section Pseudolocality
variable {n : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E} {T : ℕ → ℝ} {p : ∀ i, (X i).data.M}
  {U : ℕ → Set (EuclideanSpace ℝ (Fin n))} {χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}

/-- The past slices `σ ∈ [-1/8, -1/16]` give almost-Euclidean balls about the chart images,
from the initial-geometry binder. -/
theorem forwardFlatGen_initialGeometry (hIG : ChartsInitialGeometryStatementGen.{u} E n)
    (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n)
    (hreg : ∀ i, Icc (T i - 3) (T i + 3) ⊆ (X i).domain.regular)
    (hch : CentredChartsRegularGen X n p U χ)
    (hpast : FlatWindowConvergesGen X n T χ (-1 / 8) (-1 / 16))
    {σ : ℝ} (hσ : σ ∈ Icc (-1 / 8 : ℝ) (-1 / 16)) (δ : ℝ) (hδ : 0 < δ) (r : ℝ) (hr : 0 < r)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) :
    ∀ᶠ i in atTop, ∀ x ∈ K,
      RicciFlow.Pseudolocality.InitialGeometry
        (modelChangedMetric ((X i).data.S.base.metric (T i + σ)))
        (χ i x : ModelChanged E (X i).data.M) r δ := by
  have hreg1 : ∀ i, Icc (T i - 1) (T i + 1) ⊆ (X i).domain.regular := fun i =>
    (Icc_subset_Icc (by linarith) (by linarith)).trans (hreg i)
  have hs := hpast.slice hreg1 hch hσ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  exact hIG hdim hn X (fun i => T i + σ) p U χ
    (euclideanChartsConverge_of_sliceGen hch hs) δ hδ r hr K hK

/-- **Uniform curvature bound up to the slice `-1/16`**, in dimension `n`: pseudolocality at
the base time `Tᵢ - 1/8` with `a = b = 1` gives `|Rm| ≤ 17` for `σ ∈ [-1/16, 1/8]`. -/
theorem forwardFlatGen_curvature_bound (hIG : ChartsInitialGeometryStatementGen.{u} E n)
    (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n)
    (hreg : ∀ i, Icc (T i - 3) (T i + 3) ⊆ (X i).domain.regular)
    (hch : CentredChartsRegularGen X n p U χ)
    (hpast : FlatWindowConvergesGen X n T χ (-1 / 8) (-1 / 16))
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) :
    ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ K, ∀ σ ∈ Icc (-1 / 16 : ℝ) (1 / 8),
      RicciFlow.Pseudolocality.curvatureNorm ((X i).data.S.base.metric (T i + σ)) (χ i x) ≤
        C := by
  obtain ⟨δ, hδ, r, hr, hrow⟩ :=
    ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry_gen (E := E) hdim hn
      one_pos one_pos le_rfl
  refine ⟨17, ?_⟩
  filter_upwards [forwardFlatGen_initialGeometry hIG hdim hn hreg hch hpast
    (σ := -1 / 8) ⟨le_rfl, by norm_num⟩ δ hδ r hr K hK] with i hi x hx σ hσ
  have hw : Icc (T i + -1 / 8 - 2) (T i + -1 / 8 + 2) ⊆ (X i).domain.regular :=
    (Icc_subset_Icc (by linarith) (by linarith)).trans (hreg i)
  have h := hrow (X i) (T i + -1 / 8) hw (χ i x) (hi x hx) (σ + 1 / 8)
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have he : T i + -1 / 8 + (σ + 1 / 8) = T i + σ := by ring
  rw [he] at h
  have hinv : 1 / (σ + 1 / 8) ≤ 1 / (1 / 16) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [hσ.1])
  linarith

/-- **Pseudolocality from the slice `-1/16`**, in dimension `n`. -/
theorem forwardFlatGen_pseudolocality (hIG : ChartsInitialGeometryStatementGen.{u} E n)
    (hdim : Module.finrank ℝ E = n) (hn : 2 ≤ n)
    (hreg : ∀ i, Icc (T i - 3) (T i + 3) ⊆ (X i).domain.regular)
    (hch : CentredChartsRegularGen X n p U χ)
    (hpast : FlatWindowConvergesGen X n T χ (-1 / 8) (-1 / 16))
    (a : ℝ) (ha : 0 < a) (b : ℝ) (hb : 0 < b) (hb1 : b ≤ 1)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) :
    ∀ᶠ i in atTop, ∀ x ∈ K, ∀ t ∈ Ioc (0 : ℝ) 1,
      RicciFlow.Pseudolocality.curvatureNorm
        ((X i).data.S.base.metric (T i + -1 / 16 + t)) (χ i x) ≤ a / t + b := by
  obtain ⟨δ, hδ, r, hr, hrow⟩ :=
    ClosedUnitRicciSource.centre_curvature_le_of_initialGeometry_gen (E := E) hdim hn
      ha hb hb1
  filter_upwards [forwardFlatGen_initialGeometry hIG hdim hn hreg hch hpast
    (σ := -1 / 16) ⟨by norm_num, le_rfl⟩ δ hδ r hr K hK] with i hi x hx
  have hw : Icc (T i + -1 / 16 - 2) (T i + -1 / 16 + 2) ⊆ (X i).domain.regular :=
    (Icc_subset_Icc (by linarith) (by linarith)).trans (hreg i)
  exact hrow (X i) (T i + -1 / 16) hw (χ i x) (hi x hx)

end Pseudolocality

/-! ## The assembly -/

/-- **`ForwardFlatChartsStatementGen` over the Shi and initial-geometry binders.**
Pseudolocality seeded at the past slices gives the uniform curvature bound and the vanishing
bounds; the Shi binder gives the derivative bounds, `forwardWindowCompactnessGen` the
convergence on `[-1/16, 1/8]`; gluing with the past window gives `[-1/8, 1/8]`, and the
slices are restrictions of the joint convergence. -/
theorem forwardFlatChartsGen_of_children {n : ℕ} (hShi : ForwardWindowShiStatementGen.{u} E n)
    (hIG : ChartsInitialGeometryStatementGen.{u} E n) :
    ForwardFlatChartsStatementGen.{u} E n := by
  intro hdim hn X T p U χ hreg hch hpast
  have hfwd := forwardWindowCompactnessGen n hdim X T p U χ hreg hch hpast
    (hShi hdim hn X T p U χ hreg hch hpast
      (fun K hK => forwardFlatGen_curvature_bound hIG hdim hn hreg hch hpast K hK))
    (fun a ha b hb hb1 K hK =>
      forwardFlatGen_pseudolocality hIG hdim hn hreg hch hpast a ha b hb hb1 K hK)
  have hwin : FlatWindowConvergesGen X n T χ (-1 / 8) (1 / 8) := by
    intro K hK q
    refine ((hpast K hK q).union (hfwd K hK q)).mono_set ?_
    intro v hv
    rcases le_total v.1 (-1 / 16) with h | h
    · exact Or.inl ⟨⟨hv.1.1, h⟩, hv.2⟩
    · exact Or.inr ⟨⟨h, hv.1.2⟩, hv.2⟩
  have hreg1 : ∀ i, Icc (T i - 1) (T i + 1) ⊆ (X i).domain.regular := fun i =>
    (Icc_subset_Icc (by linarith) (by linarith)).trans (hreg i)
  exact ⟨hwin, fun σ hσ =>
    hwin.slice hreg1 hch hσ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩⟩

/-- At `n = 4` the initial-geometry binder is proved, so the Gen statement rests on the Shi
binder alone. -/
theorem forwardFlatChartsGen_four_of_shi (hShi : ForwardWindowShiStatementGen.{u} E 4) :
    ForwardFlatChartsStatementGen.{u} E 4 :=
  forwardFlatChartsGen_of_children hShi chartsInitialGeometryGen_four

end RicciFlow.Bamler.Structure
