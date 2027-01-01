/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartKernelFloorProof
import RicciFlow.Bamler.Structure.HLimGenVocabulary

/-! # hLim general-`n` port, row 9: the chart kernel floor statements and their glue

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7104–7121, the Claim using `HKCenterConstantRmBound`, i.e. Bamler I,
arXiv:2008.07093v3, `Prop_Var_location_Ric_bound`, `HK08-arxiv-3.tex` lines 1907–1912).
Plan `the project notes`, §2 row 9.

Add-only general-`n` siblings of the three statements of
`CentredFlatCoreSplittingL2Proof.lean` and `CentredChartKernelFloorProof.lean`:

* `CentredChartKernelFloorStatementGen E n` (sibling of `CentredChartKernelFloorStatement`);
* `CentredChartPoleMassStatementGen E n` (sibling of `CentredChartPoleMassStatement`);
* `CentredChartKernelHarnackStatementGen E n` (sibling of `CentredChartKernelHarnackStatement`).

Each is the n=4 statement with `finrank E = 4` replaced by `finrank E = n`, the Gen premise
`2 ≤ n` (the convention of `CentredSplitStaticEntropyLimitStatementGen`), the chart model
`ℝⁿ` and the Gen chart vocabulary (`CentredChartsRegularGen`, `FlatWindowConvergesGen`). The
constants `1/2` (pole mass) and `c > 0` (existential) are kept; the proofs choose the
`n`-dependent tolerances (`HLimGenPoleMass.lean`, `HLimGenKernelHarnack.lean`).

Proved here: the glue `centredChartKernelFloorGen_of_children` (the n=4 glue verbatim) and the
`_four` bridges. The n=4 files are unchanged.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology

universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The statements -/

variable (E) in
/-- **The conjugate kernel floor on the chart images of the past window, in dimension `n`**
(general-`n` sibling of `CentredChartKernelFloorStatement`). Rows as in the n=4 statement,
charts `χᵢ : ℝⁿ → Mᵢ`: for every `η > 0` and `R` there is `c > 0` with eventually
`K(pᵢ, Tᵢ; χᵢ x, Tᵢ + σ) ≥ c` for `σ ∈ [-1/8, -η]` and `x ∈ B̄(0, R)`.

*Why true.* As for `n = 4` (Bamler III, TeX lines 7104–7121): the chart mass near the pole
(`CentredChartPoleMassStatementGen`) and Perelman's Harnack inequality along chart curves
(`CentredChartKernelHarnackStatementGen`); the floor `c` now depends on `n`. -/
def CentredChartKernelFloorStatementGen (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (δ : ℕ → ℝ),
  (∀ i, 0 < δ i) → Tendsto δ atTop (𝓝 0) → (∀ i, δ i ≤ 1 / 100) →
  (∀ i, Icc (splittingStart (T i) (δ i) 1) (T i + 100) ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ splittingStart (T i) (δ i) 1) →
  (∀ i, T i + 100 ≤ (X i).time) →
  (∀ i, -A ≤ pointedNashEntropy (X i).data.S.base.metric (X i).kernel
    (splittingStart (T i) (δ i) 1) (T i) (p i)) →
  (∀ i, ENNReal.ofReal 1 ≤ curvatureRadius (X i).data.S (p i) (T i)) →
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X (φ i)).data.M),
  CentredChartsRegularGen (fun i => X (φ i)) n (fun i => p (φ i)) U χ →
  FlatWindowConvergesGen (fun i => X (φ i)) n (fun i => T (φ i)) χ (-1 / 8) (1 / 8) →
    ∀ (η R : ℝ), 0 < η → ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, ∀ σ ∈ Icc (-1 / 8 : ℝ) (-η),
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        c ≤ (X (φ i)).kernel (p (φ i)) (T (φ i)) (χ i x) (T (φ i) + σ)

variable (E) in
/-- **The pole mass in the unit chart ball, in dimension `n`** (general-`n` sibling of
`CentredChartPoleMassStatement`): there is `θ₀ > 0` such that for every `θ ∈ (0, θ₀]`,
eventually `∫_{B(0,1)} K(pᵢ, Tᵢ; χᵢ z, Tᵢ - θ) dz ≥ 1/2` (Lebesgue measure of `ℝⁿ`).

*Why true.* (Bamler I, `Prop_Var_location_Ric_bound`, with Markov's inequality.) The kernel
measure gives mass `≥ 3/4` to `B(pᵢ, Tᵢ - θ, 1/4)` for small `θ`; that ball lies in
`χᵢ(B(0, 1))`, and the area inequality bounds the Riemannian density by `(1 + ε)^{n/2}`
times Lebesgue measure once `χᵢ^* g ≤ (1 + ε) δ`. Choosing `ε = ε(n)` with
`(1 + ε)^{n/2} ≤ 3/2` keeps the constant `1/2` in every dimension. -/
def CentredChartPoleMassStatementGen (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M),
  (∀ i, Icc (T i - 1) (T i + 1) ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ T i - 1) → (∀ i, T i + 1 ≤ (X i).time) →
  (∀ i, ENNReal.ofReal 1 ≤ curvatureRadius (X i).data.S (p i) (T i)) →
  ∀ (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  CentredChartsRegularGen X n p U χ → FlatWindowConvergesGen X n T χ (-1 / 8) (1 / 8) →
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ ∈ Ioc (0 : ℝ) θ₀, ∀ᶠ i in atTop,
      1 / 2 ≤ ∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        (X i).kernel (p i) (T i) (χ i z) (T i - θ)

variable (E) in
/-- **Local parabolic Harnack for the kernel column on the flat window, in dimension `n`**
(general-`n` sibling of `CentredChartKernelHarnackStatement`): for `0 < θ < η` and every `R`
there is `c > 0` such that eventually, for `σ ∈ [-1/8, -η]` and `x ∈ B̄(0, R)`,
`c ∫_{B(0,1)} K(pᵢ, Tᵢ; χᵢ z, Tᵢ - θ) dz ≤ K(pᵢ, Tᵢ; χᵢ x, Tᵢ + σ)`.

*Why true.* Perelman's differential Harnack inequality along the chart curve gives a pointwise
floor `2^{-n/2} e^{-(2n + 2 (π/η)² ρ²)}` (the scalar curvature is `≤ n` where `|Ric| ≤ 1`,
and `(4π τ)^{-n/2} ≥ 2^{-n/2}` for `τ ≤ 1/8`); the unit mass and the reverse area inequality
with `χᵢ^* g ≥ δ/2` bound the chart mass by `2^{n/2}`. -/
def CentredChartKernelHarnackStatementGen (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M),
  (∀ i, Icc (T i - 1) (T i + 1) ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ T i - 1) → (∀ i, T i + 1 ≤ (X i).time) →
  ∀ (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  CentredChartsRegularGen X n p U χ → FlatWindowConvergesGen X n T χ (-1 / 8) (1 / 8) →
    ∀ (η R θ : ℝ), 0 < θ → θ < η → ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
      ∀ σ ∈ Icc (-1 / 8 : ℝ) (-η), ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
        c * ∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
            (X i).kernel (p i) (T i) (χ i z) (T i - θ) ≤
          (X i).kernel (p i) (T i) (χ i x) (T i + σ)

/-! ## Bridges to dimension four -/

/-- At `n = 4` the Gen kernel floor is `CentredChartKernelFloorStatement`. -/
theorem centredChartKernelFloorStatementGen_four :
    CentredChartKernelFloorStatementGen.{u} E 4 ↔ CentredChartKernelFloorStatement.{u} E :=
  ⟨fun h hd => h hd (by norm_num), fun h hd _ => h hd⟩

/-- At `n = 4` the Gen pole mass is `CentredChartPoleMassStatement`. -/
theorem centredChartPoleMassStatementGen_four :
    CentredChartPoleMassStatementGen.{u} E 4 ↔ CentredChartPoleMassStatement.{u} E :=
  ⟨fun h hd => h hd (by norm_num), fun h hd _ => h hd⟩

/-- At `n = 4` the Gen Harnack bound is `CentredChartKernelHarnackStatement`. -/
theorem centredChartKernelHarnackStatementGen_four :
    CentredChartKernelHarnackStatementGen.{u} E 4 ↔
      CentredChartKernelHarnackStatement.{u} E :=
  ⟨fun h hd => h hd (by norm_num), fun h hd _ => h hd⟩

/-! ## Glue -/

/-- **The Gen chart kernel floor over its two Gen children** (the n=4 glue
`centredChartKernelFloor_of_children` with `Fin 4 ↦ Fin n`). -/
theorem centredChartKernelFloorGen_of_children {n : ℕ}
    (hmass : CentredChartPoleMassStatementGen.{u} E n)
    (hharn : CentredChartKernelHarnackStatementGen.{u} E n) :
    CentredChartKernelFloorStatementGen.{u} E n := by
  intro hE hn A X T p δ hδ _ hδs hreg hks htime _ hrad φ _ U χ hχ hflat η R hη
  have hst : ∀ i, splittingStart (T i) (δ i) 1 ≤ T i - 1 := fun i =>
    splittingStart_le_sub_one (hδ i) (hδs i)
  have hreg' : ∀ i, Icc (T (φ i) - 1) (T (φ i) + 1) ⊆ (X (φ i)).domain.regular :=
    fun i => (Icc_subset_Icc (hst (φ i)) (by linarith)).trans (hreg (φ i))
  have hks' : ∀ i, (X (φ i)).kernelStart ≤ T (φ i) - 1 :=
    fun i => (hks (φ i)).trans (hst (φ i))
  have htime' : ∀ i, T (φ i) + 1 ≤ (X (φ i)).time :=
    fun i => by linarith [htime (φ i)]
  obtain ⟨θ₀, hθ₀, hm⟩ := hmass hE hn (fun i => X (φ i)) (fun i => T (φ i))
    (fun i => p (φ i)) hreg' hks' htime' (fun i => hrad (φ i)) U χ hχ hflat
  set θ : ℝ := min θ₀ (η / 2) with hθdef
  have hθpos : 0 < θ := lt_min hθ₀ (by linarith)
  have hθη : θ < η := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨c, hc, hh⟩ := hharn hE hn (fun i => X (φ i)) (fun i => T (φ i))
    (fun i => p (φ i)) hreg' hks' htime' U χ hχ hflat η R θ hθpos hθη
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [hm θ ⟨hθpos, min_le_left _ _⟩, hh] with i hmi hhi σ hσ x hx
  calc c / 2 = c * (1 / 2) := by ring
    _ ≤ c * ∫ z in ball (0 : EuclideanSpace ℝ (Fin n)) 1,
          (X (φ i)).kernel (p (φ i)) (T (φ i)) (χ i z) (T (φ i) - θ) :=
        mul_le_mul_of_nonneg_left hmi hc.le
    _ ≤ _ := hhi σ hσ x hx

end RicciFlow.Bamler.Structure
