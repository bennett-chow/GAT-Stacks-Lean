/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreSplittingL2Proof

/-! # The centred chart kernel floor over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7104–7121, the Claim using `HKCenterConstantRmBound`, i.e. Bamler I,
arXiv:2008.07093v3, `Prop_Var_location_Ric_bound`, `HK08-arxiv-3.tex` lines 1907–1912).

`centredChartKernelFloor_of_children` proves `CentredChartKernelFloorStatement`
(`CentredFlatCoreSplittingL2Proof.lean`) over two children, both stated for single row
sequences with their own row-regularity binders on `[Tᵢ - 1, Tᵢ + 1]`:

* `CentredChartPoleMassStatement` (kernel location, Bamler I Proposition 9.5): for all small
  `θ > 0`, eventually at least half of the conjugate kernel mass at time `Tᵢ - θ` lies in the
  chart ball `χᵢ(B(0, 1))`, read against Lebesgue measure in the chart;
* `CentredChartKernelHarnackStatement` (local parabolic Harnack on the almost Euclidean
  window): for `0 < θ < η` and `R`, eventually the kernel at times `Tᵢ + σ`, `σ ∈ [-1/8, -η]`,
  on `χᵢ(B̄(0, R))` dominates `c(η, R, θ)` times that chart mass at time `Tᵢ - θ`.

The glue fixes `θ = min θ₀ (η / 2)` once and multiplies. The entropy hypothesis of the parent
is not used; no `hCharts`, Nash-transfer, limit-flow, all-`φ` or all-`Δ` input enters.

*Convention.* `kernel x t y s` has the later pair `(x, t)` first (`KernelContract.lean`), so
`K(pᵢ, Tᵢ; χᵢ x, Tᵢ + σ)` with `σ < 0` is the conjugate kernel based at `(pᵢ, Tᵢ)`, inside the
supplied slab `[kernelStart, time]` since `kernelStart ≤ Tᵢ - 100` and `Tᵢ + 100 ≤ time`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology

local notation "E4" => EuclideanSpace ℝ (Fin 4)

universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The two children -/

variable (E) in
/-- **Child: the pole mass in the unit chart ball** (kernel location). Rows with regular times
`[Tᵢ - 1, Tᵢ + 1]` inside the kernel slab, `r_Rm(pᵢ, Tᵢ) ≥ 1`, centred charts and flat window
convergence on `[-1/8, 1/8]`: there is `θ₀ > 0` such that for every `θ ∈ (0, θ₀]`, eventually
`∫_{B(0,1)} K(pᵢ, Tᵢ; χᵢ z, Tᵢ - θ) dz ≥ 1/2`.

*Why true.* (Bamler I, arXiv:2008.07093v3, `Prop_Var_location_Ric_bound`, `HK08-arxiv-3.tex`
lines 1907–1912, cited as `HKCenterConstantRmBound` in Bamler III, TeX lines 7111–7116;
formalized as `RicciFlow.Bamler.Transport.kernel_worldline_wasserstein_le`.) `r_Rm(pᵢ, Tᵢ) ≥ 1`
bounds `|Ric|` on `P(pᵢ, Tᵢ; 1, -1)`, so `d_{W₁}(ν_{pᵢ,Tᵢ;Tᵢ-θ}, δ_{pᵢ}) ≤ C √θ`; by Markov's
inequality `ν_{pᵢ,Tᵢ;Tᵢ-θ}(B(pᵢ, Tᵢ - θ, 1/2)) ≥ 3/4` for `θ ≤ θ₀`. Flat convergence makes the
pulled-back metrics `(1/100)`-close to Euclidean on `B̄(0, 1)` eventually, so that metric ball
lies in `χᵢ(B(0, 1))` and the Riemannian density is at most `1.1` times Lebesgue measure.

*Strictly smaller.* An integrated mass bound at a single time near the pole; no pointwise
kernel bound and no Harnack inequality. -/
def CentredChartPoleMassStatement : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M),
  (∀ i, Icc (T i - 1) (T i + 1) ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ T i - 1) → (∀ i, T i + 1 ≤ (X i).time) →
  (∀ i, ENNReal.ofReal 1 ≤ curvatureRadius (X i).data.S (p i) (T i)) →
  ∀ (U : ℕ → Set E4) (χ : ∀ i, E4 → (X i).data.M),
  CentredChartsRegular X p U χ → FlatWindowConverges X T χ (-1 / 8) (1 / 8) →
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ ∈ Ioc (0 : ℝ) θ₀, ∀ᶠ i in atTop,
      1 / 2 ≤ ∫ z in ball (0 : E4) 1, (X i).kernel (p i) (T i) (χ i z) (T i - θ)

variable (E) in
/-- **Child: local parabolic Harnack for the kernel column on the flat window.** Rows with
regular times `[Tᵢ - 1, Tᵢ + 1]` inside the kernel slab, centred charts and flat window
convergence on `[-1/8, 1/8]`: for `0 < θ < η` and every `R` there is `c > 0` such that
eventually, for `σ ∈ [-1/8, -η]` and `x ∈ B̄(0, R)`,
`c ∫_{B(0,1)} K(pᵢ, Tᵢ; χᵢ z, Tᵢ - θ) dz ≤ K(pᵢ, Tᵢ; χᵢ x, Tᵢ + σ)`.

*Why true.* (Route of Bamler III, TeX lines 7104–7121: bounded geometry on the unscathed
neighbourhood of the pole; the estimate is the classical local parabolic Harnack inequality,
Moser 1964, in its Dirichlet comparison form.) For `s ≤ Tᵢ - θ`, `w(y, s) = K(pᵢ, Tᵢ; y, s)`
is a positive solution of the conjugate heat equation `-∂ₛ w = Δ w - R w`. On
`Ω = χᵢ(B(0, R + 2))`, which for large `i` is an embedded chart whose pulled-back metrics
converge smoothly to the Euclidean one on `[-1/8, 1/8]`, the parabolic maximum principle gives
`w ≥` the Dirichlet solution on `Ω` with data `w(·, Tᵢ - θ) 1_{χᵢ(B(0,1))}`. The Dirichlet
kernels of these operators converge to the Euclidean Dirichlet kernel of `B(0, R + 2)`, which is
bounded below by some `2c > 0` for points of `B̄(0, R) × B̄(0, 1)` and backward time gaps in
`[η - θ, 1/8]`.

*Strictly smaller.* No entropy bound, no curvature radius at the pole and no mass statement:
the kernel floor is relative to the chart mass at the single time `Tᵢ - θ`. -/
def CentredChartKernelHarnackStatement : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M),
  (∀ i, Icc (T i - 1) (T i + 1) ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ T i - 1) → (∀ i, T i + 1 ≤ (X i).time) →
  ∀ (U : ℕ → Set E4) (χ : ∀ i, E4 → (X i).data.M),
  CentredChartsRegular X p U χ → FlatWindowConverges X T χ (-1 / 8) (1 / 8) →
    ∀ (η R θ : ℝ), 0 < θ → θ < η → ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop,
      ∀ σ ∈ Icc (-1 / 8 : ℝ) (-η), ∀ x ∈ closedBall (0 : E4) R,
        c * ∫ z in ball (0 : E4) 1, (X i).kernel (p i) (T i) (χ i z) (T i - θ) ≤
          (X i).kernel (p i) (T i) (χ i x) (T i + σ)

/-! ## Glue -/

/-- The splitting start at tolerance `δ ≤ 1/100` and unit scale lies before `T - 1`. -/
theorem splittingStart_le_sub_one {T δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 100) :
    splittingStart T δ 1 ≤ T - 1 := by
  have h : (100 : ℝ) ≤ δ⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ]
    linarith
  simp only [splittingStart, one_pow, mul_one]
  linarith

/-- **The centred chart kernel floor over its two children.** -/
theorem centredChartKernelFloor_of_children
    (hmass : CentredChartPoleMassStatement.{u} E)
    (hharn : CentredChartKernelHarnackStatement.{u} E) :
    CentredChartKernelFloorStatement.{u} E := by
  intro hE A X T p δ hδ _ hδs hreg hks htime _ hrad φ _ U χ hχ hflat η R hη
  have hst : ∀ i, splittingStart (T i) (δ i) 1 ≤ T i - 1 := fun i =>
    splittingStart_le_sub_one (hδ i) (hδs i)
  have hreg' : ∀ i, Icc (T (φ i) - 1) (T (φ i) + 1) ⊆ (X (φ i)).domain.regular :=
    fun i => (Icc_subset_Icc (hst (φ i)) (by linarith)).trans (hreg (φ i))
  have hks' : ∀ i, (X (φ i)).kernelStart ≤ T (φ i) - 1 :=
    fun i => (hks (φ i)).trans (hst (φ i))
  have htime' : ∀ i, T (φ i) + 1 ≤ (X (φ i)).time :=
    fun i => by linarith [htime (φ i)]
  obtain ⟨θ₀, hθ₀, hm⟩ := hmass hE (fun i => X (φ i)) (fun i => T (φ i)) (fun i => p (φ i))
    hreg' hks' htime' (fun i => hrad (φ i)) U χ hχ hflat
  set θ : ℝ := min θ₀ (η / 2) with hθdef
  have hθpos : 0 < θ := lt_min hθ₀ (by linarith)
  have hθη : θ < η := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨c, hc, hh⟩ := hharn hE (fun i => X (φ i)) (fun i => T (φ i)) (fun i => p (φ i))
    hreg' hks' htime' U χ hχ hflat η R θ hθpos hθη
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [hm θ ⟨hθpos, min_le_left _ _⟩, hh] with i hmi hhi σ hσ x hx
  calc c / 2 = c * (1 / 2) := by ring
    _ ≤ c * ∫ z in ball (0 : E4) 1,
          (X (φ i)).kernel (p (φ i)) (T (φ i)) (χ i z) (T (φ i) - θ) :=
        mul_le_mul_of_nonneg_left hmi hc.le
    _ ≤ _ := hhi σ hσ x hx

end RicciFlow.Bamler.Structure
