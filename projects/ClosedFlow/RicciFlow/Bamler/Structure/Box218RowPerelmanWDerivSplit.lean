/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218RowWEntropySplit
import RicciFlow.Bamler.Structure.RowNashParabolicRescaleProof
import RicciFlow.Analysis.Entropy.SlicePerelmanIntegral

/-! # Box 2.18, child (W-2b): Perelman's monotonicity on a row, split

`Box218RowPerelmanWDerivStatement` (`Box218RowWEntropySplit.lean:131`, frozen):
`𝒲ᵢ'(τ) = -2τ ∫ |Ric + ∇²fᵢ - g/(2τ)|² dμ_{i,-τ}` for `0 < τ < T_i`
(Perelman, arXiv:math/0211159, §3.1; Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`,
(`eq_ddt_2_NN`) l.1864–1866). It is closed here (`box218RowPerelmanWDeriv_of_children`) over
three children, written with the row density
`uᵢ(σ, z) = ∫ K_i(y, -σ/2; z, -σ) dμ_{i,-σ/2}(y)` (`box218RowDensity`, the reproduction density
already used by `box218RowPotential` and `SmoothSeq.rowNash`):

* (Wb-1) `Box218RowDensityMeasureStatement`: `μ_{i,-σ} = uᵢ(σ, ·) dg_{i,-σ}`.
* (Wb-2) `Box218RowDensityRegularStatement`: `uᵢ` is jointly smooth on `(0, T_i) × M_i` and
  solves the conjugate heat equation `∂_σ uᵢ = Δuᵢ - R uᵢ`.
* (Wb-3) `RowPerelmanWDerivGenericStatement`: on a closed manifold, for every positive smooth
  solution `u` of the conjugate heat equation, `d/dσ 𝒲(g_{-σ}, u_σ, σ) = -2σ ∫ |…|² u dg`, the
  defect being the orthonormal-frame supremum `frameSolitonDefect` (no `hessTensorAt`).

Proved here: positivity of `uᵢ` (from `SmoothSeq.rowNash_density_pos`), the identification
`fᵢ = perelmanPotential n σ uᵢ` of the row potential, and, over (Wb-1), the identities
`𝒲ᵢ(σ) = densityWEntropy g_{-σ} σ uᵢ(σ)` and `rate(-σ) = ∫⁻ uᵢ · 2σ · defect dg_{-σ}`.

*Model checked.* Static flat torus of volume `V`, `μ` uniform: `uᵢ = 1/V` (Wb-1), constant in
`σ` and harmonic with `R = 0` (Wb-2); `f = log V - (n/2) log(4πσ)`, `𝒲 = f - n`,
`𝒲' = -n/(2σ)`, defect `|g/(2σ)|² = n/(4σ²)`, `2σ · n/(4σ²) = n/(2σ)` (Wb-3).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Geometry
open scoped Manifold ContDiff NNReal ENNReal

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

namespace RicciFlow.Bamler.Structure

/-! ## Generic objects -/

/-- The backward-time domain `(0, T)` of a row of lifespan `T`. -/
def box218RowTau (T : ℝ≥0∞) : Set ℝ := {σ | 0 < σ ∧ ENNReal.ofReal σ < T}

theorem box218RowTau_isOpen (T : ℝ≥0∞) : IsOpen (box218RowTau T) :=
  isOpen_Ioi.inter (isOpen_lt ENNReal.continuous_ofReal continuous_const)

theorem neg_mem_limitTimes_of_rowTau {T : ℝ≥0∞} {σ : ℝ} (h : σ ∈ box218RowTau T) :
    -σ ∈ limitTimes T :=
  ⟨by linarith [h.1], by rw [neg_neg]; exact h.2⟩

theorem neg_div_two_mem_limitTimes_of_rowTau {T : ℝ≥0∞} {σ : ℝ} (h : σ ∈ box218RowTau T) :
    -σ / 2 ∈ limitTimes T :=
  ⟨by linarith [h.1], (ENNReal.ofReal_le_ofReal (by linarith [h.1])).trans_lt h.2⟩

/-- **The squared soliton defect `|Ric + ∇²f - c g|²_g` at `p`**, read as the supremum over
`g`-orthonormal frames of `∑_{j,k} (Ric + ∇²f - c g)(e_j, e_k)²` (the Hilbert–Schmidt norm; no
`hessTensorAt`). `box218RowSolitonDefect` is this with `c = |t|⁻¹/2`. -/
def frameSolitonDefect {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (f : M → ℝ) (c : ℝ) (p : M) : ℝ≥0∞ :=
  ⨆ (e : Fin n → TangentSpace (𝓡 n) p)
    (_ : ∀ j k, g.inner p (e j) (e k) = if j = k then 1 else 0),
    ENNReal.ofReal (∑ j, ∑ k, (ricciTensor g p (e j) (e k) + hessFun g f p (e j) (e k) -
      c * g.inner p (e j) (e k)) ^ 2)

/-! ## The row density -/

section Row

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}

open scoped Classical in
/-- **The density `uᵢ(σ, z)` of `μ_{i,-σ}`**, read through the reproduction formula
`uᵢ(σ, z) = ∫ K_i(y, -σ/2; z, -σ) dμ_{i,-σ/2}(y)` (as in `box218RowPotential` at `t = -σ`).
Junk value `0` unless `-σ, -σ/2 ∈ (-T_i, 0)`. -/
def box218RowDensity (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ) (σ : ℝ)
    (z : L.toSmoothSeq.M i) : ℝ :=
  if h : -σ ∈ limitTimes (L.toSmoothSeq.T i) ∧ -σ / 2 ∈ limitTimes (L.toSmoothSeq.T i) then
    ∫ y : (L.toSmoothSeq.rowFlow i).Slice ⟨-σ / 2, h.2⟩, L.K i y (-σ / 2) z (-σ)
      ∂((L.toSmoothSeq.μ i).probability ⟨-σ / 2, h.2⟩ : Measure _)
  else 0

/-- The row density is positive on `(0, T_i)`. -/
theorem box218RowDensity_pos (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ) {σ : ℝ}
    (hσ : σ ∈ box218RowTau (L.toSmoothSeq.T i)) (z : L.toSmoothSeq.M i) :
    0 < box218RowDensity L i σ z := by
  have h1 := neg_mem_limitTimes_of_rowTau hσ
  have h2 := neg_div_two_mem_limitTimes_of_rowTau hσ
  rw [box218RowDensity, dite_eq_left ⟨h1, h2⟩]
  have key : ∀ (s : ℝ) (hs : s ∈ limitTimes (L.toSmoothSeq.T i)), s = -(σ / 2) →
      0 < ∫ y : (L.toSmoothSeq.rowFlow i).Slice ⟨s, hs⟩, L.K i y s z (-σ)
        ∂((L.toSmoothSeq.μ i).probability ⟨s, hs⟩ : Measure _) := by
    intro s hs e
    subst e
    exact L.toSmoothSeq.rowNash_density_pos i hσ.1 h1 hs z
  exact key _ h2 (neg_div 2 σ)

/-- The row potential at `t = -σ` is the Perelman potential of the row density. -/
theorem box218RowPotential_neg_eq (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ) {σ : ℝ}
    (hσ : σ ∈ box218RowTau (L.toSmoothSeq.T i)) :
    box218RowPotential L i (-σ) = perelmanPotential n σ (box218RowDensity L i σ) := by
  rw [RicciFlow.Analysis.Entropy.perelmanPotential_eq_neg_log hσ.1
    (box218RowDensity_pos L i hσ)]
  funext z
  have h : -σ ∈ limitTimes (L.toSmoothSeq.T i) ∧ -σ / 2 ∈ limitTimes (L.toSmoothSeq.T i) :=
    ⟨neg_mem_limitTimes_of_rowTau hσ, neg_div_two_mem_limitTimes_of_rowTau hσ⟩
  simp only [box218RowPotential, box218RowDensity, dite_eq_left h, abs_neg, abs_of_pos hσ.1]

theorem box218RowSolitonDefect_eq_frame (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ) (t : ℝ)
    (p : L.toSmoothSeq.M i) :
    box218RowSolitonDefect L i t p =
      frameSolitonDefect (L.g i t) (box218RowPotential L i t) (|t|⁻¹ / 2) p :=
  rfl

end Row

/-! ## Children -/

/-- **Child (Wb-1): `μ_{i,-σ}` has density `uᵢ(σ, ·)`.** For `0 < σ < T_i`,
`μ_{i,-σ} = uᵢ(σ, ·) dg_{i,-σ}`.
*Why true:* the row metric flow is `metricFlowOfRicciFlowOn` of the heat kernel `K_i`, so its
conjugate heat kernels are `dν_{y,s;t} = K_i(y, s; ·, t) dg_{i,t}`; the reproduction formula of the
conjugate heat flow gives `μ_{i,-σ} = ∫ ν_{y,-σ/2;-σ} dμ_{i,-σ/2}(y)`, and Tonelli gives the
density `uᵢ(σ, ·)`.
*Model:* flat torus, uniform `μ`: `uᵢ = 1/V`. *Size:* 80–150 lines. -/
def Box218RowDensityMeasureStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (i : ℕ) (σ : ℝ) (hσ : σ ∈ box218RowTau (L.toSmoothSeq.T i)),
      (ProbabilityMeasure.toMeasure
          ((L.toSmoothSeq.μ i).probability ⟨-σ, neg_mem_limitTimes_of_rowTau hσ⟩) :
          Measure (L.toSmoothSeq.M i)) =
        (riemannianVolumeMeasure (𝓡 n) (L.toSmoothSeq.M i) (L.g i (-σ))).withDensity
          fun z => ENNReal.ofReal (box218RowDensity L i σ z)

/-- **Child (Wb-2): the row density is a smooth conjugate heat solution.** On `(0, T_i) × M_i`,
`uᵢ` is jointly smooth and `∂_σ uᵢ = Δ_{g_{i,-σ}} uᵢ - R_{g_{i,-σ}} uᵢ`.
*Why true:* by reproduction, near `σ₀` one may fix the base time `s ∈ (-σ₀, 0)`:
`uᵢ(σ, z) = ∫ K_i(y, s; z, -σ) dμ_{i,s}(y)`; the kernel is smooth in `(z, -σ)` and solves the
conjugate heat equation there, uniformly in `y` on the compact `M_i`, so one differentiates under
the integral.
*Model:* flat torus: `uᵢ ≡ 1/V`. *Size:* 120–200 lines. -/
def Box218RowDensityRegularStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (i : ℕ),
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (box218RowDensity L i))
        (box218RowTau (L.toSmoothSeq.T i) ×ˢ univ) ∧
      ∀ σ ∈ box218RowTau (L.toSmoothSeq.T i), ∀ x, HasDerivAt
        (fun s => box218RowDensity L i s x)
        (laplacian (LeviCivita (L.g i (-σ))) (L.g i (-σ)) (box218RowDensity L i σ) x -
          metricScalarAt (L.g i (-σ)) x * box218RowDensity L i σ x) σ

/-- **Child (Wb-3): Perelman's monotonicity formula on a closed manifold** for an arbitrary
positive smooth solution `u` of the conjugate heat equation `∂_σ u = Δu - Ru` along a Ricci flow
on `(-T, 0)`, with `σ = -t`:
`d/dσ 𝒲(g_{-σ}, u_σ, σ) = -∫ u · 2σ |Ric + ∇²f - g/(2σ)|² dg_{-σ}`, `f = perelmanPotential n σ u`.
*Source:* Perelman, arXiv:math/0211159, §3.1; Bamler III (`eq_ddt_2_NN`) (l.1864–1866).
*Existing material:* the pointwise identity
`RicciFlow.Analysis.Entropy.slicePerelmanV_backward_evolution` (with `normSq0S` of
`metricRicciAt + hessianSec - (1/(2σ)) • metricTensor0S`),
`integral_slicePerelmanV_eq_densityWEntropy` (`∫ v dg = densityWEntropy`),
`closed_ricci_weighted_pairing_hasDerivAt` with weight `h ≡ 1` (apply on `Icc (-b) (-a)` and
translate the time); then identify `normSq0S` with the frame supremum.
*Model:* flat torus: `𝒲 = log V - (n/2) log(4πσ) - n`, `𝒲' = -n/(2σ) = -2σ · n/(4σ²)`.
*Size:* 150–250 lines. -/
def RowPerelmanWDerivGenericStatement : Prop :=
  ∀ {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric (𝓡 n) M) (T : ℝ≥0∞),
    RicciFlow.Geometry.Flow.IsRicciFlowOn g (limitTimes T) → ∀ u : ℝ → M → ℝ,
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (box218RowTau T ×ˢ univ) →
    (∀ σ ∈ box218RowTau T, ∀ x, 0 < u σ x) →
    (∀ σ ∈ box218RowTau T, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g (-σ))) (g (-σ)) (u σ) x - metricScalarAt (g (-σ)) x * u σ x) σ) →
    ∀ σ ∈ box218RowTau T,
      HasDerivAt (fun s => densityWEntropy (g (-s)) s (u s))
        (-(∫⁻ x, ENNReal.ofReal (u σ x) * (ENNReal.ofReal (2 * σ) *
            frameSolitonDefect (g (-σ)) (perelmanPotential n σ (u σ)) (σ⁻¹ / 2) x)
          ∂riemannianVolumeMeasure (𝓡 n) M (g (-σ))).toReal) σ

/-! ## The identifications over (Wb-1) -/

section Ident

variable {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}

theorem box218RowDensity_continuous (h2 : Box218RowDensityRegularStatement)
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ) {σ : ℝ}
    (hσ : σ ∈ box218RowTau (L.toSmoothSeq.T i)) : Continuous (box218RowDensity L i σ) :=
  ((h2 L i).1.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
    (fun x => ⟨hσ, mem_univ x⟩)).continuous

/-- Over (Wb-1): `𝒲ᵢ(σ)` is the density W-entropy of `uᵢ(σ, ·)`. -/
theorem box218RowPerelmanW_eq_densityWEntropy (h1 : Box218RowDensityMeasureStatement)
    (h2 : Box218RowDensityRegularStatement) (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ)
    {σ : ℝ} (hσ : σ ∈ box218RowTau (L.toSmoothSeq.T i)) :
    box218RowPerelmanW L i σ =
      densityWEntropy (L.g i (-σ)) σ (box218RowDensity L i σ) := by
  have hmem : 0 < σ ∧ -σ ∈ limitTimes (L.toSmoothSeq.T i) :=
    ⟨hσ.1, neg_mem_limitTimes_of_rowTau hσ⟩
  have hc := box218RowDensity_continuous h2 L i hσ
  have : BorelSpace (L.toSmoothSeq.M i) :=
    RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf _
  rw [box218RowPerelmanW, dite_eq_left hmem]
  change ∫ z : L.toSmoothSeq.M i, _ ∂(ProbabilityMeasure.toMeasure ((L.toSmoothSeq.μ i).probability
    ⟨-σ, neg_mem_limitTimes_of_rowTau hσ⟩) : Measure (L.toSmoothSeq.M i)) = _
  rw [h1 L i σ hσ, integral_withDensity_eq_integral_toReal_smul
    (hc.measurable.ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), box218RowPotential_neg_eq L i hσ]
  unfold densityWEntropy
  rw [finrank_euclideanSpace_fin]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ENNReal.toReal_ofReal (box218RowDensity_pos L i hσ z).le, smul_eq_mul]

/-- Over (Wb-1): the row defect rate at `-σ` is `∫⁻ uᵢ · 2σ · defect dg_{i,-σ}`. -/
theorem box218RowDefectRate_neg_eq (h1 : Box218RowDensityMeasureStatement)
    (h2 : Box218RowDensityRegularStatement) (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (i : ℕ)
    {σ : ℝ} (hσ : σ ∈ box218RowTau (L.toSmoothSeq.T i)) :
    box218RowDefectRate L i (-σ) =
      ∫⁻ x, ENNReal.ofReal (box218RowDensity L i σ x) * (ENNReal.ofReal (2 * σ) *
          frameSolitonDefect (L.g i (-σ)) (perelmanPotential n σ (box218RowDensity L i σ))
            (σ⁻¹ / 2) x)
        ∂riemannianVolumeMeasure (𝓡 n) (L.toSmoothSeq.M i) (L.g i (-σ)) := by
  have hc := box218RowDensity_continuous h2 L i hσ
  have : BorelSpace (L.toSmoothSeq.M i) :=
    RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf _
  rw [box218RowDefectRate, dite_eq_left (neg_mem_limitTimes_of_rowTau hσ)]
  change ∫⁻ p : L.toSmoothSeq.M i, _ ∂(ProbabilityMeasure.toMeasure ((L.toSmoothSeq.μ i).probability
    ⟨-σ, neg_mem_limitTimes_of_rowTau hσ⟩) : Measure (L.toSmoothSeq.M i)) = _
  rw [h1 L i σ hσ, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (hc.measurable.ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [Pi.mul_apply, box218RowSolitonDefect_eq_frame, box218RowPotential_neg_eq L i hσ,
    abs_neg, abs_of_pos hσ.1]

end Ident

/-! ## The glue -/

/-- **(W-2b) over (Wb-1), (Wb-2), (Wb-3).** -/
theorem box218RowPerelmanWDeriv_of_children (h1 : Box218RowDensityMeasureStatement)
    (h2 : Box218RowDensityRegularStatement) (h3 : RowPerelmanWDerivGenericStatement) :
    Box218RowPerelmanWDerivStatement := by
  intro n _ Y₀ τ₀ Tinf L i τ hτ hτT
  have hτ' : τ ∈ box218RowTau (L.toSmoothSeq.T i) := ⟨hτ, hτT⟩
  have hd := h3 (L.g i) (L.toSmoothSeq.T i) (L.toSmoothSeq.isRicciFlowOn i)
    (box218RowDensity L i) (h2 L i).1 (fun σ hσ x => box218RowDensity_pos L i hσ x)
    (h2 L i).2 τ hτ'
  have hev : box218RowPerelmanW L i =ᶠ[𝓝 τ]
      fun s => densityWEntropy (L.g i (-s)) s (box218RowDensity L i s) := by
    filter_upwards [(box218RowTau_isOpen _).mem_nhds hτ'] with σ hσ
    exact box218RowPerelmanW_eq_densityWEntropy h1 h2 L i hσ
  rw [box218RowDefectRate_neg_eq h1 h2 L i hτ']
  exact hd.congr_of_eventuallyEq hev

end RicciFlow.Bamler.Structure
