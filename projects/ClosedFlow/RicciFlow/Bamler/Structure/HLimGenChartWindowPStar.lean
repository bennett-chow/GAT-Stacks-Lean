/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.HLimGenFlatWindowLocalGeometry
import RicciFlow.Bamler.Structure.ZeroDimensionTwoPole

/-! # hLim general-`n` port, row 8 (part 1): the chart windows lie in `P*`-neighbourhoods

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_splitting_map_HE_control_beyond`
(TeX line 6454), with HK paper arXiv:2008.07093v3, `HK08-arxiv-3.tex`,
`Prop_Var_location_Ric_bound` and `Cor_P_sub_Pvar`(a) (l.1905–1925). Plan
`the project notes`, §2 row 8.

Add-only general-`n` siblings of the two chart-window statements and their proofs:

* `CentredChartWindowPStarStatementGen E n` (sibling of `CentredChartWindowPStarStatement`,
  `CentredFlatCoreChartImageL2Proof.lean`) and its proof `centredChartWindowPStarGen`;
* `CentredChartWindowPStarLinearStatementGen E n` (sibling of
  `CentredChartWindowPStarLinearStatement`, `CentredFlatCoreForwardC1bcProof.lean`) and its
  proof `centredChartWindowPStarLinearGen`;
* the `_four` bridges (`Iff.rfl`) and the n=4 corollaries `…_of_gen_four`.

Both proofs are the n=4 proofs `centredChartWindowPStar_of_localGeometry'` and
`centredChartWindowPStarLinear_of_localGeometry'` (`CentredFlatWindowLocalGeometryPrime.lean`)
over the proved Gen local geometry `centredFlatWindowLocalGeometryGen` (row 6), with the
window constant `pstarWindowConstant n (1/4) 1`. The transport lemma
`mem_kernelParabolicNeighborhood_of_local_ricci` needs `finrank E ≠ 0`; in dimension `0` the
manifold is a point and the Wasserstein distance vanishes
(`kernelWasserstein_eq_zero_of_finrank_eq_zero`), so both statements hold for every `n`.

No child is posited. No `hCharts`, Prop 17.3, Cor 17.2, Nash-transfer or
`WorkingAssumptionStatement` input is used. The n=4 files are unchanged.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The statements -/

variable (E) in
/-- **The chart window lies in a `P*`-neighbourhood, in dimension `n`** (general-`n` sibling of
`CentredChartWindowPStarStatement`; `HKCorPnbhdinPstar`, HK paper `Cor_P_sub_Pvar`(a)). If the
charts `χᵢ : ℝⁿ → Mᵢ` (centred at `pᵢ`) pull the metrics `g(Tᵢ + σ)`, `σ ∈ [-1/8, 1/8]`, back
to metrics converging smoothly to the Euclidean one on compacta, then for every `ρ` there is
`Λ` with `(χᵢ x, Tᵢ + σ) ∈ P*(pᵢ, Tᵢ; Λ, -1/8, 1/8)` eventually, for all `|x| ≤ ρ` and
`σ ∈ [-1/8, 1/8]`. -/
def CentredChartWindowPStarStatementGen (n : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  (∀ i, Icc (T i - 100) (T i + 100) ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ T i - 100) → (∀ i, T i + 100 ≤ (X i).time) →
  CentredChartsRegularGen X n p U χ → FlatWindowConvergesGen X n T χ (-1 / 8) (1 / 8) →
  ∀ ρ : ℝ, ∃ Λ : ℝ≥0, ∀ᶠ i in atTop, ∀ σ ∈ Icc (-1 / 8 : ℝ) (1 / 8),
    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ,
      (χ i x, T i + σ) ∈ kernelParabolicNeighborhood (X i).isKernel (p i, T i) Λ (1 / 8) (1 / 8)

variable (E) in
/-- **The chart window lies in linearly growing `P*`-neighbourhoods, in dimension `n`**
(general-`n` sibling of `CentredChartWindowPStarLinearStatement`; `Prop_Var_location_Ric_bound`
and `Cor_P_sub_Pvar`(a)). Under flat window convergence of the charts `χᵢ : ℝⁿ → Mᵢ` on
`[-1/8, 1/8]` there is one `c` with `(χᵢ x, Tᵢ + σ) ∈ P*(pᵢ, Tᵢ; c (1 + |x|), -1/8, 1/8)` for
all `σ ∈ [-1/16, 0]` and `|x| ≤ ρ`, eventually (depending on `ρ`). -/
def CentredChartWindowPStarLinearStatementGen (n : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  (∀ i, Icc (T i - 100) (T i + 100) ⊆ (X i).domain.regular) →
  (∀ i, (X i).kernelStart ≤ T i - 100) → (∀ i, T i + 100 ≤ (X i).time) →
  CentredChartsRegularGen X n p U χ → FlatWindowConvergesGen X n T χ (-1 / 8) (1 / 8) →
  ∃ c : ℝ≥0, ∀ ρ : ℝ, ∀ᶠ i in atTop, ∀ σ ∈ Icc (-1 / 16 : ℝ) 0,
    ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ,
      (χ i x, T i + σ) ∈ kernelParabolicNeighborhood (X i).isKernel (p i, T i)
        (c * (1 + ‖x‖₊)) (1 / 8) (1 / 8)

/-- At `n = 4` the Gen chart window statement is `CentredChartWindowPStarStatement`. -/
theorem centredChartWindowPStarStatementGen_four :
    CentredChartWindowPStarStatementGen.{u} E 4 ↔ CentredChartWindowPStarStatement.{u} E :=
  Iff.rfl

/-- At `n = 4` the Gen linear chart window statement is
`CentredChartWindowPStarLinearStatement`. -/
theorem centredChartWindowPStarLinearStatementGen_four :
    CentredChartWindowPStarLinearStatementGen.{u} E 4 ↔
      CentredChartWindowPStarLinearStatement.{u} E :=
  Iff.rfl

/-! ## One row, any dimension -/

/-- **The window membership for one row, in any dimension.** If `d_T(p, x) ≤ d` and
`|Ric| ≤ 1` on the time-`τ` balls `B(x, τ, 1/4)` over `[T - 1/8, T + 1/8]`, then
`(x, T + σ) ∈ P*(p, T; A, 1/8, 1/8)` whenever `d + C_n < A`, `C_n = pstarWindowConstant n (1/4) 1`.
For `n ≥ 1` this is `mem_kernelParabolicNeighborhood_of_local_ricci`; for `n = 0` the manifold
is a point and the Wasserstein distance is `0`. -/
theorem ClosedUnitRicciSource.mem_pstar_of_localGeometryGen {n : ℕ}
    (hdim : Module.finrank ℝ E = n) (X : ClosedUnitRicciSource.{u} E) {T : ℝ}
    (hreg : Icc (T - 100) (T + 100) ⊆ X.domain.regular)
    (ha : X.kernelStart ≤ T - 100) (hb : T + 100 ≤ X.time) {p x : X.data.M} {σ d : ℝ}
    {A : ℝ≥0} (hd0 : 0 ≤ d) (hσ : σ ∈ Icc (-1 / 8 : ℝ) (1 / 8))
    (hd : riemannianEDistOf (X.data.S.base.metric T) p x ≤ ENNReal.ofReal d)
    (hRic : ∀ τ ∈ Icc (T - 1 / 8) (T + 1 / 8), ∀ s ∈ Icc (T - 1 / 8) (T + 1 / 8),
      ∀ y : X.data.M,
        riemannianEDistOf (X.data.S.base.metric τ) x y < ENNReal.ofReal (1 / 4) →
          Real.sqrt (normSq0S (X.data.S.base.metric s) y 2 (X.data.S.ricciAt s y)) ≤ 1)
    (hA : d + pstarWindowConstant n (1 / 4) 1 < A) :
    (x, T + σ) ∈ kernelParabolicNeighborhood X.isKernel (p, T) A (1 / 8) (1 / 8) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- dimension zero: the two conjugate measures coincide
    subst hn
    have e8 : ((1 / 8 : ℝ≥0) : ℝ) = 1 / 8 := by norm_num
    have hC := pstarWindowConstant_nonneg 0 (R := 1 / 4) (by norm_num) 1
    have hA0 : (0 : ℝ) < A := by linarith
    refine ⟨by dsimp only; rw [e8]; linarith, by dsimp only; linarith,
      by dsimp only; rw [e8]; linarith [hσ.1], by dsimp only; linarith [hσ.2],
      by dsimp only; rw [e8]; linarith [hσ.2], ?_⟩
    rw [kernelWasserstein_eq_zero_of_finrank_eq_zero hdim X.isKernel (by linarith),
      ENNReal.toReal_zero]
    exact hA0
  · have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
    rw [← hdim] at hA
    exact mem_kernelParabolicNeighborhood_of_local_ricci X.data.S X.data.isSolution X.isKernel
      (by linarith) (by linarith)
      (fun s hs => hreg ⟨by linarith [hs.1], by linarith [hs.2]⟩) (by norm_num) zero_le_one hd0
      hσ hd hRic hA

/-! ## The proofs -/

/-- **`CentredChartWindowPStarStatementGen`**, proved for every `n` over the Gen local
geometry (row 6). -/
theorem centredChartWindowPStarGen (n : ℕ) :
    CentredChartWindowPStarStatementGen.{u} E n := by
  intro hdim X T p U χ hreg ha hb hch hflat ρ
  have hreg1 : ∀ i, Icc (T i - 1) (T i + 1) ⊆ (X i).domain.regular := fun i =>
    (Icc_subset_Icc (by linarith) (by linarith)).trans (hreg i)
  refine ⟨(2 * ρ + pstarWindowConstant n (1 / 4) 1 + 1).toNNReal, ?_⟩
  filter_upwards [centredFlatWindowLocalGeometryGen n hdim X T p U χ hreg1 hch hflat ρ]
    with i hi σ hσ x hx
  obtain ⟨hd, hRic⟩ := hi x hx
  have hxρ : ‖x‖ ≤ ρ := mem_closedBall_zero_iff.mp hx
  have hC := pstarWindowConstant_nonneg n (R := 1 / 4) (by norm_num) 1
  refine (X i).mem_pstar_of_localGeometryGen hdim (hreg i) (ha i) (hb i)
    (by positivity) hσ hd hRic ?_
  rw [Real.coe_toNNReal _ (by linarith [norm_nonneg x])]
  linarith

/-- **`CentredChartWindowPStarLinearStatementGen`**, proved for every `n` over the Gen local
geometry (row 6). -/
theorem centredChartWindowPStarLinearGen (n : ℕ) :
    CentredChartWindowPStarLinearStatementGen.{u} E n := by
  intro hdim X T p U χ hreg ha hb hch hflat
  have hreg1 : ∀ i, Icc (T i - 1) (T i + 1) ⊆ (X i).domain.regular := fun i =>
    (Icc_subset_Icc (by linarith) (by linarith)).trans (hreg i)
  have hC := pstarWindowConstant_nonneg n (R := 1 / 4) (by norm_num) 1
  refine ⟨(pstarWindowConstant n (1 / 4) 1 + 2).toNNReal, fun ρ => ?_⟩
  filter_upwards [centredFlatWindowLocalGeometryGen n hdim X T p U χ hreg1 hch hflat ρ]
    with i hi σ hσ x hx
  obtain ⟨hd, hRic⟩ := hi x hx
  refine (X i).mem_pstar_of_localGeometryGen hdim (hreg i) (ha i) (hb i)
    (by positivity) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ hd hRic ?_
  rw [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, coe_nnnorm,
    Real.coe_toNNReal _ (by linarith)]
  nlinarith [norm_nonneg x]

/-! ## Dimension four -/

/-- At `n = 4` the Gen proof gives `CentredChartWindowPStarStatement`. -/
theorem centredChartWindowPStar_of_gen_four : CentredChartWindowPStarStatement.{u} E :=
  centredChartWindowPStarStatementGen_four.mp (centredChartWindowPStarGen 4)

/-- At `n = 4` the Gen proof gives `CentredChartWindowPStarLinearStatement`. -/
theorem centredChartWindowPStarLinear_of_gen_four :
    CentredChartWindowPStarLinearStatement.{u} E :=
  centredChartWindowPStarLinearStatementGen_four.mp (centredChartWindowPStarLinearGen 4)

end RicciFlow.Bamler.Structure
