/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreChartImageL2Proof
import RicciFlow.Bamler.Structure.CentredFlatCoreForwardC1bcProof
import RicciFlow.Bamler.Structure.SliceChartCoordinateBoundTransport
import RicciFlow.Bamler.Structure.LemWeakBckwdsPseudoRows

/-! # The `P*`-neighbourhood children of the flat core

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_splitting_map_HE_control_beyond`
(TeX line 6454) and HK paper arXiv:2008.07093v3, `HK08-arxiv-3.tex`,
`Prop_Var_location_Ric_bound` and `Cor_P_sub_Pvar`(a) (l.1905–1925).

* **Dedupe.** `centredPolePStarCoordBound_of_linear`: the per-`Λ` pole bound
  `CentredPolePStarCoordBoundStatement` follows from the linear one
  `CentredPolePStarLinearBoundStatement` (take `Λ₀ = Λ`).
* **Generic transport bound** (`mem_kernelParabolicNeighborhood_of_local_ricci`). On a Ricci
  flow with a kernel on `[a, b] ⊇ [T - 1, T + 1]` (regular there), if `d_T(p, x) ≤ d` and
  `|Ric| ≤ Λ` on the time-`τ` balls `B(x, τ, R)` over `[T - 1/8, T + 1/8]`, then for
  `σ ∈ [-1/8, 1/8]` the point `(x, T + σ)` lies in `P*(p, T; A, 1/8, 1/8)` whenever
  `d + C(R, Λ) < A`. Proof: the `W₁` triangle inequality, monotonicity of `W₁` under the
  conjugate heat flow and the terminal worldline moment bound
  (`kernel_terminal_worldline_moment_le`, the `Prop_Var_location_Ric_bound` form).
* **Both chart windows** (`centredChartWindowPStar_of_localGeometry`,
  `centredChartWindowPStarLinear_of_localGeometry`) are closed over the single child
  `CentredFlatWindowLocalGeometryStatement`: flat window convergence of the charts gives,
  eventually on `B̄(0, ρ)`, `d_T(p, χ x) ≤ 2 |x|` and `|Ric| ≤ 1` on `B(χ x, τ, 1/4)`.

No `hCharts`, Prop 17.3, Cor 17.2, Nash-transfer or `WorkingAssumptionStatement` input is used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## The generic transport bound -/

/-- The constant of the terminal worldline moment bound over a backward time `1/8`, with a
Ricci bound `Λ` on balls of radius `R`. -/
def pstarWindowConstant (n : ℕ) (R Λ : ℝ) : ℝ :=
  localKernelLocationConstant n (R / Real.sqrt (1 / 8)) (Λ * (1 / 8)) * Real.sqrt (1 / 8)

theorem pstarWindowConstant_nonneg (n : ℕ) {R : ℝ} (hR : 0 < R) (Λ : ℝ) :
    0 ≤ pstarWindowConstant n R Λ :=
  mul_nonneg (localKernelLocationConstant_pos n (by positivity)).le (Real.sqrt_nonneg _)

section Generic

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **Transport into `P*` under a local Ricci bound** (`Cor_P_sub_Pvar`(a) in the form used
here). -/
theorem mem_kernelParabolicNeighborhood_of_local_ricci {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b : ℝ} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    {T : ℝ} (ha : a ≤ T - 1) (hb : T + 1 ≤ b) (hreg : Icc (T - 1) (T + 1) ⊆ D.regular)
    {p x : M} {σ d R Λ : ℝ} {A : ℝ≥0} (hR : 0 < R) (hΛ : 0 ≤ Λ) (hd0 : 0 ≤ d)
    (hσ : σ ∈ Icc (-1 / 8 : ℝ) (1 / 8))
    (hd : riemannianEDistOf (S.base.metric T) p x ≤ ENNReal.ofReal d)
    (hRic : ∀ τ ∈ Icc (T - 1 / 8) (T + 1 / 8), ∀ s ∈ Icc (T - 1 / 8) (T + 1 / 8), ∀ y,
      riemannianEDistOf (S.base.metric τ) x y < ENNReal.ofReal R →
        Real.sqrt (normSq0S (S.base.metric s) y 2 (S.ricciAt s y)) ≤ Λ)
    (hA : d + pstarWindowConstant (Module.finrank ℝ E) R Λ < A) :
    (x, T + σ) ∈ kernelParabolicNeighborhood hK (p, T) A (1 / 8) (1 / 8) := by
  let g := S.base.metric
  have e8 : ((1 / 8 : ℝ≥0) : ℝ) = 1 / 8 := by norm_num
  have hgT := hS.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hK' : IsEvolvingHeatKernel g (T - 1 / 2) (T + 1) K :=
    hK.restrict_of_collar hgT ha (by linarith) (by linarith) hb
  have hreg2 : Icc (T - 1 / 2) (T + 1) ⊆ D.regular :=
    fun s hs => hreg ⟨by linarith [hs.1], hs.2⟩
  have hg' : MetricFamilyLocallySmoothOn g (T - 1 / 2) (T + 1) :=
    hS.smoothMetric.locallySmoothOn_of_subset_regular hreg2
  have hcar : Icc (T - 1 / 2) (T + 1) ⊆ D.carrier := hreg2.trans D.regular_subset
  have hreg' : Ioo (T - 1 / 2) (T + 1) ⊆ D.regular := Ioo_subset_Icc_self.trans hreg2
  have hSR : ∀ r ∈ Ioo (T - 1 / 2) (T + 1), ∀ (z : M) (v : TangentSpace I z),
      -2 * ricciTensor (g r) z v v ≤ deriv (fun u => (g u).inner z v v) r := by
    intro r hr z v
    have hh := (metricDerivAt S hS ⟨r, hreg' hr⟩ z v v).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  have hSRle {s τ : ℝ} (hs : T - 1 / 2 ≤ s) (hτ : τ ≤ T + 1) : ∀ r ∈ Ioo s τ, ∀ (z : M)
      (v : TangentSpace I z), -2 * ricciTensor (g r) z v v ≤
        deriv (fun u => (g u).inner z v v) r :=
    fun r hr => hSR r ⟨hs.trans_lt hr.1, hr.2.trans_le hτ⟩
  set s₀ : ℝ := T - ((1 / 8 : ℝ≥0) : ℝ) with hs₀
  have hs₀' : s₀ = T - 1 / 8 := by rw [hs₀, e8]
  set C := pstarWindowConstant (Module.finrank ℝ E) R Λ with hCdef
  have hCpos : 0 < localKernelLocationConstant (Module.finrank ℝ E) (R / Real.sqrt (1 / 8))
      (Λ * (1 / 8)) := localKernelLocationConstant_pos _ (by positivity)
  have has0 : T - 1 / 2 ≤ s₀ := by linarith
  have hs0T : s₀ ≤ T := by linarith
  have hTb : T ≤ T + 1 := by linarith
  have hs0σ : s₀ ≤ T + σ := by linarith [hσ.1]
  have hσb : T + σ ≤ T + 1 := by linarith [hσ.2]
  have htri := riemannianWassersteinOne_toReal_triangle (g s₀)
    (conjugateKernelProbability g K hK' has0 hs0T hTb p)
    (conjugateKernelProbability g K hK' has0 hs0T hTb x)
    (conjugateKernelProbability g K hK' has0 hs0σ hσb x)
  have hP1 := hK'.wassersteinOne_two_poles_toReal_mono hg' has0 hs0T le_rfl hTb le_rfl hTb
    (hSRle has0 hTb) p x
  rw [conjugateKernelProbability_self, conjugateKernelProbability_self,
    riemannianWassersteinOne_dirac_dirac] at hP1
  have hP1' := hP1.trans (ENNReal.toReal_le_of_le_ofReal hd0 hd)
  have hP2 : (riemannianWassersteinOne (g s₀)
      (conjugateKernelProbability g K hK' has0 hs0T hTb x)
      (conjugateKernelProbability g K hK' has0 hs0σ hσb x)).toReal ≤ C := by
    rcases le_total σ 0 with h | h
    · have hσT : T + σ ≤ T := by linarith
      have hm := hK'.wassersteinOne_two_poles_toReal_mono hg' has0 hs0σ hσT hTb le_rfl hσb
        (hSRle has0 hσb) x x
      rw [conjugateKernelProbability_self] at hm
      have hmom := kernel_terminal_worldline_moment_le S hS (a₀ := T - 1 / 2) (b₀ := T + 1)
        (θ := s₀) (b := T) (R := R) (Λ := Λ) (by linarith) hR hΛ hcar hreg' hg' has0 hTb x
        (fun s hs y hy => hRic T ⟨by linarith, by linarith⟩ s
          ⟨by linarith [hs.1], by linarith [hs.2]⟩ y hy) K hK' (T + σ) ⟨hs0σ, hσT⟩
      rw [show T - s₀ = 1 / 8 by linarith] at hmom
      refine hm.trans (hmom.trans ?_)
      rw [hCdef, pstarWindowConstant]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [hσ.1])) hCpos.le
    · have hm := hK'.wassersteinOne_two_poles_toReal_mono hg' has0 hs0T le_rfl hTb
        (by linarith) hσb (hSRle has0 hTb) x x
      rw [conjugateKernelProbability_self] at hm
      have hmom := kernel_terminal_worldline_moment_le S hS (a₀ := T - 1 / 2) (b₀ := T + 1)
        (θ := T + σ - 1 / 8) (b := T + σ) (R := R) (Λ := Λ) (by linarith) hR hΛ hcar hreg'
        hg' (by linarith) hσb x
        (fun s hs y hy => hRic (T + σ) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ s
          ⟨by linarith [hs.1], by linarith [hs.2, hσ.2]⟩ y hy) K hK' T
          ⟨by linarith [hσ.2], by linarith⟩
      rw [show T + σ - (T + σ - 1 / 8) = 1 / 8 by ring] at hmom
      rw [riemannianWassersteinOne_comm] at hmom
      refine hm.trans (hmom.trans ?_)
      rw [hCdef, pstarWindowConstant]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith [hσ.2])) hCpos.le
  have key := htri.trans (add_le_add hP1' hP2)
  have hbase : a ≤ s₀ := by linarith
  refine ⟨hbase, by dsimp only; linarith, by dsimp only; linarith,
    by dsimp only; linarith, by dsimp only; rw [e8]; linarith [hσ.2], ?_⟩
  exact key.trans_lt hA

end Generic

/-! ## The dedupe of the pole bounds -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

local notation "E4" => EuclideanSpace ℝ (Fin 4)

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **The per-`Λ` pole bound from the linear one.** `CentredPolePStarCoordBoundStatement` is
`CentredPolePStarLinearBoundStatement` at `Λ₀ = Λ`; its curvature-radius and staticity rows
are not needed. -/
theorem centredPolePStarCoordBound_of_linear
    (h : CentredPolePStarLinearBoundStatement.{u} E) :
    CentredPolePStarCoordBoundStatement.{u} E := by
  intro hdim A X y T p B δ h1 h2 h3 h4 h5 h6 h7 h8 h9 _ h11 _ Λ j
  obtain ⟨C, hC⟩ := h hdim A X y T p B δ h1 h2 h3 h4 h5 h6 h7 h8 h9 h11
  exact ⟨C * (1 + Λ), (hC Λ).mono fun i hi w hw => hi Λ le_rfl j w hw⟩

/-! ## The chart windows -/

variable (E) in
/-- **Child: local geometry of flatly converging charts.** Under flat window convergence of the
centred charts `χᵢ` on `[-1/8, 1/8]`, for every `ρ`, eventually for all `|x| ≤ ρ`:
`d_{Tᵢ}(pᵢ, χᵢ x) ≤ 2 |x|`, and `|Ric_{g(s)}| ≤ 1` at every point of every time-`τ` ball
`B(χᵢ x, τ, 1/4)`, for `τ, s ∈ [Tᵢ - 1/8, Tᵢ + 1/8]`.

*Why true.* The pulled-back metrics converge in `C^∞` to `δ` on `[-1/8, 1/8] × B̄(0, ρ + 1)`, so
eventually they lie between `½ δ` and `2 δ` there and their curvature tends to `0` uniformly.
The segment from `0` to `x` gives `d_{Tᵢ}(pᵢ, χᵢ x) ≤ √2 |x|` (as `χᵢ 0 = pᵢ`). The map `χᵢ` is
injective with open image on `Uᵢ ⊇ B̄(0, ρ + 1)` and a local diffeomorphism, so a time-`τ`
curve from `χᵢ x` of length `< 1/4` cannot leave `χᵢ(B(x, 1))` (leaving costs length
`≥ 1/√2`): `B(χᵢ x, τ, 1/4) ⊆ χᵢ(B(0, ρ + 1))`, where `|Ric| ≤ 1` eventually. This is the
step "the `C²` convergence gives `|Ric| ≤ 1`" of the docstrings of
`CentredChartWindowPStarStatement` and `CentredChartWindowPStarLinearStatement`. -/
def CentredFlatWindowLocalGeometryStatement : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (U : ℕ → Set E4) (χ : ∀ i, E4 → (X i).data.M),
  CentredChartsRegular X p U χ → FlatWindowConverges X T χ (-1 / 8) (1 / 8) →
  ∀ ρ : ℝ, ∀ᶠ i in atTop, ∀ x ∈ Metric.closedBall (0 : E4) ρ,
    riemannianEDistOf ((X i).data.S.base.metric (T i)) (p i) (χ i x) ≤
      ENNReal.ofReal (2 * ‖x‖) ∧
    ∀ τ ∈ Icc (T i - 1 / 8) (T i + 1 / 8), ∀ s ∈ Icc (T i - 1 / 8) (T i + 1 / 8),
      ∀ y : (X i).data.M,
        riemannianEDistOf ((X i).data.S.base.metric τ) (χ i x) y < ENNReal.ofReal (1 / 4) →
          Real.sqrt (normSq0S ((X i).data.S.base.metric s) y 2
            ((X i).data.S.ricciAt s y)) ≤ 1

/-- The window membership for one row, from the local geometry at `χ x`. -/
theorem ClosedUnitRicciSource.mem_pstar_of_localGeometry (hdim : Module.finrank ℝ E = 4)
    (X : ClosedUnitRicciSource.{u} E) {T : ℝ}
    (hreg : Icc (T - 100) (T + 100) ⊆ X.domain.regular)
    (ha : X.kernelStart ≤ T - 100) (hb : T + 100 ≤ X.time) {p x : X.data.M} {σ d : ℝ}
    {A : ℝ≥0} (hd0 : 0 ≤ d) (hσ : σ ∈ Icc (-1 / 8 : ℝ) (1 / 8))
    (hd : riemannianEDistOf (X.data.S.base.metric T) p x ≤ ENNReal.ofReal d)
    (hRic : ∀ τ ∈ Icc (T - 1 / 8) (T + 1 / 8), ∀ s ∈ Icc (T - 1 / 8) (T + 1 / 8),
      ∀ y : X.data.M,
        riemannianEDistOf (X.data.S.base.metric τ) x y < ENNReal.ofReal (1 / 4) →
          Real.sqrt (normSq0S (X.data.S.base.metric s) y 2 (X.data.S.ricciAt s y)) ≤ 1)
    (hA : d + pstarWindowConstant 4 (1 / 4) 1 < A) :
    (x, T + σ) ∈ kernelParabolicNeighborhood X.isKernel (p, T) A (1 / 8) (1 / 8) := by
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  rw [← hdim] at hA
  exact mem_kernelParabolicNeighborhood_of_local_ricci X.data.S X.data.isSolution X.isKernel
    (by linarith) (by linarith)
    (fun s hs => hreg ⟨by linarith [hs.1], by linarith [hs.2]⟩) (by norm_num) zero_le_one hd0
    hσ hd hRic hA

/-- **`CentredChartWindowPStarStatement` over the local geometry child.** -/
theorem centredChartWindowPStar_of_localGeometry
    (hgeo : CentredFlatWindowLocalGeometryStatement.{u} E) :
    CentredChartWindowPStarStatement.{u} E := by
  intro hdim X T p U χ hreg ha hb hch hflat ρ
  refine ⟨(2 * ρ + pstarWindowConstant 4 (1 / 4) 1 + 1).toNNReal, ?_⟩
  filter_upwards [hgeo hdim X T p U χ hch hflat ρ] with i hi σ hσ x hx
  obtain ⟨hd, hRic⟩ := hi x hx
  have hxρ : ‖x‖ ≤ ρ := mem_closedBall_zero_iff.mp hx
  have hC := pstarWindowConstant_nonneg 4 (R := 1 / 4) (by norm_num) 1
  refine (X i).mem_pstar_of_localGeometry hdim (hreg i) (ha i) (hb i)
    (by positivity) hσ hd hRic ?_
  rw [Real.coe_toNNReal _ (by linarith [norm_nonneg x])]
  linarith

/-- **`CentredChartWindowPStarLinearStatement` over the local geometry child.** -/
theorem centredChartWindowPStarLinear_of_localGeometry
    (hgeo : CentredFlatWindowLocalGeometryStatement.{u} E) :
    CentredChartWindowPStarLinearStatement.{u} E := by
  intro hdim X T p U χ hreg ha hb hch hflat
  have hC := pstarWindowConstant_nonneg 4 (R := 1 / 4) (by norm_num) 1
  refine ⟨(pstarWindowConstant 4 (1 / 4) 1 + 2).toNNReal, fun ρ => ?_⟩
  filter_upwards [hgeo hdim X T p U χ hch hflat ρ] with i hi σ hσ x hx
  obtain ⟨hd, hRic⟩ := hi x hx
  refine (X i).mem_pstar_of_localGeometry hdim (hreg i) (ha i) (hb i)
    (by positivity) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ hd hRic ?_
  rw [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, coe_nnnorm,
    Real.coe_toNNReal _ (by linarith)]
  nlinarith [norm_nonneg x]

end RicciFlow.Bamler.Structure
