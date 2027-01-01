/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatChartsGenSplit
import RicciFlow.Bamler.Structure.HLimGenChartImageL2
import RicciFlow.Analysis.Heat.EuclideanJetLimits

/-! # The past linear coordinates in dimension `n`, split at the `n = 4` A2 DAG

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7128–7135). Target: child 5 of `CentredPastFlatChartsGenSplit.lean` (job J47),
`CentredPastLinearCoordinatesStatementGen E n`. It is closed here
(`centredPastLinearCoordinatesGen_of_children`) over four dimension-`n` children, each the port
of one child of the `n = 4` assembly `centredPastLinearCoordinates_of_children`
(`CentredFlatCoreA2C1Proof.lean:442`, 25 lines, ported below).

## The `n = 4` proof DAG of A2 (HEAD of 2026-12-09; `CentredFlatCoreClosed.lean:96–116`)

* A2 = `centredPastLinearCoordinates_of_children` A2a A2b A2c A2d: the generic extraction
  `exists_subseq_linear_limit` (`EuclideanJetLimits.lean:69`, any `V`, any finite `ι`).
* A2a `CentredPastSliceJetBoundsStatement` = `centredPastSliceJetBounds_of_children hFF hImg`
  (`CentredFlatCoreJetBoundsProof.lean:553`, 45 lines, with `pastChartCoord_eventually_contDiffOn`
  `:411` and `centredWindowCoord_uniformlySmooth` `:455`).
* A2b `CentredPastSliceHessianDecayStatement` = `centredPastSliceHessianDecay_of_children` A2a
  (`CentredFlatCoreHessianDecayProof.lean:170`, 40 lines, generic lemma `:46`) over the `L²`
  row `centredPastSliceHessianL2Decay_of_splittingL2 hFF hJJ hSL2`
  (`CentredFlatCoreSplittingL2.lean:481`, 47 lines).
* A2c `CentredPastSliceGramStatement` = `centredPastSliceGram_of_children` A2a
  (`CentredFlatCoreGramPoleProof.lean:208`, 45 lines, generic lemmas `:49–165`) over
  `centredPastSliceGramL2Decay_of_splittingL2 hFF hJJ hSL2` (`CentredFlatCoreSplittingL2.lean:528`,
  70 lines).
* A2d `CentredPastPoleValueStatement` = `centredPastPoleValue_of_children hLapBd hLapDec`
  (`CentredFlatCoreGramPoleProof.lean:342`, 80 lines) over the pole Laplacian bound
  `CentredPolePastLaplacianBoundStatement` (`:256`; **open at `n = 4`, no producer**) and
  `centredPolePastLaplacianDecay_of_splittingL2 hA1 hFF hJJ hHD hSL2`
  (`CentredFlatCoreSplittingL2.lean:780` with `:602`, ~210 lines; uses A1 and C1c).
* The shared `L²` row `hSL2` = `centredSplittingChartL2Decay_of_children'`
  (`CentredChartJetComparisonPrime.lean:108`) over the kernel floor and the primed jet
  comparison.

Gen pieces already proved: `forwardFlatChartsGen` (hFF), `centredChartImageL2BoundGen` (hImg),
`centredForwardJointJetBoundsGen` (hJJ, J59), `flatWindowChartMetricWindowGen` (J55),
`centredChartKernelFloorGen`, `centredChartJetComparisonGen'`. Open in Gen form: C1c (J61) and
A1 (`CentredPastFlatLimitChartsStatementGen`, over children 1–4 of J47).

## The dimension-`n` children (this file)

1. `CentredPastSliceJetBoundsStatementGen` (port of A2a);
2. `CentredPastSliceHessianDecayStatementGen` (port of A2b with its `L²` row);
3. `CentredPastSliceGramStatementGen` (port of A2c with its `L²` row);
4. `CentredPastPoleValueStatementGen` (port of A2d; at `n = 4` it rests on the open pole
   Laplacian bound).

All take exactly the premises of the target. For `n = 2` each is vacuous (`Fin 0`).

*Import note.* This file imports `CentredPastFlatChartsGenSplit.lean`, which declares
`CentredChartsRegularGen.subseq` and `FlatWindowConvergesGen.subseq`; the same two names are
declared in `CentredForwardCoordinatesGenSplit.lean`, so no module can import both. A port of
A2a–A2c that needs `CentredForwardJointJetBoundsGenProof.lean` must resolve that clash first.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open RicciFlow.Analysis.Heat.EuclideanJetLimits
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The coordinates at the past slice, read in charts from `ℝⁿ` -/

/-- The centred coordinates `B (y - y(p, T))` (`k` components) at the past slice `T - 1/16`,
read in charts `χ i : ℝⁿ → M_{φ i}`. The dimension-four form is `pastChartCoord`
(`pastChartCoordGen_four`). -/
def pastChartCoordGen {X : ℕ → ClosedUnitRicciSource.{u} E} {n k : ℕ}
    (B : ℕ → Matrix (Fin k) (Fin k) ℝ) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (T : ℕ → ℝ)
    (p : ∀ i, (X i).data.M) (φ : ℕ → ℕ)
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X (φ i)).data.M) (i : ℕ) (j : Fin k)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  centredCoordsGen B y T p φ i j (T (φ i) - 1 / 16) (χ i x)

/-- At `n = 4`, `k = 2` the Gen past chart coordinates are `pastChartCoord`. -/
theorem pastChartCoordGen_four {X : ℕ → ClosedUnitRicciSource.{u} E}
    (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (T : ℕ → ℝ)
    (p : ∀ i, (X i).data.M) (φ : ℕ → ℕ)
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X (φ i)).data.M) :
    pastChartCoordGen B y T p φ χ = pastChartCoord B y T p φ χ :=
  rfl

/-! ## The children -/

/-- **Child A2a (Gen): jet bounds at the past slice** (interior parabolic estimates, TeX lines
7128–7129; port of `CentredPastSliceJetBoundsStatement`, proved at `n = 4` by
`centredPastSliceJetBounds_of_children`). Same premises as
`CentredPastLinearCoordinatesStatementGen`. The coordinates at time `sᵢ - 1/16`, read in the
charts, are eventually smooth on `B(0, N + 2)` and have eventually bounded derivatives of every
order on `B̄(0, N + 1)`.

*Why true.* The row band contains `[sᵢ - 3, sᵢ + 3]`, so `forwardFlatChartsGen` extends the
flat convergence to `[-1/8, 1/8]`; then `centredChartImageL2BoundGen` bounds `Y` in `L²` on
chart images and the interior core on the window `(-1/16 - 1/32, -1/16 + 1/32)` (Gen form of
`centredWindowCoord_uniformlySmooth`, via `flatWindowChartMetricWindowGen`) bounds every
derivative at the slice. Smoothness: `y` is smooth on the band, `χ i` on `U i`.

*Edge cases.* `n = 2`: vacuous (`j : Fin 0`). `n = 3`: one coordinate.

*Port.* `CentredFlatCoreJetBoundsProof.lean:553` (45 lines) and `:411` (20 lines), over the
Gen window lemma behind `centredForwardJointJetBoundsGen` (J59); ~100 lines. -/
def CentredPastSliceJetBoundsStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ),
  CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D →
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X (φ i)).data.M),
  CentredChartsRegularGen (fun i => X (φ i)) n (fun i => p (φ i)) U χ →
  FlatWindowConvergesGen (fun i => X (φ i)) n (fun i => s (φ i)) χ (-1 / 8) (-1 / 16) →
    ∀ (N : ℕ) (j : Fin (n - 2)),
      (∀ᶠ i in atTop, ContDiffOn ℝ ∞ (pastChartCoordGen B y s p φ χ i j)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (N + 2))) ∧
      ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ i in atTop, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n))
        (N + 1), ‖iteratedFDeriv ℝ k (pastChartCoordGen B y s p φ χ i j) x‖ ≤ C

/-- **Child A2b (Gen): Hessian decay at the past slice** (TeX lines 7130–7133; port of
`CentredPastSliceHessianDecayStatement`, proved at `n = 4` by
`centredPastSliceHessianDecay_of_children` over A2a and
`centredPastSliceHessianL2Decay_of_splittingL2`). Same premises as
`CentredPastLinearCoordinatesStatementGen`. The chart second derivatives of the coordinates at
time `sᵢ - 1/16` tend to `0` uniformly on every ball.

*Why true.* The strong splitting bound `∫∫ |∇² y|² dν dt ≤ C δᵢ → 0`, the conjugate kernel
floor on chart images (`centredChartKernelFloorGen`) and the jet comparison
(`centredChartJetComparisonGen'`) give the chart Hessian `→ 0` in `L²` on thick cylinders
below the slice; with the joint jet bounds (`centredForwardJointJetBoundsGen`) this upgrades to
uniform decay at the slice (`eventually_norm_le_of_lintegral_sq_thick`, dimension-free).

*Edge cases.* `n = 2`: vacuous. `n = 3`: one coordinate.

*Port.* `CentredFlatCoreHessianDecayProof.lean:170` (40 lines), the Hessian `L²` row
`CentredFlatCoreSplittingL2.lean:481` (47 lines), and the Gen form of
`centredSplittingChartL2Decay_of_children'` (`CentredChartJetComparisonPrime.lean:108`);
~200 lines, `E4 ↦ ℝⁿ`. -/
def CentredPastSliceHessianDecayStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ),
  CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D →
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X (φ i)).data.M),
  CentredChartsRegularGen (fun i => X (φ i)) n (fun i => p (φ i)) U χ →
  FlatWindowConvergesGen (fun i => X (φ i)) n (fun i => s (φ i)) χ (-1 / 8) (-1 / 16) →
    ∀ R ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      ∀ j : Fin (n - 2), ‖iteratedFDeriv ℝ 2 (pastChartCoordGen B y s p φ χ i j) x‖ ≤ ε

/-- **Child A2c (Gen): the gradient Gram matrix at the centre** (TeX lines 7130–7135; port of
`CentredPastSliceGramStatement`, proved at `n = 4` by `centredPastSliceGram_of_children` over
A2a and `centredPastSliceGramL2Decay_of_splittingL2`). Same premises as
`CentredPastLinearCoordinatesStatementGen`. The Euclidean gradients at `0` of the chart
coordinates at time `sᵢ - 1/16` have Gram matrix tending to the identity.

*Why true.* The strong splitting Gram error `∫∫ |⟨∇yₐ, ∇y_b⟩ - δₐ_b| dν dt ≤ δᵢ → 0`, the kernel
floor on chart images and the jet comparison give `⟨∇yₐ, ∇y_b⟩ → δₐ_b` in `L¹` on chart
cylinders; the joint jet bounds make it uniform; at `0` the chart metric tends to the Euclidean
one, so the Euclidean gradients have the same limit Gram matrix.

*Edge cases.* `n = 2`: vacuous (`j k : Fin 0`). `n = 3`: `|∇Y(0)| → 1`.

*Port.* `CentredFlatCoreGramPoleProof.lean:208` (45 lines; generic lemmas `:49–165` reused),
the Gram `L²` row `CentredFlatCoreSplittingL2.lean:528` (70 lines) and the shared Gen
`hSL2`; ~200 lines. -/
def CentredPastSliceGramStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ),
  CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D →
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X (φ i)).data.M),
  CentredChartsRegularGen (fun i => X (φ i)) n (fun i => p (φ i)) U χ →
  FlatWindowConvergesGen (fun i => X (φ i)) n (fun i => s (φ i)) χ (-1 / 8) (-1 / 16) →
    ∀ j k : Fin (n - 2), Tendsto (fun i => inner ℝ
      (gradient (pastChartCoordGen B y s p φ χ i j) 0)
      (gradient (pastChartCoordGen B y s p φ χ i k) 0)) atTop
      (𝓝 (if j = k then 1 else 0))

/-- **Child A2d (Gen): the pole value at the past slice** (TeX lines 7128–7135, `y∞(x∞) = 0`;
port of `CentredPastPoleValueStatement`, proved at `n = 4` by `centredPastPoleValue_of_children`
over the pole Laplacian bound, **open at `n = 4`**, and the pole Laplacian decay). Same row
premises as `CentredPastLinearCoordinatesStatementGen`, no charts. The coordinates
`B (y - y(pᵢ, sᵢ))` at the centre `pᵢ` and time `sᵢ - 1/16` tend to `0`.

*Why true.* `Y(pᵢ, sᵢ) = 0`, so `Y(pᵢ, sᵢ - 1/16) = -∫_{sᵢ - 1/16}^{sᵢ} ΔY(pᵢ, σ) dσ`. On
`P(pᵢ, sᵢ; 1)` the curvature is bounded (`r_Rm(pᵢ, sᵢ) ≥ 1`) and interior estimates bound
`|ΔY(pᵢ, σ)| ≤ C`; for fixed `η > 0` the kernel floor and the Hessian integral `≤ C δᵢ` give
`sup_{σ ≤ sᵢ - η} |ΔY(pᵢ, σ)| → 0`. Hence `limsup |Y(pᵢ, sᵢ - 1/16)| ≤ C η` for every `η`.

*Edge cases.* `n = 2`: vacuous. `n = 3`: one coordinate.

*Port.* `CentredFlatCoreGramPoleProof.lean:342` (80 lines) over the Gen pole Laplacian bound
(port of `CentredPolePastLaplacianBoundStatement`, `:256`, no `n = 4` proof) and the Gen pole
Laplacian decay (`CentredFlatCoreSplittingL2.lean:602–809`, ~210 lines, over A1 Gen and C1c
Gen); split before porting. -/
def CentredPastPoleValueStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ),
  CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D →
    ∀ j : Fin (n - 2), Tendsto (fun i => splittingLinearAction (B i)
      (poleShiftedCoordinates (y i) (s i) (p i)) j (s i - 1 / 16) (p i)) atTop (𝓝 0)

/-! ## The assembly -/

/-- **`CentredPastLinearCoordinatesStatementGen` over its four children** (port of
`centredPastLinearCoordinates_of_children`). The generic extraction
`exists_subseq_linear_limit` on `V = ℝⁿ`, `ι = Fin (n - 2)`, applied to the coordinates at the
past slice read in the charts; the value at `0` is the pole value since `χ i 0 = p (φ i)`. -/
theorem centredPastLinearCoordinatesGen_of_children {n : ℕ}
    (hJ : CentredPastSliceJetBoundsStatementGen.{u} E n)
    (hH : CentredPastSliceHessianDecayStatementGen.{u} E n)
    (hG : CentredPastSliceGramStatementGen.{u} E n)
    (hP : CentredPastPoleValueStatementGen.{u} E n) :
    CentredPastLinearCoordinatesStatementGen.{u} E n := by
  intro hdim hn hWA A X y s p B δ D hrows φ hφ U χ hreg hflat
  have hJ' := hJ hdim hn hWA A X y s p B δ D hrows φ hφ U χ hreg hflat
  have hH' := hH hdim hn hWA A X y s p B δ D hrows φ hφ U χ hreg hflat
  have hG' := hG hdim hn hWA A X y s p B δ D hrows φ hφ U χ hreg hflat
  have hP' := hP hdim hn hWA A X y s p B δ D hrows
  have hP'' : ∀ j, Tendsto (fun i => pastChartCoordGen B y s p φ χ i j 0) atTop (𝓝 0) := by
    intro j
    refine Tendsto.congr (fun i => ?_) ((hP' j).comp hφ.tendsto_atTop)
    simp only [Function.comp_apply, pastChartCoordGen, centredCoordsGen]
    rw [(hreg.1 i).2.2]
  obtain ⟨ψ, hψ, v, hv, hconv⟩ := exists_subseq_linear_limit
    (fun j i => pastChartCoordGen B y s p φ χ i j) (fun N j => hJ' N j) hH' hG' hP''
  exact ⟨ψ, hψ, v, hv, fun K hK m ε hε => hconv K hK m ε hε⟩

end RicciFlow.Bamler.Structure
