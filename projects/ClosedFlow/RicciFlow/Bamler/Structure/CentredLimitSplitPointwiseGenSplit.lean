/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitTieIdentitiesGenProof
import RicciFlow.Bamler.Structure.CentredLimitSplitDenseReachProof
import RicciFlow.Bamler.Structure.CentredLimitSplitRowDistanceProof

/-! # Child (a1-P) in dimension `n`, the diagonal pointwise limit, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7127–7129 (`Lem_splitting_map_HE_control_beyond`, `Lem_conv_P_star`); Bamler II,
arXiv:2008.09298v2, Theorem 9.31. Target: `CentredLimitSplitPointwiseStatementGen E n`
(`CentredLimitSplitTieGenProof.lean:118`). Units and pointing as there: the rows
`CentredSplitRowsGen.pastLimitRow` are pointed at `(pᵢ, sᵢ + 1/2)`, the centre `(pᵢ, sᵢ)` sits
at shifted time `-1/2`, and the rows are read at row time `sᵢ`.

## Classification of the `n = 4` tree

At `n = 4` the target is `centredLimitSplitPointwise_of_children`
(`CentredLimitSplitPointwiseProof.lean:177`) over DenseReach and DenseExtend. Every node reads
`CentredPastRows` (`h.limitRow`, `zᵢ`, `Fin 2`, `c.dim = 4`), so none is reused unchanged; the
generic pieces (`exists_tendsto_of_dense_equicont`, the limit-row glue `Dg`,
`limitRowMapLocalDistance`, `limitRowConvergeImageClose`, `centredLimitPointsConverge_kernel_le`,
`mem_limitRowStar_of_regularStar`) are reused unchanged. Ported here (dictionary
`h.limitRow ↦ h.pastLimitRow`, `limitRow_tolerance_tendsto ↦ pastLimitRow_tolerance_tendsto`,
`limitRow_shiftStart ↦ pastLimitRow_shiftStart`, `inv_ge ↦ pastInvGe`, `Fin 2 ↦ Fin (n - 2)`,
`c.dim = 4 ↦ c.dim = n`, `(zᵢ).time ↦ sᵢ`, `centredSplitCoord ↦ centredSplitCoordGen`):

* PROVED `centredLimitSplitPointwiseGen_of_children` (port of the diagonal extraction,
  `CentredLimitSplitPointwiseProof.lean:177`) over DenseReachGen and DenseExtendGen;
* PROVED `centredLimitSplitDenseReachGen_of_bound` (port of
  `CentredLimitSplitDenseReachProof.lean:133`) over ReachBoundGen;
* PROVED `centredLimitSplitEquicontGen_of_children`, `centredLimitSplitDenseExtendGen_of_children`
  (port of `CentredLimitSplitDenseExtendChildren.lean:282, 312`) over GradBoundGen and
  RowDistanceGen;
* PROVED `centredLimitSplitRowDistanceGen` (port of `CentredLimitSplitRowDistanceProof.lean:59`,
  no open child).

Open Gen children:

* `CentredLimitSplitReachBoundStatementGen` — port of `CentredLimitSplitReachBoundStatement`
  (`CentredLimitSplitDenseReachProof.lean:87`), proved at `n = 4` by
  `centredLimitSplitReachBound_of_transfer` (`CentredLimitSplitReachBoundProof.lean:235`, about
  75 lines + helpers) over the transfer `centredLimitRowKernelTransfer`
  (`CentredLimitRowKernelTransferProof.lean:37`, about 60 lines); about 250 lines in all;
* `CentredLimitSplitGradBoundStatementGen` — port of `CentredLimitSplitGradBoundStatement`
  (`CentredLimitSplitDenseExtendChildren.lean:154`), proved at `n = 4` by
  `centredLimitSplitGradBound_of_chartFamily` (`CentredLimitSplitGradPointwiseProof.lean:374`)
  over the chart family (proved in Gen form); about 300 lines.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The two halves of (a1-P) -/

/-- **(a1-P-i) in dimension `n`: a countable reached dense family with bounded coordinates**
(port of `CentredLimitSplitDenseReachStatement`, `CentredLimitSplitPointwiseProof.lean:96`).
Proved below over `CentredLimitSplitReachBoundStatementGen`. -/
def CentredLimitSplitDenseReachStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = n → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∃ xk : ℕ → R.flow.SpaceTime, ∃ r : ℕ → ∀ j, (X (φ (κ j))).data.M,
      (∀ k, CentredLimitPointsConverge C κ (fun _ => -1 / 2) (r k) (xk k)) ∧
      (∀ k, ∃ M : ℝ, ∀ j a, |centredSplitCoordGen (B (φ (κ j))) (y (φ (κ j)))
        (s (φ (κ j))) (p (φ (κ j))) a (r k j)| ≤ M) ∧
      ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
        (-1 / 2 : ℝ) ∈ interior c.times → c.dim = n → ∀ q' : c.Carrier,
        c.toSpaceTime (q', ⟨-1 / 2, hc⟩) ∈ closure (range xk)

/-- **(a1-P-ii) in dimension `n`: convergence on a reached dense family extends to a tie**
(port of `CentredLimitSplitDenseExtendStatement`, `CentredLimitSplitPointwiseProof.lean:150`).
Proved below over `CentredLimitSplitGradBoundStatementGen` and the proved row distance. -/
def CentredLimitSplitDenseExtendStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = n → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ (xk : ℕ → R.flow.SpaceTime) (r : ℕ → ∀ j, (X (φ (κ j))).data.M),
      (∀ k, CentredLimitPointsConverge C κ (fun _ => -1 / 2) (r k) (xk k)) →
      (∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
        (-1 / 2 : ℝ) ∈ interior c.times → c.dim = n → ∀ q' : c.Carrier,
        c.toSpaceTime (q', ⟨-1 / 2, hc⟩) ∈ closure (range xk)) →
    ∀ σ : ℕ → ℕ, StrictMono σ →
      (∀ k a, ∃ v : ℝ, Tendsto (fun j => centredSplitCoordGen (B (φ (κ (σ j))))
        (y (φ (κ (σ j)))) (s (φ (κ (σ j)))) (p (φ (κ (σ j)))) a (r k (σ j)))
        atTop (𝓝 v)) →
    ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = n → ∀ q' : c.Carrier,
      ∃ v : Fin (n - 2) → ℝ,
        CentredLimitPointTieGen C (κ ∘ σ) v (c.toSpaceTime (q', ⟨-1 / 2, hc⟩))

/-! ## The open children -/

/-- **Open child (a1-P-R), ReachBoundGen: the coordinates are eventually bounded along a
reached sequence** (Bamler III lines 7127–7129, `Lem_splitting_map_HE_control_beyond` with
`Lem_conv_P_star`). Port of `CentredLimitSplitReachBoundStatement`
(`CentredLimitSplitDenseReachProof.lean:87`; at `n = 4` proved by
`centredLimitSplitReachBound_of_transfer`, `CentredLimitSplitReachBoundProof.lean:235`, over
`centredLimitRowKernelTransfer`, `CentredLimitRowKernelTransferProof.lean:37`; about 250 lines).
With all binders of (a1-P), if row points `r j` at row time `sᵢ` (shifted time `-1/2`) converge
within `C` along `κ` to a point `x`, then the normalized coordinates `Bᵢ(yᵢ - yᵢ(pᵢ, sᵢ))` at
`r j` are eventually bounded.

*Why true.* As at `n = 4`: `x` and `c₀(q₀, -1/2)` lie in one limit slice at finite distance
`d`; their limit kernels are `W₁`-within `d` at earlier times, which transfers to the rows
(`limitToRowKernelWasserstein_le`, generic); so `(r j, sᵢ)` eventually lies in
`P*(pᵢ, sᵢ; d + 2, -1/2, 1/2)`, where the coordinates are bounded by `C(A)(d + 3)`
(`abs_centredCoord_le_winHEGen`, J194 β-Gen; `pastRowSlab_wassersteinOnePrimal_eq`, J205).
*Paper check.* `n = 2`: `Fin 0`, any `M` works. Not vacuous: static flat rows, linear `y`. -/
def CentredLimitSplitReachBoundStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = n → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ (x : R.flow.SpaceTime) (r : ∀ j, (X (φ (κ j))).data.M),
      CentredLimitPointsConverge C κ (fun _ => -1 / 2) r x →
      ∃ M : ℝ, ∀ᶠ j in atTop, ∀ a, |centredSplitCoordGen (B (φ (κ j))) (y (φ (κ j)))
        (s (φ (κ j))) (p (φ (κ j))) a (r j)| ≤ M

/-- **Open child (a1-P-G), GradBoundGen: the local gradient bound at a regular limit point**
(Bamler III lines 7127–7129, `Lem_splitting_map_HE_control_beyond`; Bamler II Theorem 9.31).
Port of `CentredLimitSplitGradBoundStatement` (`CentredLimitSplitDenseExtendChildren.lean:154`;
at `n = 4` proved by `centredLimitSplitGradBound_of_chartFamily`,
`CentredLimitSplitGradPointwiseProof.lean:374`, about 300 lines over the chart family). With the
binders of (a1-P) and a regular chart point `x = c(q', -1/2)` (dimension `n`, `-1/2` interior),
there are a neighbourhood `U` of `x` and `Λ`, `ρ > 0` such that for every row sequence `xs`
converging within `C` along `κ ∘ σ` to a point of `U`, eventually every row point `y'` with
`d_{sᵢ}(xs j, y') ≤ ρ` has `|Bᵢ(yᵢ - yᵢ(pᵢ, sᵢ))_a(y') - Bᵢ(yᵢ - yᵢ(pᵢ, sᵢ))_a(xs j)| ≤
Λ d_{sᵢ}(xs j, y')`.

*Why true.* As at `n = 4`: smooth convergence near the regular point `x` (Theorem 9.31), the
order-`1` chart-family jet bound (proved in Gen form, `centredWindowChartCoordSupGen` and the
chart family closers) and integration along short curves.
*Paper check.* `n = 2`: `Fin 0`, the bound is vacuous. Not vacuous at `n = 3`: static flat
rows, identity correspondence, linear `y`: `Λ = ‖B‖`. -/
def CentredLimitSplitGradBoundStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = n → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ σ : ℕ → ℕ, StrictMono σ →
    ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = n → ∀ q' : c.Carrier,
    ∃ U ∈ 𝓝 (c.toSpaceTime (q', ⟨-1 / 2, hc⟩)), ∃ Λ ρ : ℝ, 0 < ρ ∧
      ∀ x₁ ∈ U, ∀ xs : ∀ j, (X (φ (κ (σ j)))).data.M,
        CentredLimitPointsConverge C (κ ∘ σ) (fun _ => -1 / 2) xs x₁ →
        ∀ᶠ j in atTop, ∀ (y' : (X (φ (κ (σ j)))).data.M) (a : Fin (n - 2)),
          riemannianEDistOf ((X (φ (κ (σ j)))).data.S.base.metric (s (φ (κ (σ j)))))
            (xs j) y' ≤ ENNReal.ofReal ρ →
          |centredSplitCoordGen (B (φ (κ (σ j)))) (y (φ (κ (σ j)))) (s (φ (κ (σ j))))
              (p (φ (κ (σ j)))) a y' -
            centredSplitCoordGen (B (φ (κ (σ j)))) (y (φ (κ (σ j)))) (s (φ (κ (σ j))))
              (p (φ (κ (σ j)))) a (xs j)| ≤
            Λ * (riemannianEDistOf ((X (φ (κ (σ j)))).data.S.base.metric
              (s (φ (κ (σ j))))) (xs j) y').toReal

/-! ## The row distance comparison, proved -/

/-- **(a1-P-D), RowDistanceGen: row distances at nearby regular limit points** (Bamler III line
7129, `Lem_conv_P_star`; Bamler II Theorem 9.31(c)). Port of
`CentredLimitSplitRowDistanceStatement` (`CentredLimitSplitDenseExtendChildren.lean:210`);
proved below by `centredLimitSplitRowDistanceGen`. -/
def CentredLimitSplitRowDistanceStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ)
    (h : CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D) (Y : ℝ)
    (hent : h.PastPoleEntropy Y) (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.pastLimitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.pastLimitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = n → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun j => p (φ (κ j)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ σ : ℕ → ℕ, StrictMono σ →
    ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = n → ∀ q' : c.Carrier,
    ∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝 (c.toSpaceTime (q', ⟨-1 / 2, hc⟩)),
      ∀ x₁ ∈ U, ∀ x₂ ∈ U, ∀ xs₁ xs₂ : ∀ j, (X (φ (κ (σ j)))).data.M,
        CentredLimitPointsConverge C (κ ∘ σ) (fun _ => -1 / 2) xs₁ x₁ →
        CentredLimitPointsConverge C (κ ∘ σ) (fun _ => -1 / 2) xs₂ x₂ →
        ∀ᶠ j in atTop, riemannianEDistOf ((X (φ (κ (σ j)))).data.S.base.metric
          (s (φ (κ (σ j))))) (xs₁ j) (xs₂ j) ≤ ENNReal.ofReal ε

/-- **RowDistanceGen, proved** (line-for-line port of `centredLimitSplitRowDistance`,
`CentredLimitSplitRowDistanceProof.lean:59`): glued maps `ψᵢ` of Theorem 9.31 on `(-1, 0)`,
`x ∈ ℛ*`, `limitRowMapLocalDistance` at `ε / 4`, `limitRowConvergeImageClose`, and the triangle
inequality through `ψᵢ x₁`, `ψᵢ x`, `ψᵢ x₂`. Row time `Tᵢ - 1/2 = sᵢ`. -/
theorem centredLimitSplitRowDistanceGen {n : ℕ} :
    CentredLimitSplitRowDistanceStatementGen.{u} E n := by
  intro _ _ _ A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ _ _ hconv
    σ hσ c hc hint _ q' ε hε
  have htol := h.pastLimitRow_tolerance_tendsto Y hent
  have hR : R.times = Iic 0 := hlim.2.1
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hlim (-1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by norm_num) hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  obtain ⟨Dg⟩ := limitRowSpacetimeWholeSequence' (E := E) Y (h.pastLimitRow Y hent) htol φ R C
    hlim (-1) N hlt hS hI hIn hcompat fun σ hσ => by
      obtain ⟨ns, hns, D', -, hpt⟩ := hglue Y (h.pastLimitRow Y hent) htol φ R C hlim (-1) N hlt
        hS hI hIn hcompat σ hσ
      exact ⟨ns, hns, ⟨⟨D', fun x hx s hs hsm =>
        hpt x (D'.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩
  set Star := limitRowStar (h.pastLimitRow Y hent) φ R C N (-1) hI hIn hcompat with hStar
  set x := c.toSpaceTime (q', ⟨-1 / 2, hc⟩) with hx
  have hxS : x ∈ Star :=
    mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn hcompat
      (c.isRegularPoint (q', ⟨-1 / 2, hc⟩)
        (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hint)))
      (show (-1 / 2 : ℝ) ∈ Ioo (-1) 0 by norm_num)
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨U₀, hU₀, hev⟩ := limitRowMapLocalDistance htol hlim hlt hS
    Dg.toLimitRowSpacetimeMapsAlong' hxS hε4
  have hSo : IsOpen Star := isOpen_limitRowStar hR hS hI hIn hcompat
  have hκσ : StrictMono (κ ∘ σ) := hκ.comp hσ
  have hev' := hκσ.tendsto_atTop.eventually hev
  have hcen : CentredLimitPointsConverge C (κ ∘ σ) (fun _ => -1 / 2)
      (fun j => p (φ (κ (σ j)))) (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) := hconv.comp hσ
  refine ⟨U₀ ∩ Star, inter_mem hU₀ (hSo.mem_nhds hxS), ?_⟩
  have one : ∀ x₁ ∈ U₀ ∩ Star, ∀ xs₁ : ∀ j, (X (φ (κ (σ j)))).data.M,
      CentredLimitPointsConverge C (κ ∘ σ) (fun _ => -1 / 2) xs₁ x₁ →
      ∀ᶠ j in atTop, riemannianEDistOf ((X (φ (κ (σ j)))).data.S.base.metric
        (s (φ (κ (σ j))))) (Dg.map ((κ ∘ σ) j) x) (xs₁ j) ≤
          ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) := by
    intro x₁ hx₁ xs₁ h₁
    obtain ⟨ht, -⟩ := centredLimitPointsConverge_kernel_le hlim hcen h₁ (d := ⊤)
      (Eventually.of_forall fun _ => le_top)
    have ht' : (x₁.time : ℝ) = -1 / 2 := by rw [ht]; rfl
    have h₁' : LimitRowAlongPointsConverge C (κ ∘ σ) (fun _ => (x₁.time : ℝ)) xs₁ x₁ := by
      rw [ht']
      exact h₁
    have hcl := limitRowConvergeImageClose htol hlim hlt Dg hx₁.2 hκσ h₁' (ε / 4) hε4
    filter_upwards [hcl, hev'] with j hn hm
    have e : s (φ (κ (σ j))) + 1 / 2 + -1 / 2 = s (φ (κ (σ j))) := by ring
    have hm' : riemannianEDistOf ((X (φ (κ (σ j)))).data.S.base.metric
        (s (φ (κ (σ j))) + 1 / 2 + -1 / 2)) (Dg.map ((κ ∘ σ) j) x)
          (Dg.map ((κ ∘ σ) j) x₁) ≤ ENNReal.ofReal (ε / 4) :=
      hm x₁ hx₁.1 (x.time : ℝ) (Or.inl rfl)
    rw [ht'] at hn
    have hn' : riemannianEDistOf ((X (φ (κ (σ j)))).data.S.base.metric
        (s (φ (κ (σ j))) + 1 / 2 + -1 / 2)) (Dg.map ((κ ∘ σ) j) x₁) (xs₁ j) <
          ENNReal.ofReal (ε / 4) := hn
    rw [e] at hm' hn'
    exact (riemannianEDistOf_triangle _ _ (Dg.map ((κ ∘ σ) j) x₁) _).trans
      (add_le_add hm' hn'.le)
  intro x₁ hx₁ x₂ hx₂ xs₁ xs₂ h₁ h₂
  filter_upwards [one x₁ hx₁ xs₁ h₁, one x₂ hx₂ xs₂ h₂] with j hn₁ hn₂
  rw [riemannianEDistOf_comm] at hn₁
  refine (riemannianEDistOf_triangle _ _ (Dg.map ((κ ∘ σ) j) x) _).trans
    ((add_le_add hn₁ hn₂).trans_eq ?_)
  rw [← ENNReal.ofReal_add hε4.le hε4.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-! ## The dense extension over the gradient bound -/

/-- **(a1-P-ii) over GradBoundGen and RowDistanceGen** (port of
`centredLimitSplitEquicont_of_children` and `centredLimitSplitDenseExtend_of_children`,
`CentredLimitSplitDenseExtendChildren.lean:282, 312`): local equicontinuity with
`ε' = min ρ (ε / (|Λ| + 1))`, then the generic Cauchy argument
`exists_tendsto_of_dense_equicont` coordinatewise along `rₖ ∘ σ`. -/
theorem centredLimitSplitDenseExtendGen_of_children {n : ℕ}
    (hG : CentredLimitSplitGradBoundStatementGen.{u} E n)
    (hD : CentredLimitSplitRowDistanceStatementGen.{u} E n) :
    CentredLimitSplitDenseExtendStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    xk r hr hden σ hσ hv c hc hint hcd q'
  have hE : ∀ (a : Fin (n - 2)) (ε : ℝ), 0 < ε →
      ∃ U ∈ 𝓝 (c.toSpaceTime (q', ⟨-1 / 2, hc⟩)),
      ∀ x₁ ∈ U, ∀ x₂ ∈ U, ∀ xs₁ xs₂ : ∀ j, (X (φ (κ (σ j)))).data.M,
        CentredLimitPointsConverge C (κ ∘ σ) (fun _ => -1 / 2) xs₁ x₁ →
        CentredLimitPointsConverge C (κ ∘ σ) (fun _ => -1 / 2) xs₂ x₂ →
        ∀ᶠ j in atTop,
          |centredSplitCoordGen (B (φ (κ (σ j)))) (y (φ (κ (σ j)))) (s (φ (κ (σ j))))
              (p (φ (κ (σ j)))) a (xs₁ j) -
            centredSplitCoordGen (B (φ (κ (σ j)))) (y (φ (κ (σ j)))) (s (φ (κ (σ j))))
              (p (φ (κ (σ j)))) a (xs₂ j)| ≤ ε := by
    intro a ε hε
    obtain ⟨U₁, hU₁, Λ, ρ, hρ, hgrad⟩ := hG hdim hn A X y s p B δ D h Y hent φ R C hlim κ
      hκ c₀ q₀ hq₀ hc₀d hc₀t hconv σ hσ c hc hint hcd q'
    have hε'pos : 0 < min ρ (ε / (|Λ| + 1)) := lt_min hρ (by positivity)
    obtain ⟨U₂, hU₂, hdist⟩ := hD hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀
      hq₀ hc₀d hc₀t hconv σ hσ c hc hint hcd q' _ hε'pos
    refine ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, fun x₁ hx₁ x₂ hx₂ xs₁ xs₂ h₁ h₂ => ?_⟩
    filter_upwards [hgrad x₁ hx₁.1 xs₁ h₁, hdist x₁ hx₁.2 x₂ hx₂.2 xs₁ xs₂ h₁ h₂] with j hg hd
    have hb := hg (xs₂ j) a (hd.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
    have hdr := ENNReal.toReal_le_of_le_ofReal hε'pos.le hd
    have hd0 : 0 ≤ (riemannianEDistOf ((X (φ (κ (σ j)))).data.S.base.metric
        (s (φ (κ (σ j))))) (xs₁ j) (xs₂ j)).toReal := ENNReal.toReal_nonneg
    have h3 : min ρ (ε / (|Λ| + 1)) ≤ ε / (|Λ| + 1) := min_le_right _ _
    have h4 : |Λ| * (ε / (|Λ| + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg Λ]
    rw [abs_sub_comm]
    exact hb.trans ((mul_le_mul_of_nonneg_right (le_abs_self Λ) hd0).trans
      ((mul_le_mul_of_nonneg_left (hdr.trans h3) (abs_nonneg Λ)).trans h4))
  have key : ∀ a : Fin (n - 2), ∃ v : ℝ, ∀ xs : ∀ j, (X (φ (κ (σ j)))).data.M,
      CentredLimitPointsConverge C (κ ∘ σ) (fun _ => -1 / 2) xs
        (c.toSpaceTime (q', ⟨-1 / 2, hc⟩)) →
      Tendsto (fun j => centredSplitCoordGen (B (φ (κ (σ j)))) (y (φ (κ (σ j))))
        (s (φ (κ (σ j)))) (p (φ (κ (σ j)))) a (xs j)) atTop (𝓝 v) := fun a =>
    exists_tendsto_of_dense_equicont
      (fun (t : ∀ j, (X (φ (κ (σ j)))).data.M) x =>
        CentredLimitPointsConverge C (κ ∘ σ) (fun _ => -1 / 2) t x)
      (fun t j => centredSplitCoordGen (B (φ (κ (σ j)))) (y (φ (κ (σ j))))
        (s (φ (κ (σ j)))) (p (φ (κ (σ j)))) a (t j))
      (fun k j => r k (σ j)) (hden c hc hint hcd q') (fun k => (hr k).comp hσ)
      (fun k => hv k a) (hE a)
  choose v hv' using key
  exact ⟨v, fun xs hxs a => hv' a xs hxs⟩

/-! ## The reached dense family over the reach bound -/

/-- An eventually bounded sequence of finitely many real coordinates is bounded. -/
private theorem exists_forall_abs_le_of_eventually_gen {k : ℕ} {f : ℕ → Fin k → ℝ} {M : ℝ}
    (hf : ∀ᶠ j in atTop, ∀ a, |f j a| ≤ M) : ∃ M' : ℝ, ∀ j a, |f j a| ≤ M' := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hf
  refine ⟨max M (∑ m ∈ Finset.range N, ∑ b, |f m b|), fun j a => ?_⟩
  rcases lt_or_ge j N with hj | hj
  · refine le_max_of_le_right ?_
    calc |f j a| ≤ ∑ b, |f j b| :=
          Finset.single_le_sum (f := fun b => |f j b|) (fun b _ => abs_nonneg _)
            (Finset.mem_univ a)
      _ ≤ ∑ m ∈ Finset.range N, ∑ b, |f m b| :=
          Finset.single_le_sum (f := fun m => ∑ b, |f m b|)
            (fun m _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_range.2 hj)
  · exact le_max_of_le_left (hN j hj a)

/-- **(a1-P-i) over ReachBoundGen** (line-for-line port of
`centredLimitSplitDenseReach_of_bound`, `CentredLimitSplitDenseReachProof.lean:133`):
separability of the regular slice points at `-1/2`, the glued maps of Theorem 9.31 for the
reach, and the reach bound. -/
theorem centredLimitSplitDenseReachGen_of_bound {n : ℕ}
    (hbd : CentredLimitSplitReachBoundStatementGen.{u} E n) :
    CentredLimitSplitDenseReachStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
  have htol := h.pastLimitRow_tolerance_tendsto Y hent
  obtain ⟨N, hN⟩ := IsLimitRowSlabLimit.exists_setting_restrict htol hlim (-1)
  obtain ⟨hlt, hS⟩ := hN N le_rfl
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by norm_num) hlt hS
  have hcompat := hS.regularPartsCompatible'
  have hglue : LimitRowSpacetimeGlueAlongTendstoStatement.{u} E :=
    limitRowSpacetimeGlueAlongTendsto_of_core limitRowGlueMapsCoreTendsto'
      limitRowGlueFloorsWorldline
  obtain ⟨Dg⟩ := limitRowSpacetimeWholeSequence' (E := E) Y (h.pastLimitRow Y hent) htol φ R C
    hlim (-1) N hlt hS hI hIn hcompat fun σ hσ => by
      obtain ⟨ns, hns, D', -, hpt⟩ := hglue Y (h.pastLimitRow Y hent) htol φ R C hlim (-1) N hlt
        hS hI hIn hcompat σ hσ
      exact ⟨ns, hns, ⟨⟨D', fun x hx s hs hsm =>
        hpt x (D'.star_subset_regular hx) hx.1 s hs hsm⟩⟩⟩
  set G : Set R.flow.SpaceTime := {x | ∃ (c : R.flow.RegularChart)
    (hc : (-1 / 2 : ℝ) ∈ c.times), (-1 / 2 : ℝ) ∈ interior c.times ∧ c.dim = n ∧
      ∃ q' : c.Carrier, c.toSpaceTime (q', ⟨-1 / 2, hc⟩) = x} with hGdef
  have hRt : (-1 / 2 : ℝ) ∈ R.times := by rw [hlim.2.1]; norm_num
  set t₀ : R.times := ⟨-1 / 2, hRt⟩ with ht₀
  have htime : ∀ x ∈ G, x.time = t₀ := by
    rintro _ ⟨c, hc, -, -, q', rfl⟩
    exact Subtype.ext rfl
  have hstar : ∀ x ∈ G,
      x ∈ limitRowStar (h.pastLimitRow Y hent) φ R C N (-1) hI hIn hcompat := by
    rintro _ ⟨c, hc, hint, -, q', rfl⟩
    exact mem_limitRowStar_of_regularStar (limitRowRegularStar E) htol hlim hS hI hIn hcompat
      ⟨c, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hint),
        ⟨(q', ⟨-1 / 2, hc⟩), rfl⟩⟩ (show (-1 / 2 : ℝ) ∈ Ioo (-1) 0 by norm_num)
  let ι : R.flow.Slice t₀ → R.flow.SpaceTime := fun q => ⟨t₀, q⟩
  have hacc : MetricFlow.IsLeftAccumulationTime R.times (t₀ : ℝ) := by
    have hmem : ∀ a : ℝ, a ∈ R.times ↔ a ≤ 0 := fun a => Set.ext_iff.1 hlim.2.1 a
    have ht : (t₀ : ℝ) = -1 / 2 := rfl
    intro ε hε
    exact ⟨(t₀ : ℝ) - ε / 2, (hmem _).2 (by linarith), by linarith, by linarith⟩
  have hι : Continuous ι := R.flow.continuous_sliceInclusion t₀ hacc
  have hfib : ∀ x ∈ G, ∃ q : R.flow.Slice t₀, ι q = x := by
    intro x hx
    have ht := htime x hx
    obtain ⟨t, q⟩ := x
    change t = t₀ at ht
    subst ht
    exact ⟨q, rfl⟩
  have hx₀ : c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) ∈ G := by
    refine ⟨c₀, hq₀, interior_mono hc₀t ?_, hc₀d, q₀, rfl⟩
    rw [interior_Ioo]
    norm_num
  obtain ⟨q₁, hq₁⟩ := hfib _ hx₀
  set P : Set (R.flow.Slice t₀) := ι ⁻¹' G with hPdef
  have hP : Nonempty P := ⟨⟨q₁, show ι q₁ ∈ G by rw [hq₁]; exact hx₀⟩⟩
  have : SecondCountableTopology (R.flow.Slice t₀) :=
    UniformSpace.secondCountable_of_separable _
  have : TopologicalSpace.SeparableSpace P := inferInstance
  set d := TopologicalSpace.denseSeq P with hddef
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq P
  have hxG : ∀ k, ι (d k).1 ∈ G := fun k => (d k).2
  have hreach : ∀ k, CentredLimitPointsConverge C κ (fun _ => -1 / 2)
      (fun j => Dg.map (κ j) (ι (d k).1)) (ι (d k).1) := by
    intro k
    have hpt := Dg.point_tendsto _ (hstar _ (hxG k)) (fun _ => -1 / 2) tendsto_const_nhds
      fun j => by
        refine ⟨?_, by norm_num⟩
        rw [h.pastLimitRow_shiftStart]
        have := h.pastInvGe (φ (id j))
        linarith
    exact hpt.comp' hκ
  refine ⟨fun k => ι (d k).1, fun k j => Dg.map (κ j) (ι (d k).1), hreach, fun k => ?_, ?_⟩
  · obtain ⟨M, hM⟩ := hbd hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀
      hc₀d hc₀t hconv _ _ (hreach k)
    exact exists_forall_abs_le_of_eventually_gen hM
  · intro c hc hint hcd q'
    have hx : c.toSpaceTime (q', ⟨-1 / 2, hc⟩) ∈ G := ⟨c, hc, hint, hcd, q', rfl⟩
    obtain ⟨q, hq⟩ := hfib _ hx
    have hqP : q ∈ P := show ι q ∈ G by rw [hq]; exact hx
    rw [← hq]
    exact map_mem_closure (f := fun v : P => ι v.1) (hι.comp continuous_subtype_val)
      (hd ⟨q, hqP⟩) (by rintro _ ⟨k, rfl⟩; exact ⟨k, rfl⟩)

/-! ## Assembly -/

/-- **(a1-P) over its two halves: the diagonal extraction by compactness** (port of
`centredLimitSplitPointwise_of_children`, `CentredLimitSplitPointwiseProof.lean:177`). The
coordinate vectors lie in the compact, first countable product `∏ₖ [-Mₖ, Mₖ]^{n-2}`; one
subsequence `σ` makes all of them converge, and the extension ties every chart point along
`κ ∘ σ`. -/
theorem centredLimitSplitPointwiseGen_of_children {n : ℕ}
    (hA : CentredLimitSplitDenseReachStatementGen.{u} E n)
    (hB : CentredLimitSplitDenseExtendStatementGen.{u} E n) :
    CentredLimitSplitPointwiseStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
  obtain ⟨xk, r, hr, hbd, hden⟩ :=
    hA hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
  choose M hM using hbd
  let u : ℕ → ℕ → Fin (n - 2) → ℝ := fun j k a => centredSplitCoordGen (B (φ (κ j)))
    (y (φ (κ j))) (s (φ (κ j))) (p (φ (κ j))) a (r k j)
  have hK : IsCompact (univ.pi fun k : ℕ => univ.pi fun _ : Fin (n - 2) => Icc (-M k) (M k)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : ∀ j,
      u j ∈ univ.pi fun k : ℕ => univ.pi fun _ : Fin (n - 2) => Icc (-M k) (M k) :=
    fun j => mem_univ_pi.2 fun k => mem_univ_pi.2 fun a => abs_le.1 (hM k j a)
  obtain ⟨v, -, σ, hσ, hv⟩ := hK.tendsto_subseq hmem
  refine ⟨σ, hσ, hB hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d
    hc₀t hconv xk r hr hden σ hσ fun k a => ⟨v k a, ?_⟩⟩
  exact tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hv k) a

/-! ## Corollaries -/

/-- **(a1-P) over ReachBoundGen and GradBoundGen** (RowDistanceGen is proved). -/
theorem centredLimitSplitPointwiseGen_of_reachBound_gradBound {n : ℕ}
    (hbd : CentredLimitSplitReachBoundStatementGen.{u} E n)
    (hG : CentredLimitSplitGradBoundStatementGen.{u} E n) :
    CentredLimitSplitPointwiseStatementGen.{u} E n :=
  centredLimitSplitPointwiseGen_of_children (centredLimitSplitDenseReachGen_of_bound hbd)
    (centredLimitSplitDenseExtendGen_of_children hG centredLimitSplitRowDistanceGen)

/-- **The fiber survival (a) in dimension `n` over ReachBoundGen, GradBoundGen and (a3)
FiberTubeGen.** -/
theorem centredLimitFiberSurvivalGen_of_reachBound_gradBound_tube {n : ℕ}
    (hbd : CentredLimitSplitReachBoundStatementGen.{u} E n)
    (hG : CentredLimitSplitGradBoundStatementGen.{u} E n)
    (htube : CentredLimitFiberTubeSurvivalStatementGen.{u} E n) :
    CentredLimitFiberSurvivalStatementGen.{u} E n :=
  centredLimitFiberSurvivalGen_of_pointwise_tube
    (centredLimitSplitPointwiseGen_of_reachBound_gradBound hbd hG) htube

end RicciFlow.Bamler.Structure
