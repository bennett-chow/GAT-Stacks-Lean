/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitSliceFiberFloorGenProof
import RicciFlow.Bamler.Structure.CentredLimitFiberLiftCoreChildren
import RicciFlow.Bamler.Structure.CentredLimitCentreCaptureProof
import RicciFlow.Bamler.Structure.ChartwiseFiberPathLiftEuclideanProof
import RicciFlow.Bamler.Structure.RegularLevelSmoothPathProof

/-! # Child 7a-4 in dimension `n`, the fiber floor in the limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7141
and the first half of line 7142. Target: `CentredLimitFiberFloorLimitStatementGen E n`
(`CentredLimitSliceFiberFloorGenProof.lean:109`). Units and pointing as there: the rows
`CentredSplitRowsGen.pastLimitRow` are pointed at `(pᵢ, sᵢ + 1/2)`, and the centre `(pᵢ, sᵢ)`
sits at shifted time `-1/2`, row time `sᵢ`, where the source floor `fiberFloorGen` is read.

## Classification of the `n = 4` tree

At `n = 4` the target is `centredLimitFiberFloorLimit` (`Prop171FourFrontierV12.lean:39`)
`= centredLimitFiberFloorLimit_of_lift` (`CentredLimitFiberFloorLimitProof.lean:336`) over

* 7a-4(i) the lift `CentredLimitFiberLiftStatement` (`CentredLimitFiberFloorLimitProof.lean:104`):
  **port**, `CentredLimitFiberLiftStatementGen` below, the fiber of `yᵢ(sᵢ, ·)` through `pᵢ` in
  place of the selected `{y = (z.first, z.second)}`. Its assembly
  `centredLimitFiberLift_of_children` (`CentredLimitFiberLiftChildren.lean:298`) reads
  - 7a-2 `hid`: Gen **proved** (`centredLimitTieIdentitiesGen`);
  - the slice child `hS`: Gen **proved** (`centredLimitTieSpaceTimeSliceGen`) with the pinning
    `CentredLimitPointTieGen.eq_of_coordinateLimit`;
  - (a) `RegularLevelSmoothPathStatement`: generic, **reused unchanged**
    (`regularLevelSmoothPath`);
  - (c-i) `CentredLimitCentreCaptureStatement`: **port**, `centredLimitCentreCaptureGen` below,
    over the bare-`LimitRow` lemmas `limitRowConvergentPointFloor`, `limitRowFloorPointsClose'`,
    `SliceConvergence.exists_tendsto_chart_eq_of_edist` (**reused unchanged**);
  - (c-ii) `CentredLimitFiberLiftCoreStatement`: **port**, `centredLimitFiberLiftCoreGen` below,
    over the generic `chartwiseFiberPathLift`, `sliceConvergenceCurveLengthBound`,
    `centredLimitPointsConverge_chart_of_tendsto`, `centredLimitPointsConverge_comp_sliceId`
    (**reused unchanged**) and `fiberLiftCoreGen_eq_of_coords` (the `Fin 2` lemma for any `k`).
* 7a-4(ii) the length comparison `IntrinsicFiberFloorCurveStatement` (nested regular levels,
  `riemannianEDist`): **not needed** in dimension `n`. The source floor `IntrinsicFiberFloorAtGen`
  measures `subsetPathEDist`, an infimum of `riemannianPathELength` over `C¹` curves in the
  fiber, so the comparison is `iInf_le` and `Ioo ⊆ Icc` (`intrinsicFiberFloorAtGen_curve`).

Port dictionary: `h.limitRow ↦ h.pastLimitRow`, `h.limitRow_tolerance_tendsto ↦
h.pastLimitRow_tolerance_tendsto`, `h.start_add ↦ h.pastStartAdd`, `h.det ↦ h.det_ne`,
`h.fiber_tendsto ↦ h.radius_tendsto`, `Fin 2 ↦ Fin (n - 2)`, `c.dim = 4 ↦ c.dim = n`,
`(z i).time ↦ s i`, `centredPoleCoords B y (fun i => (z i).time) p ↦ centredPoleCoordsGen B y s p`.

The target is proved here with no open children: `centredLimitFiberFloorLimitGen`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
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

/-! ## The statements -/

/-- **7a-4(i) in dimension `n`: the lifted paths** (port of `CentredLimitFiberLiftStatement`,
`CentredLimitFiberFloorLimitProof.lean:104`; Bamler III line 7141). With all binders of 7a-4-Gen,
every point `q'` of the component through `q` of the chart fiber `{y∞ ∘ c(·, -1/2) = 0}` is, along
a further subsequence `κ''`, the within-`C` limit of the endpoints of smooth row curves `γⱼ` from
`pᵢ`, lying in the fiber `{yᵢ(sᵢ, ·) = yᵢ(sᵢ, pᵢ)}`, of time-`sᵢ` length on `[0, 1]` at most one
constant `ℓ`. -/
def CentredLimitFiberLiftStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ yfun : Fin (n - 2) → R.flow.SpaceTime → ℝ,
    CentredLimitSplitTieGen C (κ ∘ κ') yfun →
    ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = n → ∀ q : c.Carrier,
      c.toSpaceTime (q, ⟨-1 / 2, hc⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
      ∀ q' ∈ connectedComponentIn {q'' | ∀ a, yfun a (c.toSpaceTime (q'', ⟨-1 / 2, hc⟩)) = 0} q,
      ∃ ℓ : ℝ, ∃ κ'' : ℕ → ℕ, StrictMono κ'' ∧
        ∃ γ : ∀ j, ℝ → (X (φ (κ (κ' (κ'' j))))).data.M,
          (∀ j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (γ j)) ∧
          (∀ j t a, y (φ (κ (κ' (κ'' j)))) a (s (φ (κ (κ' (κ'' j))))) (γ j t) =
            y (φ (κ (κ' (κ'' j)))) a (s (φ (κ (κ' (κ'' j))))) (p (φ (κ (κ' (κ'' j)))))) ∧
          (∀ j, γ j 0 = p (φ (κ (κ' (κ'' j))))) ∧
          (∀ j, unitCurveLength
            ((X (φ (κ (κ' (κ'' j))))).data.S.base.metric (s (φ (κ (κ' (κ'' j)))))) (γ j) ≤
              ENNReal.ofReal ℓ) ∧
          CentredLimitPointsConverge C (κ ∘ κ' ∘ κ'') (fun _ => -1 / 2) (fun j => γ j 1)
            (c.toSpaceTime (q', ⟨-1 / 2, hc⟩))

/-- **7a-4(c-i) in dimension `n`: the centres are captured by the slice charts** (port of
`CentredLimitCentreCaptureStatement`, `CentredLimitFiberLiftChildren.lean:165`; Bamler II
Theorem 9.31). For a slice convergence `Lc₀` at `-1/2` onto `(c.Carrier, g'_{-1/2})` whose
chart images of `q` converge within `C` along `κ ∘ κ'` to `c(q, -1/2) = x∞`, there are chart
points `q̃ⱼ → q`, eventually in the chart domain, with `Lc₀.chart(q̃ⱼ) = pᵢ`. -/
def CentredLimitCentreCaptureStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ κ' : ℕ → ℕ, StrictMono κ' →
    ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = n → ∀ q : c.Carrier,
      c.toSpaceTime (q, ⟨-1 / 2, hc⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
    ∀ Lc₀ : SliceConvergence (h.pastLimitRow Y hent) φ (-1 / 2) (c.metric (-1 / 2)),
      CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2)
        (fun j => Lc₀.chart ((κ ∘ κ') j) q) (c.toSpaceTime (q, ⟨-1 / 2, hc⟩)) →
      ∃ qt : ℕ → c.Carrier, Tendsto qt atTop (𝓝 q) ∧
        ∀ᶠ j in atTop, qt j ∈ Lc₀.domain ((κ ∘ κ') j) ∧
          Lc₀.chart ((κ ∘ κ') j) (qt j) = p (φ ((κ ∘ κ') j))

/-- **7a-4(c-ii) in dimension `n`: the implicit-function lift of a fiber path** (port of
`CentredLimitFiberLiftCoreStatement`, `CentredLimitFiberLiftChildren.lean:237`; Bamler III line
7141, `Lem_conv_P_star`). For `Lc₀` with the reach along `κ ∘ κ'`, a coordinate limit `Ψ₀` of
`Bᵢ(yᵢ - yᵢ(pᵢ, sᵢ))` on `Lc₀` along `κ ∘ κ' ∘ κ''`, a smooth `γ` in `{Ψ₀ = 0}` with `Ψ₀`
submersive along it, and captured centres `q̃ⱼ → γ 0`, there are `ℓ`, `κ'''` and smooth row
curves from `pᵢ` in `{yᵢ(sᵢ, ·) = yᵢ(sᵢ, pᵢ)}` of time-`sᵢ` length `≤ ℓ`, whose endpoints
converge within `C` to `c(γ 1, -1/2)`. -/
def CentredLimitFiberLiftCoreStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∀ κ' : ℕ → ℕ, StrictMono κ' →
    ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = n →
    ∀ Lc₀ : SliceConvergence (h.pastLimitRow Y hent) φ (-1 / 2) (c.metric (-1 / 2)),
      (∀ q' : c.Carrier, CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2)
        (fun j => Lc₀.chart ((κ ∘ κ') j) q') (c.toSpaceTime (q', ⟨-1 / 2, hc⟩))) →
    ∀ κ'' : ℕ → ℕ, StrictMono κ'' → ∀ Ψ₀ : Fin (n - 2) → c.Carrier → ℝ,
      Lc₀.CoordinateLimit (centredPoleCoordsGen B y s p) ((κ ∘ κ') ∘ κ'') Ψ₀ →
    ∀ γ : ℝ → c.Carrier, ContMDiff 𝓘(ℝ, ℝ) (𝓡 c.dim) ∞ γ → (∀ t a, Ψ₀ a (γ t) = 0) →
      (∀ t, ScalarFamilySubmersiveAt (𝓡 c.dim) Ψ₀ (γ t)) →
    ∀ qt : ℕ → c.Carrier, Tendsto qt atTop (𝓝 (γ 0)) →
      (∀ᶠ j in atTop, qt j ∈ Lc₀.domain ((κ ∘ κ') j) ∧
        Lc₀.chart ((κ ∘ κ') j) (qt j) = p (φ ((κ ∘ κ') j))) →
      ∃ ℓ : ℝ, ∃ κ''' : ℕ → ℕ, StrictMono κ''' ∧
        ∃ γs : ∀ j, ℝ → (X (φ (κ (κ' (κ'' (κ''' j)))))).data.M,
          (∀ j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (γs j)) ∧
          (∀ j t a, y (φ (κ (κ' (κ'' (κ''' j))))) a (s (φ (κ (κ' (κ'' (κ''' j)))))) (γs j t) =
            y (φ (κ (κ' (κ'' (κ''' j))))) a (s (φ (κ (κ' (κ'' (κ''' j))))))
              (p (φ (κ (κ' (κ'' (κ''' j))))))) ∧
          (∀ j, γs j 0 = p (φ (κ (κ' (κ'' (κ''' j)))))) ∧
          (∀ j, unitCurveLength ((X (φ (κ (κ' (κ'' (κ''' j)))))).data.S.base.metric
              (s (φ (κ (κ' (κ'' (κ''' j))))))) (γs j) ≤ ENNReal.ofReal ℓ) ∧
          CentredLimitPointsConverge C (κ ∘ κ' ∘ (κ'' ∘ κ''')) (fun _ => -1 / 2)
            (fun j => γs j 1) (c.toSpaceTime (γ 1, ⟨-1 / 2, hc⟩))

/-! ## The length comparison -/

omit [FiniteDimensional ℝ E] in
/-- The explicit path length on `(0, 1)` is at most `unitCurveLength` (the integral on
`[0, 1]`). -/
theorem riemannianPathELength_le_unitCurveLength {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : ℝ → M) : riemannianPathELength g γ 0 1 ≤ unitCurveLength g γ := by
  unfold riemannianPathELength unitCurveLength
  exact lintegral_mono_set Ioo_subset_Icc_self

/-- **The source floor at the end of a short fiber curve.** If `fiberFloorGen k X y s p D` holds,
every smooth curve from `p` in the fiber `{y(s, ·) = y(s, p)}` of time-`s` length `< D` on
`[0, 1]` ends at a point with `r_Rm ≥ 1/2` at time `s`: the floor's `subsetPathEDist` is at most
the length of this curve. -/
theorem intrinsicFiberFloorAtGen_curve {k : ℕ} {X : ClosedUnitRicciSource.{u} E}
    {y : Fin k → ℝ → X.data.M → ℝ} {s : ℝ} {p : X.data.M} {D : ℝ}
    (hfl : fiberFloorGen k X y s p D) (γ : ℝ → X.data.M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ) (hlev : ∀ t a, y a s (γ t) = y a s p)
    (h0 : γ 0 = p) (hlen : unitCurveLength (X.data.S.base.metric s) γ < ENNReal.ofReal D) :
    ENNReal.ofReal (1 / 2) ≤ curvatureRadius X.data.S (γ 1) s := by
  obtain ⟨a, -, -, hp, hfloor⟩ := hfl
  have hmem : ∀ t, γ t ∈ splitFiber y s a := fun t j => (hlev t j).trans (hp j)
  refine hfloor (γ 1) (hmem 1) (lt_of_le_of_lt ?_ hlen)
  refine le_trans ?_ (riemannianPathELength_le_unitCurveLength _ γ)
  exact iInf_le_of_le γ (iInf_le_of_le (hγ.of_le (by decide)) (iInf_le_of_le h0
    (iInf_le_of_le rfl (iInf_le_of_le (fun t _ => hmem t) le_rfl))))

/-! ## 7a-4-Gen over the lift -/

/-- **7a-4-Gen over the lift** (port of `centredLimitFiberFloorLimit_of_children`). The lift
gives `ℓ`, `κ₁` and the curves, obtained once; `Dᵢ → ∞` along `φ ∘ κ ∘ κ' ∘ κ₁`, so from some
`N` on `Dᵢ > max ℓ 0`; `κ'' = κ₁ ∘ (· + N)` and the source floor gives the radius. -/
theorem centredLimitFiberFloorLimitGen_of_lift {n : ℕ}
    (hlift : CentredLimitFiberLiftStatementGen.{u} E n) :
    CentredLimitFiberFloorLimitStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    κ' hκ' yfun hT c hc hint hcd q hx q' hq'
  obtain ⟨ℓ, κ₁, hκ₁, γ, hγs, hγf, hγ0, hγl, hγc⟩ :=
    hlift hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
      κ' hκ' yfun hT c hc hint hcd q hx q' hq'
  have hσ : StrictMono (fun j => φ (κ (κ' (κ₁ j)))) :=
    hlim.1.comp (hκ.comp (hκ'.comp hκ₁))
  obtain ⟨N, hN⟩ := exists_forall_ge_lt_of_tendsto_comp h.radius_tendsto hσ (max ℓ 0)
  have hshift : StrictMono (fun j : ℕ => j + N) := fun a b hab => Nat.add_lt_add_right hab N
  refine ⟨κ₁ ∘ (fun j => j + N), hκ₁.comp hshift, fun j => γ (j + N) 1, fun j => ?_,
    hγc.comp hshift⟩
  have hDpos : 0 < D (φ (κ (κ' (κ₁ (j + N))))) := lt_of_le_of_lt (le_max_right _ _) (hN j)
  have hlen : unitCurveLength ((X (φ (κ (κ' (κ₁ (j + N)))))).data.S.base.metric
      (s (φ (κ (κ' (κ₁ (j + N))))))) (γ (j + N)) <
      ENNReal.ofReal (D (φ (κ (κ' (κ₁ (j + N)))))) :=
    lt_of_le_of_lt (hγl (j + N)) ((ENNReal.ofReal_lt_ofReal_iff hDpos).2
      (lt_of_le_of_lt (le_max_left _ _) (hN j)))
  exact intrinsicFiberFloorAtGen_curve (h.floor _) (γ (j + N)) (hγs (j + N)) (hγf (j + N))
    (hγ0 (j + N)) hlen

/-! ## The lift over (c-i) and (c-ii) -/

/-- **7a-4(i)-Gen over (c-i) and (c-ii)** (port of `centredLimitFiberLift_of_children`). The
proved slice child gives `Lc₀`, the reach and a coordinate limit `Ψ(·, -1/2)`, obtained once;
the tie pins it to `u = y∞ ∘ c(·, -1/2)`, which (a2) makes submersive; the generic path child
joins `q` to `q'` in `{u = 0}`; (c-i) captures the centres and (c-ii) lifts the path. -/
theorem centredLimitFiberLiftGen_of_children {n : ℕ}
    (hcap : CentredLimitCentreCaptureStatementGen.{u} E n)
    (hcore : CentredLimitFiberLiftCoreStatementGen.{u} E n) :
    CentredLimitFiberLiftStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    κ' hκ' yfun hT c hc hint hcd q hx q' hq'
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  obtain ⟨Ψ, -, -, -, -, ⟨Lc₀, hreach, κ'', hκ'', hL₀⟩, -⟩ :=
    centredLimitTieSpaceTimeSliceGen hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀
      hq₀ hc₀d hc₀t hconv κ' hκ' c hc hint hcd
  let u : Fin (n - 2) → c.Carrier → ℝ := fun a q'' => yfun a (c.toSpaceTime (q'', ⟨-1 / 2, hc⟩))
  have hΨu : (fun a q'' => Ψ a q'' (-1 / 2)) = u := funext fun a => funext fun q'' => by
    have hpt : CentredLimitPointTieGen C (κ ∘ κ')
        (fun a => yfun a (c.toSpaceTime (q'', ⟨-1 / 2, hc⟩)))
        (c.toSpaceTime (q'', ⟨-1 / 2, hc⟩)) :=
      fun xs hxs a => (hT c hc hint hcd).2 q'' xs hxs a
    exact (congrFun (hpt.eq_of_coordinateLimit hκ'' Lc₀ q'' (hreach q'') hL₀) a).symm
  have hLu : Lc₀.CoordinateLimit (centredPoleCoordsGen B y s p) ((κ ∘ κ') ∘ κ'') u := by
    rw [← hΨu]
    exact hL₀
  obtain ⟨horth, -⟩ := centredLimitTieIdentitiesGen hdim hn A X y s p B δ D h Y hent φ R C hlim
    κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' yfun hT c hc hint hcd
  have hsub : ∀ x, ScalarFamilySubmersiveAt (𝓡 c.dim) u x := fun x =>
    scalarFamilySubmersiveAt_of_orthonormal (c.metric (-1 / 2)) u x fun a b => horth a b x
  obtain ⟨γ, hγs, hγ0, hγ1, hγz⟩ :=
    regularLevelSmoothPath c.dim (n - 2) c.Carrier u (hT c hc hint hcd).1 (fun x _ => hsub x)
      q q' hq'
  obtain ⟨qt, hqt, hcapt⟩ := hcap hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' c hc hint hcd q hx Lc₀ (hreach q)
  obtain ⟨ℓ, κ''', hκ''', γs, h1, h2, h3, h4, h5⟩ := hcore hdim hn A X y s p B δ D h Y hent φ R
    C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' c hc hint hcd Lc₀ hreach κ'' hκ'' u hLu γ hγs
    hγz (fun t => hsub (γ t)) qt (by rw [hγ0]; exact hqt) hcapt
  refine ⟨ℓ, κ'' ∘ κ''', hκ''.comp hκ''', γs, h1, h2, h3, h4, ?_⟩
  rw [← hγ1]
  exact h5

/-! ## (c-i), the centre capture, proved -/

/-- **7a-4(c-i)-Gen, proved** (port of `centredLimitCentreCapture`,
`CentredLimitCentreCaptureProof.lean:210`). The centres converge within `C` to `x∞` along
`κ ∘ κ'`; the floor at the limit point (Theorem 9.31(c)) makes the chart images of `q` and the
centres close in the row distance; the slice charts then capture the centres. -/
theorem centredLimitCentreCaptureGen {n : ℕ} : CentredLimitCentreCaptureStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    κ' hκ' c hc hint hcd q hx Lc₀ hreach
  have htol := h.pastLimitRow_tolerance_tendsto Y hent
  have hκκ : StrictMono (κ ∘ κ') := hκ.comp hκ'
  have hreg : c.toSpaceTime (q, ⟨-1 / 2, hc⟩) ∈ R.flow.regularPart :=
    ⟨c, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hint), ⟨(q, ⟨-1 / 2, hc⟩), rfl⟩⟩
  have hpc : LimitRowAlongPointsConverge C (κ ∘ κ') (fun _ => -(1 / 2))
      (fun j => p (φ ((κ ∘ κ') j))) (c.toSpaceTime (q, ⟨-1 / 2, hc⟩)) := by
    rw [hx]
    obtain ⟨xs, hxs, hcw⟩ := hconv
    refine ⟨fun k => xs (κ' k), fun k => ⟨(hxs (κ' k)).1.trans (by norm_num), (hxs (κ' k)).2⟩,
      ?_⟩
    exact MetricFlow.SmoothConvergence.pointConvergesWithin_reindex_comp hκ' hcw
  obtain ⟨ρ, hρ, hfl⟩ := limitRowConvergentPointFloor (E := E) Y (h.pastLimitRow Y hent) htol φ
    R C hlim (1 / 2) (by norm_num) (κ ∘ κ') hκκ _ _ hreg (by norm_num) hpc
  obtain ⟨N, hN⟩ := eventually_atTop.1 hfl
  have hσ : StrictMono fun k : ℕ => k + N := fun a b hab => Nat.add_lt_add_right hab N
  have hclose := limitRowFloorPointsClose' (E := E) Y (h.pastLimitRow Y hent) htol φ R C hlim
    (1 / 2) (by norm_num) ρ hρ (κ ∘ κ') hκκ (fun k => k + N) hσ (fun _ => -1 / 2)
    (fun j => Lc₀.chart ((κ ∘ κ') j) q) (fun k => p (φ ((κ ∘ κ') (k + N))))
    (c.toSpaceTime (q, ⟨-1 / 2, hc⟩)) (Eventually.of_forall fun _ => by norm_num)
    (fun k => hN _ (Nat.le_add_left N k)) hreach (hpc.comp' hσ)
  refine Lc₀.exists_tendsto_chart_eq_of_edist (hcd.trans hdim.symm) hκκ.tendsto_atTop q
    (fun j => p (φ ((κ ∘ κ') j))) fun r hr => ?_
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hclose r hr)
  refine eventually_atTop.2 ⟨K + N, fun j hj => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + N := ⟨j - N, by omega⟩
  have e : ((h.pastLimitRow Y hent) (φ ((κ ∘ κ') (k + N)))).T + -1 / 2 =
      ((h.pastLimitRow Y hent) (φ ((κ ∘ κ') (k + N)))).T - 1 / 2 := by ring
  rw [e]
  exact hK k (by omega)

/-! ## (c-ii), the lift core, proved -/

/-- **An invertible matrix detects the fiber** (`fiberLiftCore_eq_of_coords` for any `k`). If
`∑ⱼ Bₐⱼ (yⱼ(t, x) - yⱼ(t, p)) = 0` for all `a` and `det B ≠ 0`, then `yⱼ(t, x) = yⱼ(t, p)`. -/
theorem fiberLiftCoreGen_eq_of_coords {M : Type*} {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (hB : B.det ≠ 0) (y : Fin k → ℝ → M → ℝ) (t : ℝ) (p x : M)
    (h0 : ∀ a, ∑ j, B a j * (y j t x - y j t p) = 0) (j : Fin k) : y j t x = y j t p := by
  have hv := Matrix.eq_zero_of_mulVec_eq_zero hB
    (v := fun j => y j t x - y j t p) (funext fun a => by
      simpa [Matrix.mulVec, dotProduct] using h0 a)
  have := congrFun hv j
  simp only [Pi.zero_apply] at this
  linarith

/-- **7a-4(c-ii)-Gen, proved** (port of `centredLimitFiberLiftCore_of_children`,
`CentredLimitFiberLiftCoreChildren.lean:367`, with the generic `chartwiseFiberPathLift` and
`sliceConvergenceCurveLengthBound`). The pulled-back coordinates `Fⱼ` converge to `Ψ₀`; the
generic lift gives curves `σⱼ` in `{Fⱼ = 0}` from the captured points, in one compact with one
speed bound; their chart images lie in the row fibers (`det Bᵢ ≠ 0`), start at `pᵢ`, have
bounded length and converge within `C` to `c(γ 1, -1/2)`. -/
theorem centredLimitFiberLiftCoreGen {n : ℕ} : CentredLimitFiberLiftCoreStatementGen.{u} E n := by
  intro _ hdim hn A X y s p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    κ' hκ' c hc hint hcd Lc₀ hreach κ'' hκ'' Ψ₀ hL γ hγ hγz hγs qt hqt hcapt
  set ψ : ℕ → ℕ := (κ ∘ κ') ∘ κ'' with hψdef
  have hψ : StrictMono ψ := (hκ.comp hκ').comp hκ''
  have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
  have hT : ∀ i, (h.pastLimitRow Y hent i).T + -1 / 2 = s i := fun i => by
    change s i + 1 / 2 + -1 / 2 = _
    ring
  have hyz : ∀ i j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y i j (s i)) := by
    intro i j
    have hmem : s i ∈ Icc (splittingStart (s i) (δ i) 1) (s i + 1) :=
      ⟨by linarith [h.pastStartAdd i], by linarith⟩
    exact (h.smooth i j).comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      fun x => ⟨hmem, mem_univ _⟩
  have hG : ∀ i a, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : (X i).data.M =>
      centredPoleCoordsGen B y s p i a ((h.pastLimitRow Y hent i).T + -1 / 2) x) := by
    intro i a
    rw [hT i]
    simp only [centredPoleCoordsGen, splittingLinearAction, poleShiftedCoordinates]
    exact contMDiff_finsetSum fun j _ => contMDiff_const.mul ((hyz i j).sub contMDiff_const)
  let F : ℕ → Fin (n - 2) → c.Carrier → ℝ := fun j a x =>
    centredPoleCoordsGen B y s p (φ (ψ j)) a
      ((h.pastLimitRow Y hent (φ (ψ j))).T + -1 / 2) (Lc₀.chart (ψ j) x)
  have hFsm : ∀ j a, ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, ℝ) ∞ (F j a) (Lc₀.domain (ψ j)) :=
    fun j a => (hG (φ (ψ j)) a).comp_contMDiffOn (Lc₀.chart_smooth (ψ j))
  have hcap' := hκ''.tendsto_atTop.eventually hcapt
  have hq0 : ∀ᶠ j in atTop, ∀ a, F j a (qt (κ'' j)) = 0 := by
    filter_upwards [hcap'] with j hj a
    have he : Lc₀.chart (ψ j) (qt (κ'' j)) = p (φ (ψ j)) := hj.2
    simp only [F, he, hT, centredPoleCoordsGen, splittingLinearAction, poleShiftedCoordinates,
      sub_self, mul_zero, Finset.sum_const_zero]
  obtain ⟨K, hK, V, σ, hσ1, hσev⟩ := chartwiseFiberPathLift c.dim (n - 2) c.Carrier
    (c.metric (-1 / 2)) (fun j => Lc₀.domain (ψ j)) (fun j => Lc₀.domain_open _)
    (fun K hK => hψt.eventually (Lc₀.exhausts K hK)) F hFsm Ψ₀ hL.1
    (fun a c' hc' => hL.2 a c' hc') γ hγ hγz hγs (fun j => qt (κ'' j))
    (hqt.comp hκ''.tendsto_atTop) hq0
  obtain ⟨ℓ, hℓ⟩ := sliceConvergenceCurveLengthBound Y (h.pastLimitRow Y hent) φ (-1 / 2) c.dim
    c.Carrier (c.metric (-1 / 2)) Lc₀ ψ hψt K hK V
  have hexh := hψt.eventually (Lc₀.exhausts K hK)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hσev.and (hℓ.and (hcap'.and hexh)))
  refine ⟨ℓ, fun j => j + N₀, fun a b hab => by simpa using hab,
    fun j => Lc₀.chart (ψ (j + N₀)) ∘ σ (j + N₀), fun j => ?_, fun j t a => ?_, fun j => ?_,
    fun j => ?_, ?_⟩
  · obtain ⟨⟨hsm, hK', -⟩, -, -, hKd⟩ := hN₀ (j + N₀) (Nat.le_add_left _ _)
    exact (Lc₀.chart_smooth (ψ (j + N₀))).comp_contMDiff hsm fun t => hKd (hK' t)
  · obtain ⟨⟨-, -, hF, -⟩, -⟩ := hN₀ (j + N₀) (Nat.le_add_left _ _)
    have h0 : ∀ b, ∑ i, B (φ (ψ (j + N₀))) b i *
        (y (φ (ψ (j + N₀))) i (s (φ (ψ (j + N₀))))
          (Lc₀.chart (ψ (j + N₀)) (σ (j + N₀) t)) -
          y (φ (ψ (j + N₀))) i (s (φ (ψ (j + N₀)))) (p (φ (ψ (j + N₀))))) = 0 := by
      intro b
      have := hF t b
      simp only [F, hT, centredPoleCoordsGen, splittingLinearAction, poleShiftedCoordinates]
        at this
      exact this
    exact fiberLiftCoreGen_eq_of_coords _ (h.det_ne _) _ _ _ _ h0 a
  · obtain ⟨⟨-, -, -, h0, -⟩, -, hcap, -⟩ := hN₀ (j + N₀) (Nat.le_add_left _ _)
    change Lc₀.chart (ψ (j + N₀)) (σ (j + N₀) 0) = _
    rw [h0]
    exact hcap.2
  · obtain ⟨⟨hsm, hK', -, -, hV⟩, hl, -⟩ := hN₀ (j + N₀) (Nat.le_add_left _ _)
    have := hl (σ (j + N₀)) hsm hK' hV
    rw [hT] at this
    exact this
  · have hν : StrictMono (κ'' ∘ fun j => j + N₀) :=
      hκ''.comp fun a b hab => by simpa using hab
    have h1 := centredLimitPointsConverge_comp_sliceId (hreach (γ 1)) hν
    exact centredLimitPointsConverge_chart_of_tendsto (by norm_num : (-1 / 2 : ℝ) < 0) Lc₀
      ((hκ.comp hκ').comp hν).tendsto_atTop (hσ1.comp (tendsto_add_atTop_nat N₀)) h1

/-! ## 7a-4-Gen, proved -/

/-- **7a-4-Gen over (c-i) and (c-ii)** (the closer over the Gen child Props). -/
theorem centredLimitFiberFloorLimitGen_of_children {n : ℕ}
    (hcap : CentredLimitCentreCaptureStatementGen.{u} E n)
    (hcore : CentredLimitFiberLiftCoreStatementGen.{u} E n) :
    CentredLimitFiberFloorLimitStatementGen.{u} E n :=
  centredLimitFiberFloorLimitGen_of_lift (centredLimitFiberLiftGen_of_children hcap hcore)

/-- **Child 7a-4 in dimension `n`, with no open children.** -/
theorem centredLimitFiberFloorLimitGen {n : ℕ} :
    CentredLimitFiberFloorLimitStatementGen.{u} E n :=
  centredLimitFiberFloorLimitGen_of_children centredLimitCentreCaptureGen
    centredLimitFiberLiftCoreGen

end RicciFlow.Bamler.Structure
