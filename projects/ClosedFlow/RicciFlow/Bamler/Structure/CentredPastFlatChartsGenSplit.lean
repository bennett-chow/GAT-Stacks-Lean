/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredFlatCoreChartsGenSplit
import RicciFlow.Bamler.Structure.CentredPastFlatDevelopingChartsProof
import RicciFlow.Bamler.Structure.CentredGenSubseq

/-! # The past flat charts in dimension `n`, split at the `n = 4` proof DAG

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7101–7150). Target: `CentredPastFlatChartsStatementGen E n` (child A of
`CentredFlatCoreChartsGenSplit.lean`, job J35), at the source floor `fiberFloorGen (n - 2)`.
It is closed here (`centredPastFlatChartsGen_of_children`) over five dimension-`n` children,
each the port of one node of the `n = 4` route.

## The `n = 4` proof DAG (HEAD of 2026-12-09)

* A `CentredPastFlatChartsStatement` = `centredPastFlatCharts_of_children` A1 A2
  (`CentredFlatCoreKidsProof.lean:279`, 10 lines).
* A1 `CentredPastFlatLimitChartsStatement` = `centredPastFlatLimitCharts_of_children` A1a A1b
  (`CentredPastFlatLimitChartsProof.lean:238`, 13 lines, plus the shrinking lemma
  `CentredDevelopingCharts.exists_centredChartsRegular`, `:83`, 45 lines).
  * A1a `CentredPastFlatDevelopingChartsStatement` = `centredPastFlatDevelopingCharts_of_children`
    (`CentredPastFlatDevelopingChartsProof.lean:185`, 40 lines) over
    - A1a-1 `CentredPastCurvatureDecayStatement` (`:96`): **OPEN at `n = 4`**. Its tree
      (`centredPastCurvatureDecay_of_children`, `CentredPastCurvatureDecayProof.lean`, over
      the adapter children of `CentredSplitStaticEntropyLimitCurrentLeavesV2/V3.lean`) is
      closed except for `CentredLimitFlatProductComponentStatement` (`hprod`, 7b,
      `CentredLimitFlatComponentChildren.lean:378`): by `Prop171FourFrontierV13.lean` the whole
      `n = 4` A1 rests on `hprod` alone (7a and the other adapter leaves are proved:
      `centredLimitCentreSubconverge`, `centredLimitCentreChart`, `centredLimitBaseChangeRicci`,
      `limitRowImageWorldlineClose`, `centredLimitBallCapture`, `centredBaseKernelFloor`).
    - A1a-2 `NearlyFlatExpChartsStatement` (`:143`): PROVED, `nearlyFlatExpCharts`
      (`NearlyFlatExpChartsProof.lean:686`, file 704 lines).
    - A1a-3 `PastWindowOfSliceStatement` (`:171`): PROVED, `pastWindowOfSlice`
      (`PastWindowOfSliceProof.lean:291`, file 376 lines).
  * A1b `CentredPastFlatChartsInjectiveStatement` = `centredPastFlatChartsInjective_of_injOn`
    (`CentredPastFlatChartsInjectiveProof.lean:190`, file 200 lines) over
    `CentredPastFlatChartsInjOnStatement`, proved by `centredPastFlatChartsInjOn_of_children'`
    (`CentredPastFlatChartsInjOnChildren.lean`, 357 lines) from A1a-1 (through
    `pastSliceBallCurvatureDecay_of_centredPastCurvatureDecay`) and four proved generic pieces
    (`pastSliceEntropyShift`, `sliceExpInjectivityOfEntropy`, `flatWindowSliceCoefficients`,
    `pullbackCoincidenceRigidity'`). So A1b is proved at `n = 4` over A1a-1.
* A2 `CentredPastLinearCoordinatesStatement` = `centredPastLinearCoordinates_of_children`
  (`CentredFlatCoreA2C1Proof.lean:442`, file 489 lines) over jet bounds, Hessian decay, Gram
  and pole value; assembled in `CentredFlatCoreClosed.lean:96–116` from the splitting-`L²`
  rows (`CentredFlatCoreSplittingL2.lean`, 809 lines), the pole value using A1. So A2 is
  proved at `n = 4` over A1 and the `L²` leaves of `CentredFlatCoreClosed.lean`.

## The dimension-`n` children (this file)

1. `CentredPastCurvatureDecayStatementGen` (port of A1a-1; open at `n = 4`);
2. `NearlyFlatExpChartsStatementGen` (port of A1a-2, proved at `n = 4`);
3. `PastWindowOfSliceStatementGen` (port of A1a-3, proved at `n = 4`);
4. `CentredPastFlatChartsInjectiveStatementGen` (port of A1b);
5. `CentredPastLinearCoordinatesStatementGen` (port of A2).

The `n = 4` assemblies A ⇐ A1, A2; A1 ⇐ A1a, A1b; A1a ⇐ A1a-1..3, and the shrinking lemma are
ported here with `Fin n` (they never use the dimension). `BallCurvatureDecay` is
dimension-free and reused unchanged.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Centred developing charts from `ℝⁿ`: the clauses of `CentredChartsRegularGen` without
injectivity and open image. The dimension-four form is `CentredDevelopingCharts`. -/
def CentredDevelopingChartsGen (X : ℕ → ClosedUnitRicciSource.{u} E) (n : ℕ)
    (p : ∀ i, (X i).data.M) (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M) : Prop :=
  (∀ i, IsOpen (U i) ∧ (0 : EuclideanSpace ℝ (Fin n)) ∈ U i ∧ χ i 0 = p i) ∧
  (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → ∀ᶠ i in atTop, K ⊆ U i) ∧
  (∀ i, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ (χ i) (U i))

/-- **Shrinking developing charts to centred charts** (dimension `n`; the proof of
`CentredDevelopingCharts.exists_centredChartsRegular` with `Fin n`). If developing charts are
eventually injective with open image on every ball `B(0, R)`, then after dropping finitely many
rows the balls `B(0, Rᵢ + 1)`, `Rᵢ → ∞`, are domains of centred charts. -/
theorem CentredDevelopingChartsGen.exists_centredChartsRegularGen
    {X : ℕ → ClosedUnitRicciSource.{u} E} {n : ℕ} {p : ∀ i, (X i).data.M}
    {U : ℕ → Set (EuclideanSpace ℝ (Fin n))}
    {χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M}
    (hdev : CentredDevelopingChartsGen X n p U χ)
    (hinj : ∀ R : ℝ, ∀ᶠ i in atTop,
      InjOn (χ i) (Metric.ball 0 R) ∧ IsOpen (χ i '' Metric.ball 0 R)) :
    ∃ M : ℕ, ∃ U' : ℕ → Set (EuclideanSpace ℝ (Fin n)),
      CentredChartsRegularGen (fun i => X (i + M)) n (fun i => p (i + M)) U'
        (fun i => χ (i + M)) := by
  classical
  let Q : ℕ → ℕ → Prop := fun i m =>
    Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((m : ℝ) + 1) ⊆ U i ∧
      InjOn (χ i) (Metric.ball 0 ((m : ℝ) + 1)) ∧ IsOpen (χ i '' Metric.ball 0 ((m : ℝ) + 1))
  have hQ : ∀ m : ℕ, ∀ᶠ i in atTop, Q i m := by
    intro m
    filter_upwards [hdev.2.1 _ (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n))
      ((m : ℝ) + 1)), hinj ((m : ℝ) + 1)] with i hi hi'
    exact ⟨Metric.ball_subset_closedBall.trans hi, hi'⟩
  obtain ⟨M, hM⟩ := (hQ 0).exists_forall_of_atTop
  let r : ℕ → ℕ := fun i => Nat.findGreatest (Q (i + M)) i
  have hr : ∀ i, Q (i + M) (r i) := fun i => Nat.findGreatest_spec (Nat.zero_le i)
    (hM (i + M) (Nat.le_add_left M i))
  refine ⟨M, fun i => Metric.ball 0 ((r i : ℝ) + 1), ⟨fun i => ⟨Metric.isOpen_ball,
    Metric.mem_ball_self (by positivity), (hdev.1 (i + M)).2.2⟩, ?_, fun i =>
    ⟨(hdev.2.2 (i + M)).mono (hr i).1, (hr i).2.1, (hr i).2.2⟩⟩⟩
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  obtain ⟨m, hm⟩ := exists_nat_ge R
  have hev : ∀ᶠ i in atTop, Q (i + M) m :=
    (tendsto_add_atTop_nat M).eventually (hQ m)
  filter_upwards [hev, eventually_ge_atTop m] with i hi hmi
  have hle : m ≤ r i := Nat.le_findGreatest hmi hi
  refine hR.trans (Metric.ball_subset_ball ?_)
  have : (m : ℝ) ≤ r i := by exact_mod_cast hle
  linarith

/-! ## The children -/

/-- **Child 1 (Gen): past curvature decay** (`Lem_improve_rrm_10`, TeX lines 7101–7144; port
of `CentredPastCurvatureDecayStatement`, **open at `n = 4`**, where it rests on
`CentredLimitFlatProductComponentStatement` alone). Same premises as
`CentredPastFlatChartsStatementGen`. Along a subsequence, for every `R`, `m` and `ε > 0`,
eventually `|∇^m Rm| ≤ ε` on the time-`(sᵢ - 1/8)` ball `B(pᵢ, R)` at every time of the past
window `[sᵢ - 1/8, sᵢ - 1/16]`.

*Source step.* Lines 7102–7106 (`𝔽`-convergence, smooth on `ℛ`), 7111–7119 (the Claim
`r_Rm(pᵢ, sᵢ) ≥ 1`, regular limit `x∞` of the centres), 7128–7135 (coordinates converge on
`ℛ`; `Thm_limit_from_strong_splitting`, `Prop_eps_reg_codim_2` with `WA(2)` and
`Thm_limit_from_static` split off `ℝ^{n-2}` with `Rm ≡ 0` on the past part), 7137–7144
(the floor `Dᵢ → ∞` makes the `2`-dimensional fiber through `x∞` complete and flat, so the
component of `ℛ_{(s∞ - 1/4, s∞)}` through `x∞` is the constant flow on a complete flat
`ℝⁿ/Γ`).

*Why true.* (Units `r = 1`.) The component through `x∞` has compact closed balls inside `ℛ`
and the convergence is smooth there; a path of length `< R` from `pᵢ` cannot leave the image of
the limit ball of radius `R + 1` (open–closed argument), so the row balls `B(pᵢ, R)` lie
eventually in that image over the whole window `[-1/8, -1/16] ⊂ (-1/4, 0)`, where `∇^m Rm → 0`
since the limit is flat. Nothing in the argument uses `n = 4` beyond the fiber being
`2`-dimensional, which holds for every `n` (`k = n - 2`).

*Edge cases (paper check).* `n = 2` (`k = 0`): no coordinates; the fiber is the whole slice and
the floor gives `r_Rm ≥ 1/2` on intrinsic `D`-balls, `D → ∞`; the static limit is Ricci flat,
hence flat (dimension `2`), and complete, so `|∇^m Rm| → 0` on balls of fixed radius. `n = 3`
(`k = 1`): the fiber `{y = a}` is a surface, the past limit is `ℝ × Σ²` with `Σ` complete flat.

*Size.* At `n = 4` the tree under `centredPastCurvatureDecay_of_children` is several thousand
lines (adapter children 2–9, `hprod` open); split further before porting. -/
def CentredPastCurvatureDecayStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ),
  CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      BallCurvatureDecay (fun i => X (φ i)) (fun i => s (φ i) - 1 / 8)
        (fun i => p (φ i)) (fun i => Icc (s (φ i) - 1 / 8) (s (φ i) - 1 / 16))

/-- **Child 2 (Gen): exponential charts of nearly flat slices** (generic Riemannian geometry;
port of `NearlyFlatExpChartsStatement`, proved at `n = 4` by `nearlyFlatExpCharts`). If
`|∇^m Rm|_{g(Tᵢ)} → 0` on the balls `B(pᵢ, R)` for every `R` and `m`, there are smooth maps
`χᵢ : ℝⁿ → Mᵢ` with `χᵢ 0 = pᵢ` and `d(pᵢ, χᵢ x) ≤ ‖x‖` in which the time-`Tᵢ` metrics
converge smoothly to the Euclidean metric on compact sets.

*Why true.* `Mᵢ` is closed, so `exp_{pᵢ}` is defined and smooth on `T_{pᵢ}Mᵢ`; take
`χᵢ = exp_{pᵢ} ∘ ιᵢ` with `ιᵢ : ℝⁿ → (T_{pᵢ}Mᵢ, g(Tᵢ))` a linear isometry (`finrank E = n`).
The radial geodesic gives `d(pᵢ, χᵢ x) ≤ ‖x‖`. In normal coordinates the metric and its
derivatives on `B̄(0, R)` are smooth functions of Jacobi-field data along radial geodesics,
solving linear ODEs with coefficients `∇^m Rm`; these tend to `0` uniformly, so the solutions
converge smoothly to the flat ones. No injectivity radius bound is used.

*Edge cases (paper check).* `n = 2`, `n = 3`: the same argument; the Jacobi equation is
dimension-free. (Any `n`, including `n ≤ 1`, where `Rm ≡ 0`.)

*Size.* Port of `NearlyFlatExpChartsProof.lean` (704 lines), mostly `Fin 4 ↦ Fin n`. -/
def NearlyFlatExpChartsStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ) (p : ∀ i, (X i).data.M),
  BallCurvatureDecay X T p (fun i => {T i}) →
    ∃ χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M,
      (∀ i, χ i 0 = p i) ∧
      (∀ i, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ (χ i)) ∧
      (∀ i x, riemannianEDistOf ((X i).data.S.base.metric (T i)) (p i) (χ i x) ≤
        ENNReal.ofReal ‖x‖) ∧
      FlatSliceConvergesGen X n T χ

/-- **Child 3 (Gen): from the slice to the past window** (generic Ricci flow; Hamilton,
Amer. J. Math. 117 (1995), Lemma 2.4, on a closed window; port of `PastWindowOfSliceStatement`,
proved at `n = 4` by `pastWindowOfSlice`). If the flows are regular on `[Tᵢ - 1, Tᵢ + 1]`, the
smooth maps `χᵢ : ℝⁿ → Mᵢ` carry metrics converging smoothly to the Euclidean metric at the
slice `Tᵢ - 1/8`, and `|∇^m Rm| → 0` at the chart images of every compact set over the window
`[Tᵢ - 1/8, Tᵢ - 1/16]`, then `FlatWindowConvergesGen` holds on that window.

*Why true.* The slice convergence makes `dχᵢ` injective and the coefficients uniformly elliptic
on compacta; with the curvature bounds, Hamilton's closed-window estimate bounds every
derivative of the coefficients on `[-1/8, -1/16] × K × B̄ × B̄`. By
`∂_σ h = -2 Ric(dχ ·, dχ ·)` and `|Ric| ≤ C(n) |Rm| → 0`, `h → ⟨·,·⟩` uniformly on the window;
interpolation on the convex box gives every derivative. Injectivity of `χᵢ` is never used.

*Edge cases (paper check).* `n = 2`, `n = 3`: same argument (`|Ric| ≤ (n - 1) |Rm|`).

*Size.* Port of `PastWindowOfSliceProof.lean` (376 lines). -/
def PastWindowOfSliceStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (T : ℕ → ℝ)
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  (∀ i, Icc (T i - 1) (T i + 1) ⊆ (X i).domain.regular) →
  (∀ i, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, E) ∞ (χ i)) →
  FlatSliceConvergesGen X n (fun i => T i - 1 / 8) χ →
  (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → ∀ m : ℕ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in atTop, ∀ x ∈ K, ∀ s ∈ Icc (T i - 1 / 8) (T i - 1 / 16),
      curvDerivNorm m ((X i).data.S.base.metric s) (χ i x) ≤ ε) →
  FlatWindowConvergesGen X n T χ (-1 / 8) (-1 / 16)

/-- **Child 4 (Gen): `Γ = 1`, injectivity of the developing charts** (`Lem_improve_rrm_10`,
TeX line 7145, `HKThmNLC`; port of `CentredPastFlatChartsInjectiveStatement`, proved at `n = 4`
over child 1 and four proved generic pieces). Same premises as
`CentredPastFlatChartsStatementGen`. For every subsequence `φ` and every family of centred
developing charts from `ℝⁿ` in which the metrics converge to the Euclidean metric on the past
window, on every ball `B(0, R)` the charts are eventually injective with open image.

*Why true.* Open image: on `B(0, R)` the pulled-back metrics are eventually close to `δ`, so
`dχᵢ` is injective, hence invertible (`finrank E = n`), and `χᵢ` is a local diffeomorphism.
Injectivity: the entropy bound `𝒩 ≥ -A` and `HKThmNLC` give the flat limit component `ℝⁿ/Γ`
positive asymptotic volume ratio, so `Γ` is finite and torsion free, hence trivial (line
7145); so the balls `B(pᵢ, 3R)` are eventually `C²`-close to Euclidean balls through injective
charts `ψᵢ` with `ψᵢ 0 = pᵢ`, and `ψᵢ⁻¹ ∘ χᵢ` intertwines two metrics `C¹`-close to `δ`, fixes
`0`, has differential close to orthogonal and small second derivative, hence is injective on
the convex ball `B(0, R)`.

*Edge cases (paper check).* `n = 2`: `ℝ²/Γ` with positive asymptotic area ratio, `Γ` finite
torsion free, so trivial. `n = 3`: `ℝ³/Γ`, the same.

*Size.* Port of `CentredPastFlatChartsInjectiveProof.lean` (200) and
`CentredPastFlatChartsInjOnChildren.lean` (357) plus Gen forms of the four proved generic
pieces it uses; split further (InjOn over child 1 as at `n = 4`). -/
def CentredPastFlatChartsInjectiveStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ),
  CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D →
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X (φ i)).data.M),
  CentredDevelopingChartsGen (fun i => X (φ i)) n (fun i => p (φ i)) U χ →
  FlatWindowConvergesGen (fun i => X (φ i)) n (fun i => s (φ i)) χ (-1 / 8) (-1 / 16) →
    ∀ R : ℝ, ∀ᶠ i in atTop, InjOn (χ i) (Metric.ball 0 R) ∧ IsOpen (χ i '' Metric.ball 0 R)

/-- **Child 5 (Gen): the past coordinates in given flat charts** (TeX lines 7128–7135; port of
`CentredPastLinearCoordinatesStatement`, proved at `n = 4` by
`centredPastLinearCoordinates_of_children` over the splitting-`L²` leaves). Same premises as
`CentredPastFlatChartsStatementGen`. For every subsequence `φ` and every family of centred
charts from `ℝⁿ` in which the metrics converge to the Euclidean metric on the past window,
along a further subsequence the coordinates `B (y - y(pᵢ, sᵢ))` at time `sᵢ - 1/16` converge
to `z ↦ ⟪u j, z⟫` with `u : Fin (n - 2) → ℝⁿ` orthonormal.

*Why true.* The coordinates solve the heat equation; the strong splitting bounds
(`∫ |⟨∇yₐ, ∇y_b⟩ - δₐ_b| dν ≤ δ`, `∫∫ |∇² y|² dν dt ≤ δ`) and the conjugate heat kernel lower
bound on bounded sets about `pᵢ` give local `L²` bounds in the charts, and interior parabolic
estimates on the converging metrics give `C^m` bounds at time `sᵢ - 1/16`; a further
subsequence converges. The limit has vanishing Hessian and orthonormal gradients, so it is
affine with orthonormal gradients `u`; its value at `0` is `lim (y(pᵢ, sᵢ - 1/16) - y(pᵢ, sᵢ))
= 0`, since on the two-sided regular neighbourhood of `x∞` the limit coordinates are harmonic,
hence constant in time along the static worldline of `x∞`.

*Edge cases (paper check).* `n = 2` (`k = 0`): `u` is the empty family (orthonormal) and the
coordinate clause quantifies over `Fin 0`, so the statement holds with `ψ = id`. `n = 3`
(`k = 1`): one coordinate, `u 0` a unit vector.

*Size.* Port of `CentredFlatCoreA2C1Proof.lean` (A2 part, ~250) and the A2 rows of
`CentredFlatCoreSplittingL2.lean` (~500); the Gen `L²`/`P*` rows exist
(`HLimGenChartImageL2.lean`, `HLimGenChartWindowPStar.lean`). -/
def CentredPastLinearCoordinatesStatementGen (E : Type uE) [NormedAddCommGroup E]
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
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ u : Fin (n - 2) → EuclideanSpace ℝ (Fin n),
      Orthonormal ℝ u ∧
      LinearCoordinatesConvergeGen (fun i => X (φ (ψ i))) n (n - 2)
        (fun i => s (φ (ψ i)) - 1 / 16) (fun i => χ (ψ i))
        (fun i => splittingLinearAction (B (φ (ψ i)))
          (poleShiftedCoordinates (y (φ (ψ i))) (s (φ (ψ i))) (p (φ (ψ i))))) u

/-! ## Intermediate nodes (proved below) -/

/-- **A1a (Gen): the past flat developing charts** (TeX lines 7101–7144). Along a subsequence,
centred smooth charts from `ℝⁿ`, not assumed injective, in which the metrics converge to the
Euclidean metric on the past window. Proved by `centredPastFlatDevelopingChartsGen_of_children`
over children 1–3. -/
def CentredPastFlatDevelopingChartsStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ),
  CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
      (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X (φ i)).data.M),
      CentredDevelopingChartsGen (fun i => X (φ i)) n (fun i => p (φ i)) U χ ∧
      FlatWindowConvergesGen (fun i => X (φ i)) n (fun i => s (φ i)) χ (-1 / 8) (-1 / 16)

/-- **A1 (Gen): the past flat limit charts** (TeX lines 7101–7146). Along a subsequence,
centred charts from `ℝⁿ` in which the metrics converge to the Euclidean metric on the past
window. Proved by `centredPastFlatLimitChartsGen_of_children` over A1a and child 4. -/
def CentredPastFlatLimitChartsStatementGen (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n → WorkingAssumptionStatement.{u} E 2 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ),
  CentredSplitRowsGen n (fiberFloorGen (n - 2)) A X y s p B δ D →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
      (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X (φ i)).data.M),
      CentredChartsRegularGen (fun i => X (φ i)) n (fun i => p (φ i)) U χ ∧
      FlatWindowConvergesGen (fun i => X (φ i)) n (fun i => s (φ i)) χ (-1 / 8) (-1 / 16)

/-! ## The assemblies -/

/-- **A1a (Gen) over children 1–3** (port of `centredPastFlatDevelopingCharts_of_children`).
Child 1 gives the subsequence and the ball decay; its slice at `sᵢ - 1/8` feeds child 2, which
gives exponential charts on `Uᵢ = ℝⁿ`; the bound `d(pᵢ, χᵢ x) ≤ ‖x‖` puts the chart images of
a compact `K ⊆ B̄(0, R)` in the balls `B(pᵢ, R + 1)`, so child 3 gives the window convergence. -/
theorem centredPastFlatDevelopingChartsGen_of_children {n : ℕ}
    (h1 : CentredPastCurvatureDecayStatementGen.{u} E n)
    (h2 : NearlyFlatExpChartsStatementGen.{u} E n)
    (h3 : PastWindowOfSliceStatementGen.{u} E n) :
    CentredPastFlatDevelopingChartsStatementGen.{u} E n := by
  intro hdim hn hWA A X y s p B δ D hrows
  obtain ⟨φ, hφ, hdec⟩ := h1 hdim hn hWA A X y s p B δ D hrows
  have hslice : BallCurvatureDecay (fun i => X (φ i)) (fun i => s (φ i) - 1 / 8)
      (fun i => p (φ i)) (fun i => {s (φ i) - 1 / 8}) := by
    intro R m ε hε
    filter_upwards [hdec R m ε hε] with i hi x hx t ht
    rw [mem_singleton_iff] at ht
    exact hi x hx t (ht ▸ ⟨le_rfl, by linarith⟩)
  obtain ⟨χ, hχ0, hχs, hχd, hχc⟩ := h2 hdim (fun i => X (φ i))
    (fun i => s (φ i) - 1 / 8) (fun i => p (φ i)) hslice
  have hreg1 : ∀ i, Icc (s (φ i) - 1) (s (φ i) + 1) ⊆ (X (φ i)).domain.regular := fun i =>
    (Icc_subset_Icc (splittingStart_le_sub_one (hrows.tol_pos (φ i)) (hrows.tol_le (φ i)))
      (by linarith)).trans (hrows.regular (φ i))
  have hcurv : ∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K → ∀ m : ℕ, ∀ ε : ℝ,
      0 < ε → ∀ᶠ i in atTop, ∀ x ∈ K, ∀ t ∈ Icc (s (φ i) - 1 / 8) (s (φ i) - 1 / 16),
        curvDerivNorm m ((X (φ i)).data.S.base.metric t) (χ i x) ≤ ε := by
    intro K hK m ε hε
    obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    set R := max R0 0 with hR
    filter_upwards [hdec (R + 1) m ε hε] with i hi x hx t ht
    refine hi (χ i x) ((hχd i x).trans_lt ?_) t ht
    have hxR : ‖x‖ ≤ R := by
      have := hR0 hx
      rw [Metric.mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [le_max_right R0 0])).2 (by linarith)
  have hwin := h3 hdim (fun i => X (φ i)) (fun i => s (φ i)) χ hreg1 hχs hχc hcurv
  exact ⟨φ, hφ, fun _ => univ, χ, ⟨fun i => ⟨isOpen_univ, mem_univ _, hχ0 i⟩,
    fun K _ => Eventually.of_forall fun _ => subset_univ K,
    fun i => (hχs i).contMDiffOn⟩, hwin⟩

/-- **A1 (Gen) over A1a and child 4** (port of `centredPastFlatLimitCharts_of_children`). Take
the developing charts of A1a, apply child 4 to them, and shrink with
`CentredDevelopingChartsGen.exists_centredChartsRegularGen`; the window convergence passes to
the tail subsequence `i ↦ i + M`. -/
theorem centredPastFlatLimitChartsGen_of_children {n : ℕ}
    (hA1a : CentredPastFlatDevelopingChartsStatementGen.{u} E n)
    (hA1b : CentredPastFlatChartsInjectiveStatementGen.{u} E n) :
    CentredPastFlatLimitChartsStatementGen.{u} E n := by
  intro hdim hn hWA A X y s p B δ D hrows
  obtain ⟨φ, hφ, U, χ, hdev, hflat⟩ := hA1a hdim hn hWA A X y s p B δ D hrows
  have hinj := hA1b hdim hn hWA A X y s p B δ D hrows φ hφ U χ hdev hflat
  obtain ⟨M, U', hreg⟩ := hdev.exists_centredChartsRegularGen hinj
  have hM : StrictMono fun i : ℕ => i + M := fun a b hab => Nat.add_lt_add_right hab M
  exact ⟨fun i => φ (i + M), hφ.comp hM, U', fun i => χ (i + M), hreg, hflat.subseq hM⟩

/-- **A (Gen) over A1 and child 5** (port of `centredPastFlatCharts_of_children`). Take the
charts of A1 and pass to the further subsequence of child 5. -/
theorem centredPastFlatChartsGen_of_limitCharts {n : ℕ}
    (hA1 : CentredPastFlatLimitChartsStatementGen.{u} E n)
    (hA2 : CentredPastLinearCoordinatesStatementGen.{u} E n) :
    CentredPastFlatChartsStatementGen.{u} E n := by
  intro hdim hn hWA A X y s p B δ D hrows
  obtain ⟨φ, hφ, U, χ, hreg, hflat⟩ := hA1 hdim hn hWA A X y s p B δ D hrows
  obtain ⟨ψ, hψ, u, hu, hlin⟩ := hA2 hdim hn hWA A X y s p B δ D hrows φ hφ U χ hreg hflat
  exact ⟨fun i => φ (ψ i), hφ.comp hψ, fun i => U (ψ i), fun i => χ (ψ i), u, hu,
    hreg.subseq hψ, hflat.subseq hψ, hlin⟩

/-- **`CentredPastFlatChartsStatementGen` over its five children**: past curvature decay
(child 1, open at `n = 4`), nearly flat exponential charts (child 2), the past window from the
slice (child 3), injectivity `Γ = 1` (child 4) and the past linear coordinates (child 5). -/
theorem centredPastFlatChartsGen_of_children {n : ℕ}
    (h1 : CentredPastCurvatureDecayStatementGen.{u} E n)
    (h2 : NearlyFlatExpChartsStatementGen.{u} E n)
    (h3 : PastWindowOfSliceStatementGen.{u} E n)
    (h4 : CentredPastFlatChartsInjectiveStatementGen.{u} E n)
    (h5 : CentredPastLinearCoordinatesStatementGen.{u} E n) :
    CentredPastFlatChartsStatementGen.{u} E n :=
  centredPastFlatChartsGen_of_limitCharts
    (centredPastFlatLimitChartsGen_of_children
      (centredPastFlatDevelopingChartsGen_of_children h1 h2 h3) h4) h5

end RicciFlow.Bamler.Structure
