/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFiberSurvivalChildren

/-! # Child 7a-4, the fiber floor in the limit, over two children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7141
and the first half of line 7142 (assumption (v) of the lemma, `CentredPastRows.fiber`). Units
and pointing as in `CentredLimitFiberSurvivalChildren.lean`: no rescaling of the source rows,
the centre `(pᵢ, zᵢ)` at shifted time `-1/2`.

The frozen `CentredLimitFiberFloorLimitStatement` (child 7a-4) is closed by
`centredLimitFiberFloorLimit_of_children` over two named children, following the split named in
its docstring:

* `CentredLimitFiberLiftStatement` (i), the lifted paths: every point `q'` of the component
  through `x∞` of the chart fiber `{y∞ = 0}` is, along a further subsequence, the within-`C`
  limit of endpoints of smooth row curves from `pᵢ` lying in the regular row fibers
  `{yᵢ(zᵢ, ·) = (z.first, z.second)}`, of time-`zᵢ` length at most one constant `ℓ`;
* `IntrinsicFiberFloorCurveStatement` (ii), the length comparison (one source, no limit): the
  intrinsic fiber floor `IntrinsicFiberFloorAt … p D` applies at the end of every smooth curve
  from `p` in the fiber of ambient length `< D`, since the fiber metric `gFiber` is the pullback
  of the ambient metric, so `riemannianEDistOf gFiber` is at most that length.

Child (ii) is proved here (`intrinsicFiberFloorCurve`), so the parent rests on child (i) alone:
`centredLimitFiberFloorLimit_of_lift`.

The assembly uses `Dᵢ → ∞` (`CentredPastRows.fiber_tendsto`) along the strictly increasing
`φ ∘ κ ∘ κ' ∘ κ''`, discards the first `N` rows (where `Dᵢ ≤ max ℓ 0`) by a shift of `κ''`,
and reads the source floor `CentredPastRows.fiber` at the remaining rows.

No child takes `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, a Nash
transfer, `NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`, fixed-time nullity,
`prop161_frontier`, `cor162_canonical_frontier`, an all-`φ`/all-`Δ` hypothesis, or the sibling
statements 7a-1, 7a-3, 7a-5 or the 7a assembly.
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

/-! ## Vocabulary -/

/-- The length `∫₀¹ |γ'(t)|_g dt` of a curve `γ : ℝ → M` over the unit parameter interval, for a
smooth Riemannian metric `g` (the integrand of `edistOf_iInf`, two-sided derivatives). -/
def unitCurveLength {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M]
    [ChartedSpace HM M] [IsManifold I ∞ M] (g : SmoothRiemannianMetric I M) (γ : ℝ → M) :
    ℝ≥0∞ :=
  ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.sqrt
    (g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1)))

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

/-- **Child 7a-4(i): the lifted paths and their convergence** (Bamler III line 7141; the lift
behind "`Σ⁰∞` is a limit of the fibers `Σᵢ`", lines 7140–7142). With all binders of 7a-4, for
every point `q'` of the component through `q` (the point over `x∞`) of the chart fiber
`{y∞ ∘ c(·, -1/2) = 0}`, there are a length bound `ℓ`, a further subsequence `κ''`, and for each
`n` a smooth curve `γₙ : ℝ → Mᵢ` (`i = φ(κ(κ'(κ''(n))))`) lying entirely in the regular row fiber
`{y₀(zᵢ, ·) = z.first, y₁(zᵢ, ·) = z.second}`, starting at `pᵢ`, of time-`zᵢ` length on `[0, 1]`
at most `ℓ`, whose endpoints `γₙ(1)` converge within `C` to `c(q', -1/2)`.

*Why true (route).* By 7a-2 (`CentredLimitTieIdentitiesStatement`, true for every tied `y∞`)
the chart fiber is a regular level of `y∞ ∘ c(·, -1/2)`, a surface, so its component through
`q` is smoothly path-connected: a smooth path `γ` from `q` to `q'`, of length `ℓ₀` for
`g'_{-1/2}`. The slice convergence of the rows on regular chart slices (Bamler II Theorem 9.31,
`limitRowSliceEngine`) with interior parabolic estimates for the heat solutions
`Bᵢ(yᵢ - yᵢ(pᵢ, zᵢ))` on the regular window (`CentredPastRows.heat`, `smooth`, `regular`,
`Lem_splitting_map_HE_control_beyond`) gives, along a further subsequence, `C¹` convergence of
the pulled-back coordinates near the compact trace of `γ` (`Lem_conv_P_star`); by the tie this
limit is `y∞`. The implicit function theorem lifts `γ` to smooth paths in `Σᵢ` from the point
of `Σᵢ` nearest the pulled-back `x∞`, joined to `pᵢ` in `Σᵢ` by a short arc (`pᵢ → x∞` within
`C`, and `pᵢ ∈ Σᵢ` by `CentredPastRows.fiber`). Their lengths converge to `ℓ₀`, so `ℓ = ℓ₀ + 1`
bounds all but finitely many (dropped by `κ''`); a reparametrization constant near both ends
extends each lift constantly to `ℝ`. The endpoints converge within `C` to `c(q', -1/2)` by
Theorem 9.31 (convergence through the convergence diffeomorphisms). Size: 350–500. Next split:
(a) smooth path-connectedness of the fiber component (7a-2, a regular level); (b) the
`C¹` convergence of the pulled-back coordinates on a compact chart set; (c) the implicit
function lift and the endpoint convergence within `C`.

*Refute verdict (adversarial).* Not vacuous: static flat `ℝ⁴` rows with linear `y`; the fibers
are planes, the lifts are the straight segments. Quantifier order: `ℓ` comes before `κ''` and is
uniform in `n`; it depends on `q'` (through the limit path), which is allowed. Junk values: the
row coordinates are read only at time `zᵢ`, in the regular window carried by the row binder `h`
(`CentredPastRows.regular`); the curve lies in the fiber for all parameters, achievable by the
constant extension; the length is the two-sided derivative of a globally smooth curve on
`[0, 1]`. The convergence read along `κ ∘ κ' ∘ κ''` matches the tie's `κ ∘ κ'`. -/
def CentredLimitFiberLiftStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c₀ : R.flow.RegularChart) (q₀ : c₀.Carrier)
      (hq₀ : (-1 / 2 : ℝ) ∈ c₀.times), c₀.dim = 4 → Ioo (-3 / 2 : ℝ) 0 ⊆ c₀.times →
    CentredLimitPointsConverge C κ (fun _ => -1 / 2) (fun n => p (φ (κ n)))
      (c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩)) →
    ∀ κ' : ℕ → ℕ, StrictMono κ' → ∀ yfun : Fin 2 → R.flow.SpaceTime → ℝ,
    CentredLimitSplitTie C (κ ∘ κ') yfun →
    ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = 4 → ∀ q : c.Carrier,
      c.toSpaceTime (q, ⟨-1 / 2, hc⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
      ∀ q' ∈ connectedComponentIn {q'' | ∀ a, yfun a (c.toSpaceTime (q'', ⟨-1 / 2, hc⟩)) = 0} q,
      ∃ ℓ : ℝ, ∃ κ'' : ℕ → ℕ, StrictMono κ'' ∧
        ∃ γ : ∀ n, ℝ → (X (φ (κ (κ' (κ'' n))))).data.M,
          (∀ n, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (γ n)) ∧
          (∀ n t, y (φ (κ (κ' (κ'' n)))) 0 (z (φ (κ (κ' (κ'' n))))).time (γ n t) =
              (z (φ (κ (κ' (κ'' n))))).first ∧
            y (φ (κ (κ' (κ'' n)))) 1 (z (φ (κ (κ' (κ'' n))))).time (γ n t) =
              (z (φ (κ (κ' (κ'' n))))).second) ∧
          (∀ n, γ n 0 = p (φ (κ (κ' (κ'' n))))) ∧
          (∀ n, unitCurveLength
            ((X (φ (κ (κ' (κ'' n))))).data.S.base.metric (z (φ (κ (κ' (κ'' n))))).time) (γ n) ≤
              ENNReal.ofReal ℓ) ∧
          CentredLimitPointsConverge C (κ ∘ κ' ∘ κ'') (fun _ => -1 / 2) (fun n => γ n 1)
            (c.toSpaceTime (q', ⟨-1 / 2, hc⟩))

/-- **Child 7a-4(ii): the length comparison for the intrinsic fiber floor** (Bamler III line 7142,
assumption (v) of `Lem_improve_rrm_10` in its source form; one source, no limit). If the
intrinsic fiber floor `IntrinsicFiberFloorAt X e y w T₀ L z p D` holds, then every smooth curve
`γ : ℝ → M` lying in the regular fiber `{y₀(z, ·) = z.first, y₁(z, ·) = z.second}` with
`γ(0) = p` and time-`z` length on `[0, 1]` below `D` ends at a point of curvature radius
`≥ 1/2` at time `z`.

*Why true (route).* The corestriction of `γ` to the nested level subtype is smooth for the
submersion-fiber atlas (`contMDiff_submersionFiber_iff`, twice; the model change by `e` is the
identity on points, `ContinuousLinearEquiv.toTransContinuousLinearEquiv`). The fiber metric
`gFiber = regularLevelMetric (regularLevelMetric (g z.time) …) …` is the pullback of `g z.time`
along the inclusions, and `transContinuousLinearEquiv_inner` gives the same inner products, so
the `gFiber`-length of the corestriction equals `unitCurveLength (g z.time) γ`. By
`riemannianEDist_le_pathELength` the intrinsic distance from the fiber point over `p` (the floor's
`q`, which equals the corestriction at `0` since points of a subtype are determined by their
value) to the corestriction at `1` is below `D`, and the floor applies. Proved below,
`intrinsicFiberFloorCurve`.

*Refute verdict (adversarial).* Not vacuous: on flat `ℝ⁴` with linear `y` the fiber is a plane
and the straight segment works. Junk values: if the floor's `D ≤ 0` the hypothesis
`length < ofReal D = 0` is false, so nothing is claimed. The curve is required in the fiber for
all parameters and smooth on `ℝ`, so its restriction to `[0, 1]` is a smooth fiber curve; the
two-sided derivative agrees with the one in `pathELength`. Quantifier order: universal in `γ`,
true because the floor is universal over fiber points at intrinsic distance `< D`. -/
def IntrinsicFiberFloorCurveStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (X : ClosedUnitRicciSource.{u} E) (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : Fin 2 → ℝ → X.data.M → ℝ) (w : ℝ → X.data.M → ℝ≥0∞) (T₀ : ℝ) (L : ℝ≥0∞)
    (z : RegularTimeTwoScalarFiber (n := 2)
      (fun t => (X.data.S.base.metric t).transContinuousLinearEquiv e) (y 0) (y 1) w T₀ L)
    (p : X.data.M) (D : ℝ), IntrinsicFiberFloorAt X e y w T₀ L z p D →
    ∀ γ : ℝ → X.data.M, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ →
    (∀ t, y 0 z.time (γ t) = z.first ∧ y 1 z.time (γ t) = z.second) → γ 0 = p →
    unitCurveLength (X.data.S.base.metric z.time) γ < ENNReal.ofReal D →
    ENNReal.ofReal (1 / 2) ≤ curvatureRadius X.data.S (γ 1) z.time

/-! ## Child (ii): the length comparison -/

/-- **Corestriction to a regular level, with its speed.** A smooth curve lying in a regular
level `{f = s}` corestricts to a smooth curve of the level (submersion-fiber atlas), and its
speed for the induced metric `regularLevelMetric g` is its ambient `g`-speed. -/
theorem regularLevel_corestrict_speed {n : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (s : ℝ)
    (hreg : ∀ x, f x = s → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) (γ : ℝ → M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hγs : ∀ t, f (γ t) = s) :
    let _ := regularLevelChartedSpace hf s hreg
    let _ := regularLevelIsManifold hf s hreg
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
        (fun t => (⟨γ t, hγs t⟩ : {x : M // f x = s})) ∧
      ∀ t, (regularLevelMetric g hf s hreg).inner ⟨γ t, hγs t⟩
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
            (fun t => (⟨γ t, hγs t⟩ : {x : M // f x = s})) t 1)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
            (fun t => (⟨γ t, hγs t⟩ : {x : M // f x = s})) t 1) =
        g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) (mfderiv 𝓘(ℝ, ℝ) I γ t 1) := by
  intro _ _
  have hsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (fun t => (⟨γ t, hγs t⟩ : {x : M // f x = s})) :=
    DifferentialGeometry.Topology.Manifold.contMDiff_submersionFiberCorestrict f s
      (fun x hx => regular_scalar_submersion hf (hreg x hx)) γ hγ hγs
  refine ⟨hsm, fun t => ?_⟩
  have hval := contMDiff_regularLevelInclusion hf s hreg
  have hc := mfderiv_comp t ((hval.mdifferentiable (by simp)) ⟨γ t, hγs t⟩)
    ((hsm.mdifferentiable (by simp)) t)
  have key : mfderiv 𝓘(ℝ, ℝ) I γ t = (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I
      (Subtype.val : {x : M // f x = s} → M) ⟨γ t, hγs t⟩).comp
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (fun t => (⟨γ t, hγs t⟩ : {x : M // f x = s})) t) := hc
  rw [key]
  rfl

omit [FiniteDimensional ℝ E] in
/-- **The speed in the transported model.** For a smooth curve, the inner product of
`g.transContinuousLinearEquiv e` on derivatives in the transported model equals the inner
product of `g` on derivatives in the original model. -/
theorem transContinuousLinearEquiv_inner_mfderiv {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ) (t : ℝ) :
    (g.transContinuousLinearEquiv e).inner (γ t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E).transContinuousLinearEquiv e) γ t 1)
        (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E).transContinuousLinearEquiv e) γ t 1) =
      g.inner (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1) := by
  have hγI : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, E).transContinuousLinearEquiv e) ∞ γ :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_right e).2 hγ
  have hΦ := (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) 𝓘(ℝ, E) M e).symm
    |>.mdifferentiable (by simp) (γ t)
  have hc := mfderiv_comp t hΦ ((hγI.mdifferentiable (by simp)) t)
  have hid := DifferentialGeometry.Manifold.mfderiv_id_transContinuousLinearEquiv
    (I := 𝓘(ℝ, E)) (N := M) e (γ t)
  have key : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t = (mfderiv (𝓘(ℝ, E).transContinuousLinearEquiv e)
      𝓘(ℝ, E) (id : M → M) (γ t)).comp
      (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, E).transContinuousLinearEquiv e) γ t) := hc
  rw [SmoothRiemannianMetric.transContinuousLinearEquiv_inner, key, hid]
  rfl

open Bundle in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- **Child 7a-4(ii), proved.** The corestriction of `γ` to the nested regular level is smooth;
its `gFiber`-speed is its ambient speed (`regularLevel_corestrict_speed` twice and
`transContinuousLinearEquiv_inner_mfderiv`), so by `riemannianEDist_le_pathELength` the
intrinsic distance from the floor's point over `p` to the point over `γ 1` is at most
`unitCurveLength`, which is below `D`. -/
theorem intrinsicFiberFloorCurve : IntrinsicFiberFloorCurveStatement.{u} E := by
  intro X e y w T₀ L z p D hfl γ hγ hlev h0 hlen
  obtain ⟨q, hqp, hfloor⟩ := hfl
  have hγI : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, E).transContinuousLinearEquiv e) ∞ γ :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_right e).2 hγ
  obtain ⟨h₁, hin₁⟩ := regularLevel_corestrict_speed
    ((X.data.S.base.metric z.time).transContinuousLinearEquiv e) z.firstSmooth z.first
    z.firstRegular γ hγI (fun t => (hlev t).1)
  let _ := regularLevelChartedSpace z.firstSmooth z.first z.firstRegular
  let _ := regularLevelIsManifold z.firstSmooth z.first z.firstRegular
  have hhL : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ∞
      (fun x : {x : X.data.M // y 0 z.time x = z.first} => y 1 z.time x.1) :=
    z.secondSmooth.comp
      (contMDiff_regularLevelInclusion z.firstSmooth z.first z.firstRegular)
  let gL := regularLevelMetric ((X.data.S.base.metric z.time).transContinuousLinearEquiv e)
    z.firstSmooth z.first z.firstRegular
  obtain ⟨h₂, hin₂⟩ := regularLevel_corestrict_speed gL hhL z.second z.secondRegular
    (fun t => (⟨γ t, (hlev t).1⟩ : {x : X.data.M // y 0 z.time x = z.first})) h₁
    (fun t => (hlev t).2)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2))
      {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second} :=
    regularLevelChartedSpace hhL z.second z.secondRegular
  let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second} :=
    regularLevelIsManifold hhL z.second z.secondRegular
  let gF : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second} :=
    regularLevelMetric gL hhL z.second z.secondRegular
  let γ₂ : ℝ → {x : {x : X.data.M // y 0 z.time x = z.first} // y 1 z.time x.1 = z.second} :=
    fun t => ⟨⟨γ t, (hlev t).1⟩, (hlev t).2⟩
  have hq : γ₂ 0 = q := Subtype.ext (Subtype.ext (h0.trans hqp.symm))
  refine hfloor ⟨⟨γ 1, (hlev 1).1⟩, (hlev 1).2⟩ (lt_of_le_of_lt ?_ hlen)
  let _ : Bundle.RiemannianBundle (fun x : {x : {x : X.data.M // y 0 z.time x = z.first} //
      y 1 z.time x.1 = z.second} => TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
    ⟨gF.toRiemannianMetric⟩
  change Manifold.riemannianEDist 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) q (γ₂ 1) ≤ _
  refine (Manifold.riemannianEDist_le_pathELength (γ := γ₂)
    (h₂.contMDiffOn.of_le (by decide)) hq rfl zero_le_one).trans (le_of_eq ?_)
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc, unitCurveLength]
  refine lintegral_congr fun t => ?_
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  congr 2
  exact (hin₂ t).trans ((hin₁ t).trans
    (transContinuousLinearEquiv_inner_mfderiv _ e γ hγ t))

/-! ## The assembly -/

/-- A sequence tending to `+∞` along a strictly increasing reindexing eventually exceeds any
real bound strictly, at every index from some `N` on. -/
theorem exists_forall_ge_lt_of_tendsto_comp {D : ℕ → ℝ} (hD : Tendsto D atTop atTop)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) (b : ℝ) : ∃ N : ℕ, ∀ n, b < D (σ (n + N)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hD.comp hσ.tendsto_atTop).eventually_gt_atTop b)
  exact ⟨N, fun n => hN (n + N) (Nat.le_add_left N n)⟩

/-- **Child 7a-4 (`CentredLimitFiberFloorLimitStatement`) over its two children.** The lift
(i) gives `ℓ`, `κ₁`, the curves and the endpoint convergence, obtained once. Since
`Dᵢ → ∞` along the strictly increasing `φ ∘ κ ∘ κ' ∘ κ₁`, from some `N` on `Dᵢ > max ℓ 0`; the
subsequence `κ'' = κ₁ ∘ (· + N)` keeps the convergence (`CentredLimitPointsConverge.comp`), and
the length comparison (ii) at the source floor `CentredPastRows.fiber` gives the radius. -/
theorem centredLimitFiberFloorLimit_of_children
    (hlift : CentredLimitFiberLiftStatement.{u} E)
    (hcurve : IntrinsicFiberFloorCurveStatement.{u} E) :
    CentredLimitFiberFloorLimitStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    κ' hκ' yfun hT c hc hint hcd q hx q' hq'
  obtain ⟨ℓ, κ₁, hκ₁, γ, hγs, hγf, hγ0, hγl, hγc⟩ :=
    hlift hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
      κ' hκ' yfun hT c hc hint hcd q hx q' hq'
  have hσ : StrictMono (fun n => φ (κ (κ' (κ₁ n)))) :=
    hlim.1.comp (hκ.comp (hκ'.comp hκ₁))
  obtain ⟨N, hN⟩ := exists_forall_ge_lt_of_tendsto_comp h.fiber_tendsto hσ (max ℓ 0)
  have hshift : StrictMono (fun n : ℕ => n + N) := fun a b hab => Nat.add_lt_add_right hab N
  refine ⟨κ₁ ∘ (fun n => n + N), hκ₁.comp hshift, fun n => γ (n + N) 1, fun n => ?_,
    hγc.comp hshift⟩
  have hDpos : 0 < D (φ (κ (κ' (κ₁ (n + N))))) := lt_of_le_of_lt (le_max_right _ _) (hN n)
  have hlen : unitCurveLength ((X (φ (κ (κ' (κ₁ (n + N)))))).data.S.base.metric
      (z (φ (κ (κ' (κ₁ (n + N)))))).time) (γ (n + N)) <
      ENNReal.ofReal (D (φ (κ (κ' (κ₁ (n + N)))))) :=
    lt_of_le_of_lt (hγl (n + N)) ((ENNReal.ofReal_lt_ofReal_iff hDpos).2
      (lt_of_le_of_lt (le_max_left _ _) (hN n)))
  exact hcurve _ _ _ _ _ _ _ _ _ (h.fiber _) (γ (n + N)) (hγs (n + N)) (hγf (n + N))
    (hγ0 (n + N)) hlen

/-- **Child 7a-4 over the lift alone.** The length comparison (ii) is proved
(`intrinsicFiberFloorCurve`), so the frozen statement rests only on
`CentredLimitFiberLiftStatement`. -/
theorem centredLimitFiberFloorLimit_of_lift (hlift : CentredLimitFiberLiftStatement.{u} E) :
    CentredLimitFiberFloorLimitStatement.{u} E :=
  centredLimitFiberFloorLimit_of_children hlift intrinsicFiberFloorCurve

end RicciFlow.Bamler.Structure
