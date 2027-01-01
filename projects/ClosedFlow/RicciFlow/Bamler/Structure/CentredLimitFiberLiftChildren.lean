/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredLimitFiberFloorLimitProof
import RicciFlow.Bamler.Structure.CentredLimitTieSpaceTimeSliceChildren

/-! # Child 7a-4(i), the lifted paths, over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, around
lines 7125–7142 (`Lem_conv_P_star`, line 7141); Bamler II Theorem 9.31. Units and pointing as
in `CentredLimitFiberSurvivalChildren.lean`: the centre `(pᵢ, zᵢ)` at shifted time `-1/2`.

The frozen `CentredLimitFiberLiftStatement` (7a-4(i), `CentredLimitFiberFloorLimitProof.lean`)
is closed by `centredLimitFiberLift_of_children`, following the split (a)/(b)/(c) of its
docstring:

* (a) `RegularLevelSmoothPathStatement` (generic, new): two points of one component of a
  regular level `{f = 0}` of a scalar family are joined by a smooth curve inside the level;
* (b) the `C^∞` (hence `C¹`) convergence of the pulled-back coordinates on chart compacts is
  **not** restated: it is the existing open `CentredLimitTieSpaceTimeSliceStatement`
  (7a-2(i)′, `CentredLimitPastSplittingPrime.lean`, closed in
  `CentredLimitTieSpaceTimeSliceChildren.lean` over `SpaceTimeCoordFamily` children), whose
  slice `-1/2` clause gives one slice convergence `Lc₀` with the reach and a coordinate limit
  along `κ ∘ κ' ∘ κ''`; the tie pins that limit to `y∞ ∘ c(·, -1/2)`
  (`CentredLimitPointTie.eq_of_coordinateLimit`). The same binder proves the open 7a-1 child
  `CentredLimitSplitSmoothStatement` (`centredLimitSplitSmooth_of_spaceTimeSlice`, below), so
  (b) is shared with 7a-1;
* (c) split in two row-level children (new): `CentredLimitCentreCaptureStatement`, the centres
  `pᵢ` are chart images `Lc₀.chart(q̃ᵢ)` with `q̃ᵢ → q`; and
  `CentredLimitFiberLiftCoreStatement`, the implicit-function lift of a fiber path from the
  captured points, with the length bound and the endpoint convergence within `C`.

The submersion condition is carried as `ScalarFamilySubmersiveAt` (surjective differential);
`scalarFamilySubmersiveAt_of_orthonormal` derives it from the orthonormal gradients of 7a-2
(`CentredLimitTieIdentitiesStatement`, an A-owned frozen binder).

No child takes `hCharts`, Prop 17.3, a Cor 17.2 frontier, `Unif`, `hOther`, `hBoot`, a Nash
transfer, `LimitRowWindowNashTransfer`, `NoncollapsedRFLimit*`, `ℛ = ℛ*`, `Box210NullEvery`,
fixed-time nullity, `prop161_frontier`, `cor162_canonical_frontier`, a 15.80 Gen file, an
all-`φ`/all-`Δ` hypothesis, or the sibling statements 7a-1, 7a-3, 7a-5 or an assembly.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (hessTensorAt)
open DifferentialGeometry.Geometry.Operator (gradientFun)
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

/-! ## Vocabulary: a submersive scalar family -/

/-- **A scalar family is submersive at `x`**: the differential `v ↦ (df_a(x) v)_a` of
`f = (f_a)_{a : Fin k}` at `x` is onto `ℝᵏ`. -/
def ScalarFamilySubmersiveAt {EM H : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace H] (I : ModelWithCorners ℝ EM H) {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] {k : ℕ} (f : Fin k → N → ℝ) (x : N) : Prop :=
  ∀ v : Fin k → ℝ, ∃ w : TangentSpace I x, ∀ a, mfderiv I 𝓘(ℝ, ℝ) (f a) x w = v a

open Bundle in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- **Orthonormal gradients give a submersive family.** If the gradients of `f_a` at `x` are
`g`-orthonormal, then `w = ∑_b v_b ∇f_b` has `df_a(x) w = v_a`. -/
theorem scalarFamilySubmersiveAt_of_orthonormal {d k : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 d) N) (f : Fin k → N → ℝ) (x : N)
    (horth : ∀ a b, g.inner x (gradientFun g (f a) x) (gradientFun g (f b) x) =
      if a = b then 1 else 0) :
    ScalarFamilySubmersiveAt (𝓡 d) f x := by
  intro v
  refine ⟨∑ b, v b • gradientFun g (f b) x, fun a => ?_⟩
  have h1 : ∀ b, mfderiv (𝓡 d) 𝓘(ℝ, ℝ) (f a) x (gradientFun g (f b) x) =
      if a = b then 1 else 0 := by
    intro b
    have hab := horth a b
    rw [DifferentialGeometry.Geometry.Operator.inner_gradientFun] at hab
    exact hab
  rw [map_sum]
  simp only [map_smul, h1, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  exact mul_one (v a)

/-! ## The children -/

/-- **Child (a): smooth paths in a component of a regular level** (generic; Bamler III line
7141, "`Σ⁰∞` is connected", read for the lift). On a manifold `N` modelled on `ℝᵈ`, let
`f : Fin k → N → ℝ` be smooth and submersive (`ScalarFamilySubmersiveAt`) at every point of
`{f = 0}`. Then any `q'` in the connected component of `{f = 0}` through `q` is joined to `q`
by a curve `γ : ℝ → N`, smooth on all of `ℝ`, with `γ 0 = q`, `γ 1 = q'` and `f(γ t) = 0` for
all `t`.

*Why true (route).* By the regular value theorem `{f = 0}` is an embedded submanifold
(`contMDiff_submersionFiberCorestrict` and the nested `regularLevelChartedSpace` atlas, as in
`intrinsicFiberFloorCurve`, or a direct submersion chart); a manifold is locally path-connected
by smooth chart segments, so its components are its smooth-path components: the set of points
joined to `q` by a piecewise smooth path is open and closed in the component. Reparametrize
each piece by a smooth `ρ : ℝ → [0, 1]`, constant near `0` and `1`, so the concatenation is
smooth with all derivatives vanishing at the joints, and is constant outside `[0, 1]`; the
inclusion keeps smoothness. Size: 250–400 (the chart segments and the gluing).

*Refute verdict (adversarial).* Not vacuous: `N = ℝ⁴`, `f` two coordinates, the level a plane,
`γ` the segment. Junk values: if `q ∉ {f = 0}` the component is empty and nothing is claimed;
if `k > d` no point is submersive, so the level is empty. Submersivity is required only on the
level, which is all the regular value theorem uses. Quantifier order: `γ` depends on `q, q'`;
smoothness on all of `ℝ` (not only `[0, 1]`) is achievable by the constant extension. The
component is taken in the subspace `{f = 0}` (`connectedComponentIn`), as in the parent. -/
def RegularLevelSmoothPathStatement : Prop :=
  ∀ (d k : ℕ) (N : Type u) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] (f : Fin k → N → ℝ),
    (∀ a, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (f a)) →
    (∀ x, (∀ a, f a x = 0) → ScalarFamilySubmersiveAt (𝓡 d) f x) →
    ∀ q : N, ∀ q' ∈ connectedComponentIn {x | ∀ a, f a x = 0} q,
      ∃ γ : ℝ → N, ContMDiff 𝓘(ℝ, ℝ) (𝓡 d) ∞ γ ∧ γ 0 = q ∧ γ 1 = q' ∧
        ∀ t a, f a (γ t) = 0

/-- **Child (c-i): the centres are captured by the slice charts** (Bamler III line 7141, the
start of the lift; Bamler II Theorem 9.31). With the binders of 7a-4, let `Lc₀` be a forward
slice convergence at shifted time `-1/2` onto `(c.Carrier, g'_{-1/2})` whose chart images of
`q` converge within `C`, along `κ ∘ κ'`, to `c(q, -1/2) = x∞`. Then there are chart points
`q̃ₙ → q` with, eventually, `q̃ₙ` in the chart domain and `Lc₀.chart(q̃ₙ) = pᵢ`
(`i = φ(κ(κ' n))`).

*Why true (route).* The centres `pᵢ` converge within `C` to `x∞` along `κ` (`hconv`), hence
along `κ ∘ κ'` (`CentredLimitPointsConverge.comp`); two row sequences converging within `C` to
one point at one slice time have time-`zᵢ` row distance `→ 0` (the slices embed isometrically
into `C.Space (-1/2)`; full support on the closed rows). On a small closed ball `B̄(q, r)`
(compact, `c.Carrier` a manifold) the pulled-back metrics converge in `C⁰`
(`metric_converges`), so for large `n` the injective smooth chart is a local diffeomorphism
onto an open set containing the row ball `B(Lc₀.chart q, r/2)` (inverse function theorem and
the length comparison along curves leaving the image). Pull `pᵢ` back: `q̃ₙ`, with
`d(q̃ₙ, q) ≤ 2 d_{zᵢ}(pᵢ, Lc₀.chart q) → 0`; off the eventual range let `q̃ₙ = q`. Size: 300–400
(the distance lemma for convergence within `C` and the ball capture).

*Refute verdict (adversarial).* Not vacuous: static flat rows, `Lc₀.chart` the identity, so
`q̃ₙ = pᵢ`. Quantifier order: `q̃` depends on `Lc₀` (which is given with its reach, never an
arbitrary slice convergence: an isometric twist would break the reach, not this claim, since
the reach is a hypothesis). Subsequence: along `κ ∘ κ'`, the order of the reach and of the
restricted `hconv`. Junk: the identity `chart(q̃ₙ) = pᵢ` is asserted only eventually and only
with `q̃ₙ` in the open chart domain, where `chart` is a genuine smooth embedding. -/
def CentredLimitCentreCaptureStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ κ' : ℕ → ℕ, StrictMono κ' →
    ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = 4 → ∀ q : c.Carrier,
      c.toSpaceTime (q, ⟨-1 / 2, hc⟩) = c₀.toSpaceTime (q₀, ⟨-1 / 2, hq₀⟩) →
    ∀ Lc₀ : SliceConvergence (h.limitRow Y hent) φ (-1 / 2) (c.metric (-1 / 2)),
      CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2)
        (fun n => Lc₀.chart ((κ ∘ κ') n) q) (c.toSpaceTime (q, ⟨-1 / 2, hc⟩)) →
      ∃ qt : ℕ → c.Carrier, Tendsto qt atTop (𝓝 q) ∧
        ∀ᶠ n in atTop, qt n ∈ Lc₀.domain ((κ ∘ κ') n) ∧
          Lc₀.chart ((κ ∘ κ') n) (qt n) = p (φ ((κ ∘ κ') n))

/-- **Child (c-ii): the implicit-function lift of a fiber path** (Bamler III line 7141,
`Lem_conv_P_star`; Bamler II Theorem 9.31). With the binders of 7a-4, let `Lc₀` be a forward
slice convergence at `-1/2` onto `(c.Carrier, g'_{-1/2})` with the reach at every chart point
along `κ ∘ κ'`, and `Ψ₀` a coordinate limit of the normalized coordinates `Bᵢ(yᵢ - yᵢ(pᵢ, zᵢ))`
on `Lc₀` along `κ ∘ κ' ∘ κ''`. Let `γ : ℝ → c.Carrier` be smooth with `Ψ₀(γ t) = 0` and `Ψ₀`
submersive along `γ`, and let `q̃ₙ → γ 0` capture the centres (eventually
`Lc₀.chart(q̃ₙ) = pᵢ`). Then there are `ℓ`, a further subsequence `κ'''` and smooth row curves
`γₙ` in the regular fibers `{yᵢ(zᵢ, ·) = (z.first, z.second)}` from `pᵢ`
(`i = φ(κ(κ'(κ''(κ''' n))))`), of time-`zᵢ` length `≤ ℓ` on `[0, 1]`, whose endpoints converge
within `C` to `c(γ 1, -1/2)`.

*Why true (route).* Write `fₙ = (normalized coordinates) ∘ Lc₀.chart`; by the coordinate limit
`fₙ → Ψ₀` in `C¹` on compacts of every atlas chart. Cover `γ([0, 1])` by finitely many chart
boxes; on each the implicit function theorem (`HasStrictFDerivAt.implicitFunction`, uniformly
in `n` since `Dfₙ → DΨ₀` is onto) makes `{fₙ = 0}` a graph `C¹`-close to `{Ψ₀ = 0}`; projecting
`γ` box by box gives smooth `σₙ` in `{fₙ = 0}` from `q̃ₙ` with `σₙ → γ` in `C¹` on `[0, 1]`
(reparametrized constant near `0`, `1` and outside). Since `DΨ₀` is onto along `γ`, `Bᵢ` is
eventually invertible, so `{fₙ = 0} = Lc₀.chart⁻¹(Σᵢ)` with `Σᵢ = {yᵢ = yᵢ(pᵢ)}` and
`yᵢ(pᵢ) = (z.first, z.second)` (`CentredPastRows.fiber`). The curves `γₙ = Lc₀.chart ∘ σₙ`
start at `pᵢ`; their lengths converge to the `g'_{-1/2}`-length `ℓ₀` of `γ` on `[0, 1]`
(`metric_converges`), so `ℓ = ℓ₀ + 1` bounds all after finitely many, which `κ'''` drops. The
endpoints are at row distance `→ 0` from `Lc₀.chart(γ 1)`, which converges within `C` to
`c(γ 1, -1/2)` (the reach), hence converge there too. Size: beyond 400. Next split: (c-ii-1)
the generic lift on a manifold under chart-wise `C¹` convergence (no rows); (c-ii-2) the
fiber identification, the length bound and the endpoint transfer.

*Refute verdict (adversarial).* Not vacuous: static flat rows, linear `y`, `Lc₀.chart` the
identity; the lifts are the straight segments. Quantifier order: `ℓ` before `κ'''` and uniform
in `n`. Subsequence: the coordinate limit is along `κ ∘ κ' ∘ κ''`, the capture and the reach
along `κ ∘ κ'` (restricted along `κ''`), and the conclusion along `κ ∘ κ' ∘ (κ'' ∘ κ''')`.
Junk values: the rows are read at time `zᵢ` inside the regular window; `Ψ₀` is a genuine
smooth limit (the coordinate limit carries smoothness); submersivity is required only along
`γ`; the capture is eventual and inside the chart domains. The claim would be false without
the capture (`γ 0` need not be reached by the centres) or with the reach for an arbitrary
`Lc₀`, which is why both are hypotheses. -/
def CentredLimitFiberLiftCoreStatement (E : Type uE) [NormedAddCommGroup E]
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
    ∀ κ' : ℕ → ℕ, StrictMono κ' →
    ∀ (c : R.flow.RegularChart) (hc : (-1 / 2 : ℝ) ∈ c.times),
      (-1 / 2 : ℝ) ∈ interior c.times → c.dim = 4 →
    ∀ Lc₀ : SliceConvergence (h.limitRow Y hent) φ (-1 / 2) (c.metric (-1 / 2)),
      (∀ q' : c.Carrier, CentredLimitPointsConverge C (κ ∘ κ') (fun _ => -1 / 2)
        (fun n => Lc₀.chart ((κ ∘ κ') n) q') (c.toSpaceTime (q', ⟨-1 / 2, hc⟩))) →
    ∀ κ'' : ℕ → ℕ, StrictMono κ'' → ∀ Ψ₀ : Fin 2 → c.Carrier → ℝ,
      Lc₀.CoordinateLimit (centredPoleCoords B y (fun i => (z i).time) p) ((κ ∘ κ') ∘ κ'')
        Ψ₀ →
    ∀ γ : ℝ → c.Carrier, ContMDiff 𝓘(ℝ, ℝ) (𝓡 c.dim) ∞ γ → (∀ t a, Ψ₀ a (γ t) = 0) →
      (∀ t, ScalarFamilySubmersiveAt (𝓡 c.dim) Ψ₀ (γ t)) →
    ∀ qt : ℕ → c.Carrier, Tendsto qt atTop (𝓝 (γ 0)) →
      (∀ᶠ n in atTop, qt n ∈ Lc₀.domain ((κ ∘ κ') n) ∧
        Lc₀.chart ((κ ∘ κ') n) (qt n) = p (φ ((κ ∘ κ') n))) →
      ∃ ℓ : ℝ, ∃ κ''' : ℕ → ℕ, StrictMono κ''' ∧
        ∃ γs : ∀ n, ℝ → (X (φ (κ (κ' (κ'' (κ''' n)))))).data.M,
          (∀ n, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (γs n)) ∧
          (∀ n t, y (φ (κ (κ' (κ'' (κ''' n))))) 0 (z (φ (κ (κ' (κ'' (κ''' n)))))).time
                (γs n t) = (z (φ (κ (κ' (κ'' (κ''' n)))))).first ∧
            y (φ (κ (κ' (κ'' (κ''' n))))) 1 (z (φ (κ (κ' (κ'' (κ''' n)))))).time (γs n t) =
              (z (φ (κ (κ' (κ'' (κ''' n)))))).second) ∧
          (∀ n, γs n 0 = p (φ (κ (κ' (κ'' (κ''' n)))))) ∧
          (∀ n, unitCurveLength ((X (φ (κ (κ' (κ'' (κ''' n)))))).data.S.base.metric
              (z (φ (κ (κ' (κ'' (κ''' n)))))).time) (γs n) ≤ ENNReal.ofReal ℓ) ∧
          CentredLimitPointsConverge C (κ ∘ κ' ∘ (κ'' ∘ κ''')) (fun _ => -1 / 2)
            (fun n => γs n 1) (c.toSpaceTime (γ 1, ⟨-1 / 2, hc⟩))

/-! ## Reuse of (b) for 7a-1 -/

/-- **The open 7a-1 child `CentredLimitSplitSmoothStatement` from the slice child (b).** For a
chart `c`, the space-time slice statement (7a-2(i)′) gives `Lc₀` with the reach and a coordinate
limit `Ψ(·, -1/2)` along `κ ∘ κ' ∘ κ''`; the pointwise tie pins `y∞ ∘ c(·, -1/2) = Ψ(·, -1/2)`
(`CentredLimitPointTie.eq_of_coordinateLimit`), which is smooth (the coordinate limit carries
smoothness). -/
theorem centredLimitSplitSmooth_of_spaceTimeSlice
    (hS : CentredLimitTieSpaceTimeSliceStatement.{u} E) :
    CentredLimitSplitSmoothStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    κ' hκ' yfun htie c hc hint hcd a
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) := ⟨by simp [hcd]⟩
  obtain ⟨Ψ, -, -, -, -, ⟨Lc₀, hreach, κ'', hκ'', hL₀⟩, -⟩ :=
    hS hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ'
      c hc hint hcd
  have hfun : (fun q' => yfun a (c.toSpaceTime (q', ⟨-1 / 2, hc⟩))) =
      fun q' => Ψ a q' (-1 / 2) := funext fun q' =>
    congrFun ((htie c hc hint hcd q').eq_of_coordinateLimit hκ'' Lc₀ q' (hreach q') hL₀) a
  rw [hfun]
  exact hL₀.1 a

/-! ## The assembly -/

/-- **Child 7a-4(i) (`CentredLimitFiberLiftStatement`) over its children.** The slice child (b)
gives `Lc₀`, the reach and a coordinate limit `Ψ(·, -1/2)` along `κ ∘ κ' ∘ κ''`, obtained once;
the tie pins it to `u = y∞ ∘ c(·, -1/2)`. By 7a-2 the gradients of `u` are orthonormal, so `u`
is submersive everywhere (`scalarFamilySubmersiveAt_of_orthonormal`). Child (a) joins `q` to
`q'` by a smooth curve `γ` in `{u = 0}`; child (c-i) captures the centres near `q = γ 0`; child
(c-ii) lifts `γ`. The output subsequence is `κ'' ∘ κ'''`, and `γ 1 = q'`. -/
theorem centredLimitFiberLift_of_children
    (hid : CentredLimitTieIdentitiesStatement.{u} E)
    (hS : CentredLimitTieSpaceTimeSliceStatement.{u} E)
    (hpath : RegularLevelSmoothPathStatement.{u})
    (hcap : CentredLimitCentreCaptureStatement.{u} E)
    (hcore : CentredLimitFiberLiftCoreStatement.{u} E) :
    CentredLimitFiberLiftStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv
    κ' hκ' yfun hT c hc hint hcd q hx q' hq'
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) := ⟨by simp [hcd]⟩
  obtain ⟨Ψ, -, -, -, -, ⟨Lc₀, hreach, κ'', hκ'', hL₀⟩, -⟩ :=
    hS hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ'
      c hc hint hcd
  let u : Fin 2 → c.Carrier → ℝ := fun a q'' => yfun a (c.toSpaceTime (q'', ⟨-1 / 2, hc⟩))
  have hΨu : (fun a q'' => Ψ a q'' (-1 / 2)) = u := funext fun a => funext fun q'' =>
    (congrFun ((hT.pointTie c hc hint hcd q'').eq_of_coordinateLimit hκ'' Lc₀ q''
      (hreach q'') hL₀) a).symm
  have hLu : Lc₀.CoordinateLimit (centredPoleCoords B y (fun i => (z i).time) p)
      ((κ ∘ κ') ∘ κ'') u := by
    rw [← hΨu]
    exact hL₀
  obtain ⟨horth, -⟩ := hid hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀ q₀ hq₀
    hc₀d hc₀t hconv κ' hκ' yfun hT c hc hint hcd
  have hsub : ∀ x, ScalarFamilySubmersiveAt (𝓡 c.dim) u x := fun x =>
    scalarFamilySubmersiveAt_of_orthonormal (c.metric (-1 / 2)) u x fun a b => horth a b x
  obtain ⟨γ, hγs, hγ0, hγ1, hγz⟩ :=
    hpath c.dim 2 c.Carrier u (hT c hc hint hcd).1 (fun x _ => hsub x) q q' hq'
  obtain ⟨qt, hqt, hcapt⟩ := hcap hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c₀
    q₀ hq₀ hc₀d hc₀t hconv κ' hκ' c hc hint hcd q hx Lc₀ (hreach q)
  obtain ⟨ℓ, κ''', hκ''', γs, h1, h2, h3, h4, h5⟩ := hcore hdim A X e y w T₀ L z p B δ D h Y
    hent φ R C hlim κ hκ c₀ q₀ hq₀ hc₀d hc₀t hconv κ' hκ' c hc hint hcd Lc₀ hreach κ'' hκ''
    u hLu γ hγs hγz (fun t => hsub (γ t)) qt (by rw [hγ0]; exact hqt) hcapt
  refine ⟨ℓ, κ'' ∘ κ''', hκ''.comp hκ''', γs, h1, h2, h3, h4, ?_⟩
  rw [← hγ1]
  exact h5

end RicciFlow.Bamler.Structure
