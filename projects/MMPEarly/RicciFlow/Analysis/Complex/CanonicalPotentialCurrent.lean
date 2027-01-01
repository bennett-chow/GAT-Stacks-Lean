/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Air Fable, Claude-assisted)
-/
/-
SOURCE PROPOSAL — UNELABORATED.

Original project proposal.
Base version (pins unchanged:
Lean v4.35.0-rc3, Mathlib c55e6e78…, DifferentialGeometry 10ddf1ae…).
Proposed public home after SOURCE GO:
lean/RicciFlow/Analysis/Complex/CanonicalPotentialCurrent.lean.

No compiler was granted. This file has NEVER been elaborated. Spelling of existing names was
checked by reading the pinned sources (see the project notes), not by Lean. It contains no `sorry`,
`admit`, `axiom`, `native_decide` or placeholder proof.

CORRECTED SOURCE (correction grant project review, lease air-fable-current-correction-source).
This file supersedes the frozen original `project notes
ProposedContract.lean` (seal a829f3b3…4649), which stays unchanged. Changes are listed in
`the project notes`; in brief:
  (1) `LocalFamilyContract` (Outputs 1–5) carries NO compactness; `CompactPairingContract`
      quantifies compact `M` separately for Output 6; `FullFamilyContract` demands both.
  (2) O1, O2 and O3 are REQUIRED conjuncts: O1 is PRODUCED as an existential witness `hJ`, and
      every output is stated for that same `hJ` (hence the same `jPullback`, `formDc`,
      `formDdc`, `currentValue`) and the single `testTopology`. No statement quantifies
      universally over an obligation proof any more (Output 5 now PRODUCES the witness on `U`).

Convention for proof-requiring constructions.
A definition whose well-formedness needs a proof (smoothness of a section, continuity of a
jet map) takes that proof as an explicit argument whose type is a `…Statement : Prop` stated
in this file. This is an internal reusable device only: the entire family proposition
`FullFamilyContract` REQUIRES producing those proofs (it is not satisfiable vacuously), and
by proof irrelevance every produced witness yields the same construction. No obligation
contains any of the six family conclusions.

Every theorem of the family is stated as a `Prop`-valued definition (`Output1…Output6`,
collected in `LocalFamilyContract`, `CompactPairingContract`, `FullFamilyContract`), to be
proved verbatim in the implementation phase.
-/
import RicciFlow.Analysis.Complex.ComplexTopFormIntegral
import RicciFlow.Analysis.Complex.ManifoldDcChart
import RicciFlow.Analysis.Integration.ChartCompactSupportStokes
import RicciFlow.Geometry.Manifold.SmoothMapTopology
import RicciFlow.Geometry.Metric.SmoothMetricVolumeDensity
import DifferentialGeometry.Tensor.Exterior.Leibniz
import DifferentialGeometry.Tensor.Exterior.Pullback
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Mathlib.Geometry.Convex.Cone.Pointed

/-!
# The canonical potential current (approved SOURCE contract, the related development)

See the header comment above for status, conventions and provenance.
-/

noncomputable section

open Set Filter MeasureTheory Bundle IsManifold ContinuousAlternatingMap
open scoped Manifold ContDiff Topology

namespace ComplexManifold.PotentialCurrent

open DifferentialGeometry
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge reindex chartTopCoefficient
  chartTopIntegral chartPullback)
open DifferentialGeometry.ComplexDifferential (manifoldDc manifoldDdc)
open DifferentialGeometry.Integral.Measure (riemannianVolumeMeasure)

universe uE uM

/-! ## §0 Setting: one original complex manifold, its topology, orientation and measure

`M` is an ORIGINAL smooth complex manifold modelled on the finite-dimensional complex space `E`,
with its original Hausdorff, second-countable topology and original holomorphic atlas.
Local compactness and σ-compactness are derived (charted over finite-dimensional `E`).
The real smooth structure is the accepted `ComplexManifold.realIsManifold`.
The canonical orientation is the complex orientation: every integral below uses a real basis
`b` of `E` with `IsComplexOriented b` (the value is independent of that choice by
`ComplexManifold.topIntegral_eq_of_isComplexOriented`).
The physical reference volume is the native Riemannian measure of an arbitrary smooth
Riemannian metric `g` (a smooth positive density on compact sets); every statement that
mentions `g` is proved for EVERY `g`, and Output 2 proves that the current does not depend
on it. -/

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [SecondCountableTopology M]

-- The real manifold structure of the original holomorphic atlas, as in the accepted
-- `ComplexTopFormIntegral` leaf.
attribute [local instance] ComplexManifold.realIsManifold

-- The Borel σ-algebra of the ORIGINAL topology.
-- (A05 correction) `private`, as in production, so the linters do not see auto-named local
-- instances (`defsWithUnderscore`, `docBlame`, `docBlameThm`).
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

-- (repair 1, project review) Local compactness is DERIVED from the original finite-dimensional
-- complex charted structure; σ-compactness then follows from Mathlib's instance
-- `sigmaCompactSpace_of_locallyCompact_secondCountable` with the original second-countable
-- topology. No caller hypothesis is added; this also covers every open submanifold `U`.
-- (A03 correction) As a local instance this has no synthesis order (`ChartedSpace E M` needs the
-- topology of `E`), so the same derived instance is supplied by `letI` where it is used: in `μ`.

-- (repair 3, project review) The existing DG normed structures on tangent spaces, as local instances.
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

variable (E M) in
/-- Real smooth differential forms of degree `k` on the underlying real manifold (DG carrier). -/
abbrev Form (k : ℕ) := DifferentialForm 𝓘(ℝ, E) M k

/-- The canonical complex structure of the original atlas (accepted leaf). -/
abbrev J := ComplexManifold.canonicalRealTangentJ (E := E) (M := M)

/-- The physical reference measure of a smooth Riemannian metric (native DG measure). -/
abbrev μ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) : Measure M :=
  letI : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℂ, E)
  riemannianVolumeMeasure 𝓘(ℝ, E) M g

/-- Degree transport of forms along an equality of degrees (only finite reindexing). -/
def castForm {k l : ℕ} (h : k = l) (α : Form E M k) : Form E M l :=
  reindex (finCongr h) α

/-! ## §FC Foundational constructions absent from the pinned APIs (see the project notes §Gaps)

FC1 J-pullback of k-forms; FC2 dᶜ/ddᶜ on forms of every degree; FC3 support and test-form
carriers; FC4 C^∞-on-compacts topology on forms; FC5 LF topology on test forms;
FC6 weighted L¹ pairing with top forms; FC7 oriented Riemannian density of a top form;
FC8 pointwise (strong) positivity; FC9 wedge powers. -/

section FC1

/-- FC1, pointwise: `(J^*α)ₓ(v₁,…,v_k) = αₓ(Jv₁,…,Jv_k)`. -/
def jPullbackAt {k : ℕ} (α : Form E M k) (x : M) :
    TangentSpace 𝓘(ℝ, E) x [⋀^Fin k]→L[ℝ] ℝ :=
  (α x).compContinuousLinearMap (J x)

/-- O1 (smoothness of the J-pullback section). Proof route: the proof of DG
`DifferentialForm.pullback` with `mfderiv f` replaced by the smooth endomorphism section `J`. -/
def JPullbackSmoothStatement : Prop :=
  ∀ (k : ℕ) (α : Form E M k),
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] ℝ) x (jPullbackAt α x))

/-- FC1: the J-pullback as a smooth form. -/
def jPullback (hJ : JPullbackSmoothStatement (E := E) (M := M)) {k : ℕ} (α : Form E M k) :
    Form E M k :=
  ⟨jPullbackAt α, hJ k α⟩

end FC1

section FC2

variable (hJ : JPullbackSmoothStatement (E := E) (M := M))

/-- FC2: `dᶜα = ½ (J^*)⁻¹ d (J^*α)`; on (k+1)-forms `(J^*)⁻¹ = (-1)^(k+1) J^*`, hence
`dᶜα = ((-1)^(k+1)/2) • J^*(d(J^*α))`. On functions this is `dᶜφ = -J^*dφ/2`
(main12 l.296), the production `manifoldDc`; on (p,q) parts it is `(i/2)(∂̄-∂)`, so that
`ddᶜ = i∂∂̄` in every degree (main12 l.274, l.294). -/
def formDc {k : ℕ} (α : Form E M k) : Form E M (k + 1) :=
  (((-1 : ℝ) ^ (k + 1)) / 2) • jPullback hJ (exteriorDerivative (jPullback hJ α))

/-- FC2: `ddᶜα = d(dᶜα)`, degree `k + 2`. -/
def formDdc {k : ℕ} (α : Form E M k) : Form E M (k + 2) :=
  exteriorDerivative (formDc hJ α)

end FC2

section FC3

/-- FC3: a form vanishes off `K` (the production convention `∀ x, x ∉ K → η x = 0`). -/
def VanishesOff {k : ℕ} (α : Form E M k) (K : Set M) : Prop :=
  ∀ x, x ∉ K → α x = 0

/-- FC3: compactly supported smooth forms of degree `k` (the test-form carrier). -/
def IsTestForm {k : ℕ} (α : Form E M k) : Prop :=
  ∃ K : Set M, IsCompact K ∧ VanishesOff α K

variable (E M) in
/-- FC3: the real vector space of test forms of degree `k`. -/
def TestForm (k : ℕ) : Submodule ℝ (Form E M k) where
  carrier := {α | IsTestForm α}
  zero_mem' := ⟨∅, isCompact_empty, fun _ _ => rfl⟩
  add_mem' := fun ⟨K, hK, ha⟩ ⟨L, hL, hb⟩ =>
    ⟨K ∪ L, hK.union hL, fun x hx => by
      rw [mem_union, not_or] at hx
      simp [ha x hx.1, hb x hx.2]⟩
  smul_mem' := fun c _ ⟨K, hK, ha⟩ => ⟨K, hK, fun x hx => by simp [ha x hx]⟩

variable (E M) in
/-- FC3: test forms vanishing off a fixed compact `K` (the Fréchet pieces of the LF space). -/
def SupportedIn (k : ℕ) (K : Set M) : Submodule ℝ (Form E M k) where
  carrier := {α | VanishesOff α K}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun ha hb x hx => by simp [ha x hx, hb x hx]
  smul_mem' := fun c _ ha x hx => by simp [ha x hx]

end FC3

section FC4

variable (E M) in
/-- FC4: the C^∞-on-compacts topology on smooth `k`-forms: uniform convergence on compact
subsets of every chart target of every coordinate derivative of the chart pullback, over the
maximal smooth atlas. This is the form analogue of the accepted scalar
`SmoothMapTopology.instTopologicalSpace`; `UniformOnFun` avoids any continuity side proof. -/
@[instance_reducible]
def formSmoothTopology (k : ℕ) : TopologicalSpace (Form E M k) :=
  ⨅ (e : SmoothMapTopology.Chart E M) (j : ℕ),
    TopologicalSpace.induced
      (fun α : Form E M k =>
        UniformOnFun.ofFun {S : Set e.val.target | IsCompact S}
          (fun z : e.val.target =>
            iteratedFDerivWithin ℝ j (chartPullback e.val α) e.val.target z))
      inferInstance

/-- Literal C^∞-on-compacts convergence of a sequence of forms. -/
def SmoothlyTendsto {k : ℕ} (α : ℕ → Form E M k) (β : Form E M k) : Prop :=
  @Tendsto ℕ (Form E M k) α atTop (@nhds _ (formSmoothTopology E M k) β)

end FC4

section FC5

variable (E M) in
/-- FC5: the "original topology" on test forms: the supremum over compacts `K` of the
topologies coinduced from the Fréchet pieces `SupportedIn K`, each carrying the subspace
topology of `formSmoothTopology` (Mathlib `TestFunction.originalTop` pattern). -/
@[instance_reducible]
def testOriginalTop (k : ℕ) : TopologicalSpace (TestForm E M k) :=
  ⨆ (K : Set M) (hK : IsCompact K),
    TopologicalSpace.coinduced
      (fun α : {β : Form E M k // VanishesOff β K} =>
        (⟨α.val, ⟨K, hK, α.property⟩⟩ : TestForm E M k))
      (TopologicalSpace.induced Subtype.val (formSmoothTopology E M k))

variable (E M) in
/-- FC5: the canonical LF topology on test forms: the finest locally convex vector topology
coarser than `testOriginalTop` (verbatim Mathlib `TestFunction.topologicalSpace` recipe). -/
@[instance_reducible]
def testTopology (k : ℕ) : TopologicalSpace (TestForm E M k) :=
  sInf {t : TopologicalSpace (TestForm E M k) | testOriginalTop E M k ≤ t ∧
    @IsTopologicalAddGroup (TestForm E M k) t _ ∧
    @ContinuousSMul ℝ (TestForm E M k) _ _ t ∧
    @LocallyConvexSpace ℝ (TestForm E M k) _ _ _ _ t}

/-- O2 (universal property, Mathlib `TestFunction.continuous_iff_continuous_comp` pattern):
a linear functional is LF-continuous iff it is continuous on every Fréchet piece. -/
def TestUniversalPropertyStatement : Prop :=
  ∀ (k : ℕ) (T : TestForm E M k →ₗ[ℝ] ℝ),
    @Continuous _ _ (testTopology E M k) _ T ↔
      ∀ (K : Set M) (hK : IsCompact K),
        @Continuous {β : Form E M k // VanishesOff β K} ℝ
          (TopologicalSpace.induced Subtype.val (formSmoothTopology E M k)) _
          (fun α => T ⟨α.val, ⟨K, hK, α.property⟩⟩)

end FC5

section FC6

variable {m : ℕ} {𝒜 : Set (OpenPartialHomeomorph M E)} {K : Set M}

/-- FC6: the integral, in one chart, of an arbitrary real function against a top form:
`∫_{e.target} φ(e⁻¹z) · coeff_e,b(ω)(z) d(addHaar b)`. No regularity of `φ` is built in. -/
def weightedChartIntegral (e : OpenPartialHomeomorph M E) (b : Module.Basis (Fin m) ℝ E)
    (φ : M → ℝ) (τ : Form E M m) : ℝ :=
  ∫ z in e.target, φ (e.symm z) * chartTopCoefficient e b τ z ∂b.addHaar

/-- FC6: finite-partition value, exactly parallel to production `finiteChartIntegral`. -/
def finiteChartWeightedIntegral (P : FiniteChartPartition 𝒜 K) (b : Module.Basis (Fin m) ℝ E)
    (φ : M → ℝ) (τ : Form E M m) : ℝ :=
  ∑ i, weightedChartIntegral (P.chart i) b φ (P.ρ i • τ)

open Classical in
/-- FC6: `∫_M φ ω` for a locally integrable function `φ` and a compactly supported top form
`ω`, computed with holomorphic charts and the complex orientation; `0` when `ω` has no compact
support. Exactly parallel to production `orientedTopIntegral` / `ComplexManifold.topIntegral`;
`weightedTopIntegral b 1 ω = topIntegral b ω` is part of Output 2. -/
def weightedTopIntegral (b : Module.Basis (Fin m) ℝ E) (φ : M → ℝ) (τ : Form E M m) : ℝ :=
  if h : ∃ (K : Set M) (_ : FiniteChartPartition (maximalAtlas 𝓘(ℂ, E) ∞ M) K),
      IsCompact K ∧ VanishesOff τ K then
    finiteChartWeightedIntegral h.choose_spec.choose b φ τ
  else 0

end FC6

section FC7

/-- FC7: the density of a top form with respect to the complex-oriented Riemannian volume of
`g`: `ω_x(b) / √det(g_x(bᵢ,bⱼ))`. For `IsComplexOriented b` it does not depend on `b`
(numerator and denominator both scale by `det > 0`). The vectors `b i ∈ E = Tₓ M` are
complex-oriented for `Jₓ` by FC10. -/
def formDensity {N : ℕ} (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (b : Module.Basis (Fin N) ℝ E) (τ : Form E M N) (x : M) : ℝ :=
  τ x (fun i => (b i : TangentSpace 𝓘(ℝ, E) x)) /
    Real.sqrt (Matrix.det (Matrix.of fun i j => g.inner x (b i) (b j)))

end FC7

section FC8

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- FC9 (linear algebra): ordered wedge of `p` two-covectors, degree `2p`; mirrors production
`MixedMass.mixedWedge`, on an arbitrary real normed space. -/
def wedgePow : (p : ℕ) → (Fin p → V [⋀^Fin 2]→L[ℝ] ℝ) → V [⋀^Fin (2 * p)]→L[ℝ] ℝ
  | 0, _ => constOfIsEmpty ℝ V (Fin 0) 1
  | p + 1, α => domDomCongr (finCongr (by omega : 2 + 2 * p = 2 * (p + 1)))
      (α 0 ∧[ℝ] wedgePow p (fun i => α i.succ))

/-- FC8: the elementary positive (1,1)-covector of a real covector `a`:
`iℓ∧ℓ̄ = -½ a∧J^*a` for `ℓ = (a - iJ^*a)/2`; we use the positive multiple `-(a ∧ J^*a)`.
Check: on ℂ, `a = dx`, `J^*dx = -dy`, value `dx∧dy`, positive for the complex orientation. -/
def elementaryPositive (Jx : V →L[ℝ] V) (a : V →L[ℝ] ℝ) : V [⋀^Fin 2]→L[ℝ] ℝ :=
  -(domDomCongr (finCongr (by omega : 1 + 1 = 2))
      (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) a ∧[ℝ]
        ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (a.comp Jx)))

/-- FC8: the closed strongly positive cone in degree `2p` for the complex structure `Jx`:
closure of the pointed cone spanned by wedges of `p` elementary positive covectors
(main12 l.233–235). For `p = 0` it is `{c · 1 | c ≥ 0}`. -/
def stronglyPositiveCone (Jx : V →L[ℝ] V) (p : ℕ) : Set (V [⋀^Fin (2 * p)]→L[ℝ] ℝ) :=
  closure (PointedCone.hull ℝ
    (Set.range fun a : Fin p → (V →L[ℝ] ℝ) => wedgePow p (fun i => elementaryPositive Jx (a i))))

/-- FC8: a smooth real 2-form is a semipositive (1,1)-form for `J`: `J`-invariant and
`ω(v,Jv) ≥ 0` (the convention of production `PositiveReal11Metric`, `g(v,w) = ω(v,Jw)`). -/
def IsSemipositive11 (τ : Form E M 2) : Prop :=
  (∀ x (v w : TangentSpace 𝓘(ℝ, E) x), τ x ![J x v, J x w] = τ x ![v, w]) ∧
    ∀ x (v : TangentSpace 𝓘(ℝ, E) x), 0 ≤ τ x ![v, J x v]

/-- FC8: a real closed (1,1)-form (the background `θ`). -/
def IsClosedReal11 (θ : Form E M 2) : Prop :=
  exteriorDerivative θ = 0 ∧
    ∀ x (v w : TangentSpace 𝓘(ℝ, E) x), θ x ![J x v, J x w] = θ x ![v, w]

/-- FC8: a strongly positive test form of degree `2p` (`p = n - 1`): pointwise in the closed
strongly positive cone of `Jₓ`. -/
def IsStronglyPositive {p : ℕ} (η : Form E M (2 * p)) : Prop :=
  ∀ x, (η x : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * p)]→L[ℝ] ℝ) ∈ stronglyPositiveCone (J x) p

variable (E M) in
/-- The constant function one as a smooth 0-form (DG `DifferentialForm.ofFunction`). -/
def oneForm : Form E M 0 :=
  DifferentialForm.ofFunction (fun _ : M => (1 : ℝ)) contMDiff_const

/-- FC9 on forms: `h^p` of a smooth 2-form, degree `2p` (wedge iterated with reindexing).
`h^0` is the constant function one. -/
def formWedgePow (h : Form E M 2) : (p : ℕ) → Form E M (2 * p)
  | 0 => castForm (by omega) (oneForm E M)
  | p + 1 => castForm (by omega) (wedge h (formWedgePow h p))

end FC8

/-! ## §O Proof obligations of definitions — REQUIRED conjuncts of the family

O1 `JPullbackSmoothStatement` (§FC1); O2 `TestUniversalPropertyStatement` (§FC5);
O3 below: the canonical complex structure is multiplication by `i` in the canonical tangent
identification `Tₓ M = E` (used by FC7/FC8; production proves the chart-transport law
`chartDerivative_canonicalRealTangentJ`). All three appear as produced/required conjuncts of
`LocalFamilyContract` and `CompactPairingContract` below; they are not prose promises. -/

/-- O3 (FC10). -/
def CanonicalJIsComplexIStatement : Prop :=
  ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
    J x v = (show E from Complex.I • (show E from v))

/-! ## §1 The canonical potential current (Output 1)

Data. `n` the complex dimension, `b` a complex-oriented real basis, `m` the test degree with
`m + 2 = n * 2` (so `n ≥ 1`), `θ` a smooth closed real (1,1)-form, `φ` a real function.
`T_{θ,φ}(η) = ∫_M θ ∧ η + ∫_M φ · ddᶜη` for test forms `η` of degree `m`. -/

section Current

variable (hJ : JPullbackSmoothStatement (E := E) (M := M))
  {n m : ℕ} (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2)

/-- The explicit value of the canonical potential current on a test form. The first term is
the oriented integral of the smooth top form `θ ∧ η`; the second is the distributional
`ddᶜ`-pairing with the transpose sign `+1` (derived in PROOF-PLAN §1.3). -/
def currentValue (θ : Form E M 2) (φ : M → ℝ) (η : Form E M m) : ℝ :=
  ComplexManifold.topIntegral b (castForm (by omega) (wedge θ η)) +
    weightedTopIntegral b φ (castForm hm (formDdc hJ η))

/-- The current as a linear map on the test-form space (linearity is Output 1). -/
def currentLinearStatement (θ : Form E M 2) (φ : M → ℝ) : Prop :=
  (∀ η η' : TestForm E M m, currentValue hJ b hm θ φ (η + η' : TestForm E M m) =
      currentValue hJ b hm θ φ η + currentValue hJ b hm θ φ η') ∧
    ∀ (c : ℝ) (η : TestForm E M m),
      currentValue hJ b hm θ φ ((c • η : TestForm E M m) : Form E M m) =
        c * currentValue hJ b hm θ φ η

/-- The current as a linear functional, given its linearity proof (Output 1 provides it). -/
def currentLinear (θ : Form E M 2) (φ : M → ℝ) (hlin : currentLinearStatement hJ b hm θ φ) :
    TestForm E M m →ₗ[ℝ] ℝ where
  toFun η := currentValue hJ b hm θ φ η
  map_add' := hlin.1
  map_smul' := hlin.2

/-! ### Hypothesis bundles used by the outputs (all are literal geometric hypotheses) -/

/-- `φ` is a real locally integrable potential for the physical measure of `g`. -/
def IsPhysicalL1Loc (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (φ : M → ℝ) : Prop :=
  LocallyIntegrable φ (μ g)

/-- Physical local L¹ convergence: `∫_K |φⱼ - φ| dμ_g → 0` for every compact `K`.
On compact `M` this is global L¹ convergence (Output 3 records the specialization). -/
def L1LocTendsto (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (φs : ℕ → M → ℝ) (φ : M → ℝ) : Prop :=
  ∀ K : Set M, IsCompact K →
    Tendsto (fun j => ∫ x in K, |φs j x - φ x| ∂(μ g)) atTop (𝓝 0)

/-- Smooth approximants with pointwise positive smooth currents and C^∞-convergent smooth
closed real (1,1) backgrounds (literal hypotheses of Outputs 3–4). -/
structure SmoothApproximation (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (θ : Form E M 2) (φ : M → ℝ) where
  /-- Smooth potentials. -/
  φs : ℕ → M → ℝ
  /-- Each potential is smooth. -/
  smooth : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (φs j)
  /-- Varying smooth closed real (1,1) backgrounds. -/
  θs : ℕ → Form E M 2
  /-- Each background is a closed real (1,1)-form. -/
  closed11 : ∀ j, IsClosedReal11 (θs j)
  /-- Literal C^∞-on-compacts convergence of the backgrounds (constant sequence allowed). -/
  θ_tendsto : SmoothlyTendsto θs θ
  /-- Physical local L¹ convergence of the potentials. -/
  φ_tendsto : L1LocTendsto g φs φ

/-! ### Output 1: construction, linearity, test degree and support -/

/-- OUTPUT 1. For a closed real (1,1) background and a physically locally integrable `φ`:
(i) the explicit two-integral value is real-linear on test forms (so `currentLinear` is the
current); (ii) SUPPORT/LOCALITY: on a test form vanishing off a compact `K` the value depends
only on `θ` on `K` and on the a.e.-class of `φ` on `K` (this is what makes the restriction and
resolution form of Output 5 meaningful); (iii) DEGREE: the current has degree two, the test
degree is `m = 2n - 2`, and at `n = 1` the test forms are compactly supported smooth functions
(`m = 0`). -/
def Output1 : Prop :=
  ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (θ : Form E M 2) (φ : M → ℝ),
    IsClosedReal11 θ → IsPhysicalL1Loc g φ →
      currentLinearStatement hJ b hm θ φ ∧
      (∀ (θ' : Form E M 2) (φ' : M → ℝ) (η : Form E M m) (K : Set M),
        IsClosedReal11 θ' → IsPhysicalL1Loc g φ' → IsCompact K → VanishesOff η K →
        (∀ x ∈ K, θ' x = θ x) → (∀ᵐ x ∂(μ g), x ∈ K → φ' x = φ x) →
        currentValue hJ b hm θ' φ' η = currentValue hJ b hm θ φ η) ∧
      (1 ≤ n ∧ m = 2 * (n - 1)) ∧ (n = 1 → m = 0)

/-! ### Output 2: continuity, (1,1)-type, smooth agreement, density independence -/

/-- OUTPUT 2.
(a) continuity in the native LF test topology, with the explicit order-2 seminorm estimate on
every Fréchet piece; (b) type (1,1): `T(J^*η) = T(η)` (equivalently `T` annihilates test forms
with vanishing (n-1,n-1) part); realness is built in (real forms, real values);
(c) smooth agreement: for smooth `φ`, `T_{θ,φ}(η) = ∫ (θ + ddᶜφ) ∧ η` with the production
`manifoldDdc (J) φ`; (d) independence of the reference density: for every `g`,
`weightedTopIntegral b φ ω = ∫ φ · formDensity g b ω dμ_g`; in particular two metrics give
the same value, and `weightedTopIntegral b 1 = topIntegral b`. -/
def Output2 : Prop :=
  ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (θ : Form E M 2) (φ : M → ℝ)
    (hθ : IsClosedReal11 θ) (hφ : IsPhysicalL1Loc g φ)
    (hlin : currentLinearStatement hJ b hm θ φ),
    ComplexManifold.IsComplexOriented b →
    -- (a) LF continuity and order-2 estimate on each Fréchet piece
    @Continuous _ _ (testTopology E M m) _ (currentLinear hJ b hm θ φ hlin) ∧
    (∀ (K : Set M), IsCompact K →
      ∀ (P : FiniteChartPartition (maximalAtlas 𝓘(ℂ, E) ∞ M) K),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ η : Form E M m, VanishesOff η K →
        |currentValue hJ b hm θ φ η| ≤
          C * ∑ i, ∑ j ∈ Finset.range 3,
            ⨆ z ∈ (P.chart i) '' (K ∩ tsupport (P.ρ i)),
              ‖iteratedFDerivWithin ℝ j (chartPullback (P.chart i) η) (P.chart i).target z‖) ∧
    -- (b) type (1,1)
    (∀ η : Form E M m, IsTestForm η →
      currentValue hJ b hm θ φ (jPullback hJ η) = currentValue hJ b hm θ φ η) ∧
    -- (c) agreement with the literal smooth form for smooth potentials
    (∀ (hφs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ) (η : Form E M m), IsTestForm η →
      currentValue hJ b hm θ φ η =
        ComplexManifold.topIntegral b
          (castForm (by omega) (wedge (θ + manifoldDdc (J (E := E) (M := M)) φ hφs) η))) ∧
    -- (d) reference-density representation and independence
    (∀ (τ : Form E M (n * 2)), IsTestForm τ →
      (∀ g' : SmoothRiemannianMetric 𝓘(ℝ, E) M,
        weightedTopIntegral b φ τ = ∫ x, φ x * formDensity g' b τ x ∂(μ g')) ∧
      weightedTopIntegral b (fun _ => 1) τ = ComplexManifold.topIntegral b τ) ∧
    -- (e) the normalization is DERIVED, not assumed: on smooth functions the family's dᶜ and
    -- ddᶜ are the production `manifoldDc` (dᶜf = -J^*df/2) and `manifoldDdc`
    (∀ (ψ : M → ℝ) (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ),
      formDc hJ (DifferentialForm.ofFunction ψ hψ) =
          DifferentialGeometry.ComplexDifferential.manifoldDc (J (E := E) (M := M)) ψ hψ ∧
        formDdc hJ (DifferentialForm.ofFunction ψ hψ) =
          manifoldDdc (J (E := E) (M := M)) ψ hψ)

/-! ### Output 3: weak-current convergence with the explicit local L¹ bound -/

/-- OUTPUT 3. For every test form `η` vanishing off a compact `K` and every metric `g`:
(i) explicit bound
`|T_{θⱼ,φⱼ}(η) - T_{θ,φ}(η)| ≤ Bⱼ · μ_g(K) + A · ∫_K |φⱼ - φ| dμ_g`
whenever `A` bounds the `g`-density of `ddᶜη` and `Bⱼ` bounds that of `(θⱼ-θ)∧η` on `K`;
such finite `A` exists; (ii) convergence `T_{θⱼ,φⱼ}(η) → T_{θ,φ}(η)` from the literal
hypotheses. The same carrier `TestForm E M m` serves the whole sequence. -/
def Output3 : Prop :=
  ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (θ : Form E M 2) (φ : M → ℝ),
    IsClosedReal11 θ → IsPhysicalL1Loc g φ → ComplexManifold.IsComplexOriented b →
    ∀ (S : SmoothApproximation g θ φ) (η : Form E M m) (K : Set M),
      IsCompact K → VanishesOff η K →
      (∃ A : ℝ, ∀ x, |formDensity g b (castForm hm (formDdc hJ η)) x| ≤ A) ∧
      (∀ (A : ℝ) (B : ℕ → ℝ),
        (∀ x, |formDensity g b (castForm hm (formDdc hJ η)) x| ≤ A) →
        (∀ j, ∀ x ∈ K,
          |formDensity g b (castForm (by omega) (wedge (S.θs j - θ) η)) x| ≤ B j) →
        ∀ j, |currentValue hJ b hm (S.θs j) (S.φs j) η - currentValue hJ b hm θ φ η| ≤
          B j * (μ g K).toReal + A * ∫ x in K, |S.φs j x - φ x| ∂(μ g)) ∧
      Tendsto (fun j => currentValue hJ b hm (S.θs j) (S.φs j) η) atTop
        (𝓝 (currentValue hJ b hm θ φ η))

/-! ### Output 4: positivity by passage, and closedness -/

/-- OUTPUT 4.
(i) POSITIVITY. If every smooth current `θⱼ + ddᶜφⱼ` is pointwise semipositive (1,1), then
`T_{θ,φ}(η) ≥ 0` on every strongly positive test form of degree `2(n-1)`.
(ii) CLOSEDNESS (n ≥ 2). `T_{θ,φ}(dξ) = 0` for every test form `ξ` of degree `m'`,
`m' + 1 = m`; this is `dT = 0` with the transpose sign `(dT)(ξ) = -T(dξ)`.
For `n = 1` there are no test forms of degree `m - 1`, and `dT = 0` holds vacuously; it is
recorded as a separate boundary clause, not used as a substitute example. -/
def Output4 : Prop :=
  ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (θ : Form E M 2) (φ : M → ℝ),
    IsClosedReal11 θ → IsPhysicalL1Loc g φ → ComplexManifold.IsComplexOriented b →
    (∀ (S : SmoothApproximation g θ φ),
      (∀ j, IsSemipositive11 (S.θs j + manifoldDdc (J (E := E) (M := M)) (S.φs j) (S.smooth j))) →
      ∀ (hmp : m = 2 * (n - 1)) (η : Form E M m), IsTestForm η →
        IsStronglyPositive (castForm hmp η) → 0 ≤ currentValue hJ b hm θ φ η) ∧
    (∀ (m' : ℕ) (hm' : m' + 1 = m) (ξ : Form E M m'), IsTestForm ξ →
      currentValue hJ b hm θ φ (castForm hm' (exteriorDerivative ξ)) = 0) ∧
    (n = 1 → ∀ m' : ℕ, m' + 1 ≠ m)

/-! ### Output 5: restriction, chart compatibility, identification on regular open sets -/

/-- OUTPUT 5. (a) one-chart formula for test forms supported in a holomorphic chart domain;
(b) restriction to an open set `U` (its own complex-manifold structure, the restricted
background and potential, and DG pullback of test forms along the inclusion);
(c) identification on a regular open set: if the potentials converge in L¹_loc to `φ` and
smoothly (C^∞ on compacts of `U`) to `ψ`, then `φ = ψ` a.e. on `U` and, on test forms
supported in `U`, the current is the literal smooth form `θ + ddᶜψ`. The same `θ`, `φ`
and original atlas feed all clauses. -/
def Output5 : Prop :=
  ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (θ : Form E M 2) (φ : M → ℝ),
    IsClosedReal11 θ → IsPhysicalL1Loc g φ → ComplexManifold.IsComplexOriented b →
    -- (a) one holomorphic chart
    (∀ (c : OpenPartialHomeomorph M E), c ∈ maximalAtlas 𝓘(ℂ, E) ∞ M →
      ∀ (η : Form E M m) (K : Set M), IsCompact K → K ⊆ c.source → VanishesOff η K →
        currentValue hJ b hm θ φ η =
          chartTopIntegral c b (castForm (by omega) (wedge θ η)) +
            weightedChartIntegral c b φ (castForm hm (formDdc hJ η))) ∧
    -- (b) restriction to an open set, transported through the inclusion; the J-pullback
    -- smoothness on `U` is PRODUCED (not assumed)
    (∀ (U : TopologicalSpace.Opens M),
      ∃ hJU : JPullbackSmoothStatement (E := E) (M := U),
      ∀ (η : Form E M m) (K : Set M), IsCompact K → K ⊆ U → VanishesOff η K →
        currentValue hJ b hm θ φ η =
          currentValue (M := U) hJU b hm
            (DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val θ)
            (fun x : U => φ x)
            (DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val η)) ∧
    -- (c) identification where the potentials converge smoothly
    (∀ (U : TopologicalSpace.Opens M) (S : SmoothApproximation g θ φ)
      (ψ : C^∞⟮𝓘(ℝ, E), U; ℝ⟯),
      Tendsto (fun j => (⟨fun x : U => S.φs j x,
          (S.smooth j).comp contMDiff_subtype_val⟩ : C^∞⟮𝓘(ℝ, E), U; ℝ⟯)) atTop (𝓝 ψ) →
      (∀ᵐ x ∂(μ g), ∀ hx : x ∈ U, φ x = ψ ⟨x, hx⟩) ∧
      ∀ (η : Form E M m) (K : Set M), IsCompact K → K ⊆ U → VanishesOff η K →
        currentValue hJ b hm θ φ η =
          ComplexManifold.topIntegral (M := U) b
            (castForm (by omega)
              (wedge (DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val θ +
                  manifoldDdc (J (E := E) (M := U)) ψ ψ.contMDiff)
                (DifferentialForm.pullback (Subtype.val : U → M) contMDiff_subtype_val η))))

/-! ### Output 6: the trace-mass / cohomological pairing producer (compact `M`) -/

/-- OUTPUT 6 (required for compact `M` only, by `CompactPairingContract`; `n ≥ 1`, test degree
`2(n-1)`). Let `h` be an actual smooth closed
real (1,1)-form, positive (`h(v,Jv) > 0` for `v ≠ 0`).
(i) pairing: `T_{θ,φ}(h^{n-1}) = ∫ θ ∧ h^{n-1}` (Stokes: `ddᶜ(h^{n-1}) = 0` because `h` is
closed and `J^*h = h`); the value depends only on `θ`, not on `φ`;
(ii) smooth form: `∫ (θ + ddᶜφ) ∧ h^{n-1} = ∫ θ ∧ h^{n-1}` for smooth `φ`;
(iii) `h^{n-1}` is strongly positive, so a positive current has `∫ θ ∧ h^{n-1} ≥ 0`;
(iv) `n = 1`: `h^0 = 1` and `T_{θ,φ}(1) = ∫_M θ` (the dimension-one pairing).
(A05 correction) The body never uses compactness, so the unused `[CompactSpace M]` argument is
removed here; compactness is quantified only in `CompactPairingContract`. -/
def Output6 : Prop :=
  ∀ (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (θ : Form E M 2) (φ : M → ℝ) (h : Form E M 2),
    IsClosedReal11 θ → IsPhysicalL1Loc g φ → ComplexManifold.IsComplexOriented b →
    IsClosedReal11 h → (∀ x (v : TangentSpace 𝓘(ℝ, E) x), v ≠ 0 → 0 < h x ![v, J x v]) →
    ∀ (hmp : m = 2 * (n - 1)),
      -- (i)
      currentValue hJ b hm θ φ (castForm hmp.symm (formWedgePow h (n - 1))) =
        ComplexManifold.topIntegral b
          (castForm (by omega) (wedge θ (castForm hmp.symm (formWedgePow h (n - 1))))) ∧
      -- (ii)
      (∀ hφs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ φ,
        ComplexManifold.topIntegral b (castForm (by omega)
            (wedge (θ + manifoldDdc (J (E := E) (M := M)) φ hφs)
              (castForm hmp.symm (formWedgePow h (n - 1))))) =
          ComplexManifold.topIntegral b
            (castForm (by omega) (wedge θ (castForm hmp.symm (formWedgePow h (n - 1)))))) ∧
      -- (iii)
      IsStronglyPositive (formWedgePow h (n - 1)) ∧
      ((∀ η : Form E M m, IsTestForm η → IsStronglyPositive (castForm hmp η) →
          0 ≤ currentValue hJ b hm θ φ η) →
        0 ≤ ComplexManifold.topIntegral b
          (castForm (by omega) (wedge θ (castForm hmp.symm (formWedgePow h (n - 1)))))) ∧
      -- (iv) dimension one: pairing with the constant function one
      (∀ (hn1 : n = 1) (h0 : m = 0),
        currentValue hJ b hm θ φ (castForm h0.symm (oneForm E M)) =
          ComplexManifold.topIntegral b (castForm (by omega) θ))

end Current

/-! ## Collected family (corrected per project review)

`LocalFamilyAt E M`: on ONE original second-countable Hausdorff complex manifold, with NO
compactness, PRODUCE the J-pullback smoothness witness `hJ` (O1), prove O2 and O3, and prove
Outputs 1–5 for that same `hJ`, every complex dimension `n`, every real basis `b` and the
test degree `m`. Because `testTopology E M m` is a single definition and every output uses
`currentValue hJ …`, all outputs share one J-pullback, one `dᶜ`, one test topology, one carrier.

`LocalFamilyContract`: `LocalFamilyAt` for EVERY such `E`, `M` (noncompact allowed; this is
the local/resolution theorem). `CompactPairingContract`: for every such `M` that is ALSO
compact, produce `hJ` and prove Output 6. `FullFamilyContract` demands both. By proof
irrelevance the witnesses produced in the two contracts are equal, so Output 6 is about the
same current as Outputs 1–5. -/

/-- Outputs 1–5 together with the produced/required obligations, on one manifold. -/
def LocalFamilyAt : Prop :=
  ∃ hJ : JPullbackSmoothStatement (E := E) (M := M),
    TestUniversalPropertyStatement (E := E) (M := M) ∧
    CanonicalJIsComplexIStatement (E := E) (M := M) ∧
    ∀ {n m : ℕ} (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2),
      Output1 hJ b hm ∧ Output2 hJ b hm ∧ Output3 hJ b hm ∧ Output4 hJ b hm ∧ Output5 hJ b hm

/-- Output 6 with the produced witness, on one manifold; `CompactPairingContract` requires it
exactly for the COMPACT ones. (A05 correction: the unused `[CompactSpace M]` is removed.) -/
def CompactPairingAt : Prop :=
  ∃ hJ : JPullbackSmoothStatement (E := E) (M := M),
    ∀ {n m : ℕ} (b : Module.Basis (Fin (n * 2)) ℝ E) (hm : m + 2 = n * 2),
      Output6 hJ b hm

/-- GENERAL LOCAL FAMILY (Outputs 1–5): every original second-countable Hausdorff complex
manifold, compact or not. No `CompactSpace` anywhere. -/
def LocalFamilyContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E]
    (M : Type uM) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [SecondCountableTopology M],
    LocalFamilyAt (E := E) (M := M)

/-- SEPARATE COMPACT PAIRING (Output 6): compactness is quantified only here. -/
def CompactPairingContract : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E]
    (M : Type uM) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M],
    CompactPairingAt (E := E) (M := M)

/-- The full universal family: both contracts. -/
def FullFamilyContract : Prop :=
  LocalFamilyContract.{uE, uM} ∧ CompactPairingContract.{uE, uM}

end ComplexManifold.PotentialCurrent
