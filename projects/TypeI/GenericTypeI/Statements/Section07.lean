module

public import GenericTypeI.Defs.TerminalKernels
public import GenericTypeI.Defs.Blackbox4Preview
public import DifferentialGeometry.Geometry.LieDerivative.Tensor
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Defs
public import DifferentialGeometry.Geometry.Metric.Pullback.Immersion
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.Defs
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Comparison.InjectivityRadius.Basic
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetric
public import DifferentialGeometry.Geometry.Operator.Hessian.Defs
public import DifferentialGeometry.Geometry.Operator.CovariantTensor
public import DifferentialGeometry.Geometry.Metric.Family.DualityDerivative
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Statement layer for Section 7 of `generic-type-i.tex`

This file states, as `def ...Statement : Prop` (not as axioms and not proved), the eight
manuscript results of Section 7 (*An entropy bound for the radius of an embedded cylindrical
chart*, lines 2567--3672), together with the geometric vocabulary they use:

* the round cylindrical model `Sec07CylModel = S²(√2) × ℝ` with metric `dx² + g_S`
  (`roundThreeCylinderShrinkerMetric`), potential `c + x²/4`, and the Gaussian probability
  `dμ = (4π)^{-1/2} e^{-x²/4} dx dV_{g_S}/(8π)`;
* a finite deck group `CylDeckGroup` acting by isometries and preserving the axial radius
  (`|Γ| = 1` or `2`), with `c_Γ = log 2 - log |Γ|`;
* an admissible cylindrical chart `Sec07CylChart`, i.e. a smooth immersion of an open neighbourhood
  of the axial domain `|x| ≤ s` whose fibres are exactly the deck orbits and whose metric and
  potential errors, summed over covariant derivatives of orders `0..j`, obey the Gaussian bound
  `exp((x²-s²)/16)` of `eq:proper-A-radius`;
* the chart radius `chartRadius`, the entropy drop `δ_i`, and the Gaussian radius `E_i`.

The statements use the terminal-kernel API of `GenericTypeI.Defs.TerminalKernels`
(`terminalWEntropy`, `entropyDeficitWith`, `terminalKernelPotential`) and DG's round-cylinder
model (`DifferentialGeometry.Geometry.roundThreeCylinderShrinkerMetric`).

## Sources
* Manuscript (`paper/generic-type-i.tex`), Section 7, lines 2567--3672.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set Topology
open DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open scoped ENNReal Topology BigOperators Manifold ContDiff

namespace GenericTypeI

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M]
variable [SigmaCompactSpace M] [T2Space M]
variable [CompactSpace M] [ConnectedSpace M]

local instance sec07LocalInst1 : MeasurableSpace M := borel M
local instance sec07LocalInst2 : BorelSpace M := ⟨rfl⟩

variable {T : ℝ} {hT : 0 < T}
variable {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
variable {K : M → ℝ → M → ℝ → ℝ}

/-! ## The round cylindrical model -/

/-- The product cover `S²(√2) × ℝ` of a three-dimensional round cylinder. -/
abbrev Sec07CylModel : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ

/-- The model space of `Sec07CylModel`, as used by DG's round-cylinder API. -/
abbrev CylSp : Type := ModelProd (EuclideanSpace ℝ (Fin 2)) ℝ

/-- The manifold model of `Sec07CylModel`. -/
abbrev CylModelI : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) CylSp :=
  (𝓡 2).prod 𝓘(ℝ, ℝ)

/-- The round cylindrical metric `dx² + g_S` with `g_S = 2 g_{S²(1)}`, i.e. DG's
`roundThreeCylinderShrinkerMetric`. -/
noncomputable def cylMetric : SmoothRiemannianMetric CylModelI Sec07CylModel :=
  DifferentialGeometry.Geometry.roundThreeCylinderShrinkerMetric

/-- The model potential `f̄ = c + x²/4` on the cylinder.  For the ordinary cylinder
`c = log 2`, and for a quotient of degree `q` the constant is `log 2 - log q`
(manuscript lines 2579--2582). -/
noncomputable def cylPotential (c : ℝ) : Sec07CylModel → ℝ :=
  fun p => c + p.2 ^ 2 / 4

/-- The central basepoint of the product cover. -/
noncomputable def cylBase : Sec07CylModel :=
  (⟨EuclideanSpace.single 0 1, by simp⟩, 0)

/-- The axial coordinate `x` of the product cover. -/
def cylAxial (p : Sec07CylModel) : ℝ := p.2

/-- The Gaussian probability `dμ = (4π)^{-1/2} e^{-x²/4} dx dV_{g_S}/(8π)` of lines
2570--2573, written as a density against the Riemannian volume of `cylMetric`. -/
noncomputable def cylDensity (p : Sec07CylModel) : ℝ :=
  (4 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.exp (-(p.2 ^ 2) / 4) / (8 * Real.pi)

/-- The model probability measure `μ` of lines 2570--2573. -/
noncomputable def cylMeasure :=
  (riemannianVolumeMeasure (I := CylModelI) (M := Sec07CylModel) cylMetric).withDensity
    (fun p => ENNReal.ofReal (cylDensity p))

/-- The Gaussian density is positive. -/
theorem cylDensity_pos (p : Sec07CylModel) : 0 < cylDensity p := by
  unfold cylDensity
  positivity

/-- The potential has the displayed value `c + x²/4`. -/
@[simp] theorem cylPotential_apply (c : ℝ) (p : Sec07CylModel) :
    cylPotential c p = c + p.2 ^ 2 / 4 := rfl

/-- The axial domain `D_s = {|x| ≤ s}` of the product cover. -/
def axialClosed (s : ℝ) : Set Sec07CylModel :=
  {p | |p.2| ≤ s}

/-- The level set `{|x| = r}` of the product cover. -/
def axialLevel (r : ℝ) : Set Sec07CylModel :=
  {p | |p.2| = r}

/-! ## Deck groups and admissible charts -/

/-- The three cylindrical quotients occurring in the manuscript. -/
inductive CylQuotientKind where
  | ordinary
  | antipodal
  | diagonal
  deriving DecidableEq

/-- A finite deck group of the cylindrical tangent.  The manuscript's three cases are
`|Γ| = 1` (ordinary cylinder) and `|Γ| = 2` (the two free involutions), with
`c_Γ = log 2 - log |Γ|` (lines 2579--2582). -/
structure CylDeckGroup where
  /-- Which of the three model quotients this deck group represents. -/
  kind : CylQuotientKind
  /-- The finite deck group. -/
  Γ : Type u
  [fintype : Fintype Γ]
  [group : Group Γ]
  [action : MulAction Γ Sec07CylModel]
  /-- Only the trivial group and the two free involutions occur. -/
  card_eq : Nat.card Γ = 1 ∨ Nat.card Γ = 2
  /-- The `kind` field is tied to the cardinality of the deck group. -/
  kind_card : (kind = CylQuotientKind.ordinary ∧ Nat.card Γ = 1) ∨
    ((kind = CylQuotientKind.antipodal ∨ kind = CylQuotientKind.diagonal) ∧
      Nat.card Γ = 2)
  /-- The action is free. -/
  free : ∀ (γ : Γ) (p : Sec07CylModel), γ • p = p → γ = 1
  /-- The action preserves the axial radius `|x|`. -/
  radius_invariant : ∀ (γ : Γ) (p : Sec07CylModel), |((γ • p).2)| = |p.2|
  /-- The action is by isometries of the round cylindrical metric. -/
  metric_isometry : ∀ (γ : Γ) (p : Sec07CylModel) (v w : TangentSpace CylModelI p),
    cylMetric.inner (γ • p)
        (mfderiv CylModelI CylModelI (fun q : Sec07CylModel => γ • q) p v)
        (mfderiv CylModelI CylModelI (fun q : Sec07CylModel => γ • q) p w) =
      cylMetric.inner p v w

namespace CylDeckGroup

/-- The constant `c_Γ = log 2 - log |Γ|` of the model potential. -/
noncomputable def c (G : CylDeckGroup.{u}) : ℝ :=
  Real.log 2 - Real.log (Nat.card G.Γ)

/-- The limiting cylindrical entropy `Θ = c_Γ - 1 = log(2/|Γ|) - 1` (line 2630). -/
noncomputable def theta (G : CylDeckGroup.{u}) : ℝ := G.c - 1

end CylDeckGroup

attribute [instance] CylDeckGroup.fintype CylDeckGroup.group CylDeckGroup.action

/-- The trivial deck group, i.e. the ordinary cylinder case. -/
def CylDeckGroup.trivial : CylDeckGroup where
  kind := CylQuotientKind.ordinary
  Γ := Unit
  fintype := inferInstance
  group := inferInstance
  action := inferInstance
  card_eq := Or.inl (by simp)
  kind_card := Or.inl ⟨rfl, by simp⟩
  free := by
    intro γ p _
    exact Subsingleton.elim γ 1
  radius_invariant := by
    intro γ p
    rw [Subsingleton.elim γ 1]
    rfl
  metric_isometry := by
    intro γ p v w
    rw [Subsingleton.elim γ 1]
    have hfun : (fun q : Sec07CylModel => (1 : Unit) • q) = id := by
      funext q
      exact one_smul Unit q
    rw [hfun, mfderiv_id]
    simp

/-- The antipodal quotient deck group `(p,x) ↦ (-p,x)` of DG's
`CylinderAntipodalQuotient`. -/
noncomputable def CylDeckGroup.antipodal : CylDeckGroup where
  kind := CylQuotientKind.antipodal
  Γ := DifferentialGeometry.Geometry.cylinderAntipodalGroup
  fintype := @Fintype.ofFinite _
    DifferentialGeometry.Geometry.cylinderAntipodalGroupFinite
  group := inferInstance
  action := DifferentialGeometry.Geometry.cylinderAntipodalGroupMulAction
  card_eq := Or.inr (by
    change Nat.card (Subgroup.zpowers
      DifferentialGeometry.Geometry.cylinderAntipodalDiffeomorph.toEquiv) = 2
    rw [Nat.card_zpowers]
    exact DifferentialGeometry.Geometry.cylinderAntipodalGroup_orderOf)
  kind_card := Or.inr ⟨Or.inl rfl, by
    change Nat.card (Subgroup.zpowers
      DifferentialGeometry.Geometry.cylinderAntipodalDiffeomorph.toEquiv) = 2
    rw [Nat.card_zpowers]
    exact DifferentialGeometry.Geometry.cylinderAntipodalGroup_orderOf⟩
  free := by
    intro γ p h
    rcases DifferentialGeometry.Geometry.cylinderAntipodalGroup_eq_one_or_generator γ with
      hγ | hγ
    · exact Subtype.ext hγ
    · exfalso
      have h' : γ.1 p = p := h
      have hp : DifferentialGeometry.Geometry.cylinderAntipodalDiffeomorph p = p := by
        rwa [hγ] at h'
      exact (DifferentialGeometry.Geometry.cylinderAntipodalDiffeomorph_fixed_point_free p) hp
  radius_invariant := by
    intro γ p
    rcases DifferentialGeometry.Geometry.cylinderAntipodalGroup_eq_one_or_generator γ with
      hγ | hγ
    · have h1 : γ = 1 := Subtype.ext hγ
      rw [h1]
      rw [one_smul]
    · have hdiff : (fun q : Sec07CylModel => γ • q) =
          DifferentialGeometry.Geometry.cylinderAntipodalDiffeomorph := by
        funext q
        change γ.1 q = _
        rw [hγ]
        rfl
      have hp : γ • p = DifferentialGeometry.Geometry.cylinderAntipodalDiffeomorph p :=
        congrFun hdiff p
      rw [hp]
      simp [DifferentialGeometry.Geometry.cylinderAntipodal,
        DifferentialGeometry.Geometry.cylinderAntipodalDiffeomorph_apply]
  metric_isometry := by
    intro γ p v w
    rcases DifferentialGeometry.Geometry.cylinderAntipodalGroup_eq_one_or_generator γ with
      hγ | hγ
    · have h1 : γ = 1 := Subtype.ext hγ
      rw [h1]
      change cylMetric.inner
        ((1 : DifferentialGeometry.Geometry.cylinderAntipodalGroup) • p)
        (mfderiv CylModelI CylModelI
          (fun q : Sec07CylModel =>
            (1 : DifferentialGeometry.Geometry.cylinderAntipodalGroup) • q) p v)
        (mfderiv CylModelI CylModelI
          (fun q : Sec07CylModel =>
            (1 : DifferentialGeometry.Geometry.cylinderAntipodalGroup) • q) p w) =
          cylMetric.inner p v w
      rw [one_smul]
      have hfun :
          (fun q : Sec07CylModel =>
            (1 : DifferentialGeometry.Geometry.cylinderAntipodalGroup) • q) = id := by
        funext q
        exact one_smul _ q
      rw [hfun, mfderiv_id]
      simp
    · have hdiff : (fun q : Sec07CylModel => γ • q) =
          DifferentialGeometry.Geometry.cylinderAntipodalDiffeomorph := by
        funext q
        change γ.1 q = _
        rw [hγ]
        rfl
      have hp : γ • p = DifferentialGeometry.Geometry.cylinderAntipodalDiffeomorph p :=
        congrFun hdiff p
      rw [hp, hdiff]
      have hmetric :=
        DifferentialGeometry.Geometry.cylinderAntipodalDiffeomorph_pullbackMetric
      have hinner := congrArg (fun g : SmoothRiemannianMetric CylModelI Sec07CylModel =>
        g.inner p v w) hmetric
      rw [Diffeomorph.pullbackMetric_inner] at hinner
      exact hinner

/-- The diagonal quotient deck group `(p,x) ↦ (-p,-x)` of DG's
`CylinderDiagonalQuotient`. -/
noncomputable def CylDeckGroup.diagonal : CylDeckGroup where
  kind := CylQuotientKind.diagonal
  Γ := DifferentialGeometry.Geometry.cylinderDiagonalGroup
  fintype := @Fintype.ofFinite _
    DifferentialGeometry.Geometry.cylinderDiagonalGroupFinite
  group := inferInstance
  action := DifferentialGeometry.Geometry.cylinderDiagonalGroupMulAction
  card_eq := Or.inr (by
    change Nat.card (Subgroup.zpowers
      DifferentialGeometry.Geometry.cylinderDiagonalDiffeomorph.toEquiv) = 2
    rw [Nat.card_zpowers]
    exact DifferentialGeometry.Geometry.cylinderDiagonalGroup_orderOf)
  kind_card := Or.inr ⟨Or.inr rfl, by
    change Nat.card (Subgroup.zpowers
      DifferentialGeometry.Geometry.cylinderDiagonalDiffeomorph.toEquiv) = 2
    rw [Nat.card_zpowers]
    exact DifferentialGeometry.Geometry.cylinderDiagonalGroup_orderOf⟩
  free := by
    intro γ p h
    rcases DifferentialGeometry.Geometry.cylinderDiagonalGroup_eq_one_or_generator γ with
      hγ | hγ
    · exact Subtype.ext hγ
    · exfalso
      have h' : γ.1 p = p := h
      have hp : DifferentialGeometry.Geometry.cylinderDiagonalDiffeomorph p = p := by
        rwa [hγ] at h'
      exact (DifferentialGeometry.Geometry.cylinderDiagonalDiffeomorph_fixed_point_free p) hp
  radius_invariant := by
    intro γ p
    rcases DifferentialGeometry.Geometry.cylinderDiagonalGroup_eq_one_or_generator γ with
      hγ | hγ
    · have h1 : γ = 1 := Subtype.ext hγ
      rw [h1]
      rw [one_smul]
    · have hdiff : (fun q : Sec07CylModel => γ • q) =
          DifferentialGeometry.Geometry.cylinderDiagonalDiffeomorph := by
        funext q
        change γ.1 q = _
        rw [hγ]
        rfl
      have hp : γ • p = DifferentialGeometry.Geometry.cylinderDiagonalDiffeomorph p :=
        congrFun hdiff p
      rw [hp]
      simp [DifferentialGeometry.Geometry.cylinderDiagonal,
        DifferentialGeometry.Geometry.cylinderDiagonalDiffeomorph_apply]
  metric_isometry := by
    intro γ p v w
    rcases DifferentialGeometry.Geometry.cylinderDiagonalGroup_eq_one_or_generator γ with
      hγ | hγ
    · have h1 : γ = 1 := Subtype.ext hγ
      rw [h1]
      change cylMetric.inner
        ((1 : DifferentialGeometry.Geometry.cylinderDiagonalGroup) • p)
        (mfderiv CylModelI CylModelI
          (fun q : Sec07CylModel =>
            (1 : DifferentialGeometry.Geometry.cylinderDiagonalGroup) • q) p v)
        (mfderiv CylModelI CylModelI
          (fun q : Sec07CylModel =>
            (1 : DifferentialGeometry.Geometry.cylinderDiagonalGroup) • q) p w) =
          cylMetric.inner p v w
      rw [one_smul]
      have hfun :
          (fun q : Sec07CylModel =>
            (1 : DifferentialGeometry.Geometry.cylinderDiagonalGroup) • q) = id := by
        funext q
        exact one_smul _ q
      rw [hfun, mfderiv_id]
      simp
    · have hdiff : (fun q : Sec07CylModel => γ • q) =
          DifferentialGeometry.Geometry.cylinderDiagonalDiffeomorph := by
        funext q
        change γ.1 q = _
        rw [hγ]
        rfl
      have hp : γ • p = DifferentialGeometry.Geometry.cylinderDiagonalDiffeomorph p :=
        congrFun hdiff p
      rw [hp, hdiff]
      have hmetric :=
        DifferentialGeometry.Geometry.cylinderDiagonalDiffeomorph_pullbackMetric
      have hinner := congrArg (fun g : SmoothRiemannianMetric CylModelI Sec07CylModel =>
        g.inner p v w) hmetric
      rw [Diffeomorph.pullbackMetric_inner] at hinner
      exact hinner

/-- Pull back a `(0,2)` tensor along a smooth map. -/
noncomputable def pullbackTensor02 {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I 1 N] {U : TopologicalSpace.Opens Sec07CylModel}
    (F : U → N) (T : Π y : N, Tensor0SBundle.Tensor0SSpace 2 I y) (p : U) :
    Tensor0SBundle.Tensor0SSpace 2 CylModelI p :=
  TensorLieDeriv.mpullbackTensor0S (I := CylModelI) (M := U) (I' := I) (M' := N) F T p

/-- The pullback metric `F^*g` of a chart, as a smooth Riemannian metric on the model domain. -/
noncomputable def chartPullbackMetric {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [T2Space N] {U : TopologicalSpace.Opens Sec07CylModel}
    (F : U → N) (g : SmoothRiemannianMetric I N)
    (hF : ContMDiff CylModelI I ∞ F)
    (himm : ∀ p, Function.Injective (mfderiv CylModelI I F p)) :
    SmoothRiemannianMetric CylModelI U :=
  g.pullback (I := CylModelI) F hF himm

/-- Iterated covariant derivatives of a smooth `(0,s)` tensor field, as smooth fields. -/
noncomputable def covJetField {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric I N) {s : ℕ}
    (T : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := N)
      (n := (∞ : WithTop ℕ∞)) s) :
    (k : ℕ) → Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := N)
      (n := (∞ : WithTop ℕ∞)) (s + k)
  | 0 => T
  | k + 1 => by
      have hreg := Tensor0SBundle.totalNabla0S_regularity (E := E) (H := H) (I := I) (M := N)
        (s + k) (DifferentialGeometry.Geometry.Curvature.metricCov (I := I) (M := N) g)
        (DifferentialGeometry.Geometry.Curvature.metricCov_smooth (I := I) (M := N) g)
        (covJetField g T k)
      exact Tensor0SBundle.totalNabla0S (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := N)
        (s + k) (DifferentialGeometry.Geometry.Curvature.metricCov (I := I) (M := N) g)
        (covJetField g T k) hreg

/-- The genuine covariant `C^k` norm `|∇^k T|_g` of a smooth tensor field. -/
noncomputable def covTensorJetNorm {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric I N) {s : ℕ}
    (T : Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := N)
      (n := (∞ : WithTop ℕ∞)) s) (k : ℕ) (x : N) : ℝ :=
  Real.sqrt (Tensor0SBundle.normSq0S (I := I) (M := N) g x (s + k)
    (covJetField (I := I) g T k x))

/-- The genuine covariant `C^k` norm `|∇^k f|_g` of a smooth scalar function. -/
noncomputable def scalarCovJetNorm {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric I N) (f : N → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (k : ℕ) (x : N) : ℝ :=
  covTensorJetNorm (I := I) g
    (Tensor0SBundle.Tensor0SField.fromScalarField (𝕜 := ℝ) (E := E) (H := H)
      (I := I) (M := N) (n := (∞ : WithTop ℕ∞)) f hf) k x

/-- The first covariant derivative of a scalar function as a one-form field. -/
noncomputable def dfField {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric I N) (f : N → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := N)
      (n := (∞ : WithTop ℕ∞)) 1 := by
  simpa using covJetField (I := I) g
    (Tensor0SBundle.Tensor0SField.fromScalarField (𝕜 := ℝ) (E := E) (H := H)
      (I := I) (M := N) (n := (∞ : WithTop ℕ∞)) f hf) 1

/-- The Hessian of a scalar function as a smooth `(0,2)` tensor field. -/
noncomputable def hessField {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric I N) (f : N → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := N)
      (n := (∞ : WithTop ℕ∞)) 2 := by
  simpa using covJetField (I := I) g (dfField (I := I) g f hf) 1

/-- The soliton defect as a smooth `(0,2)` tensor field. -/
noncomputable def defectField {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric I N) (f : N → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := N)
      (n := (∞ : WithTop ℕ∞)) 2 :=
  (1 / 2 : ℝ) • Tensor0SBundle.metricTensorField (I := I) (M := N) g -
    DifferentialGeometry.Geometry.Curvature.metricRicci (I := I) (M := N) g -
      hessField (I := I) g f hf

/-- The difference tensor field `h - gRef` of two smooth metrics. -/
noncomputable def metricDiffField {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] (h gRef : SmoothRiemannianMetric I N) :
    Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := N)
      (n := (∞ : WithTop ℕ∞)) 2 :=
  Tensor0SBundle.metricTensorField (I := I) (M := N) h -
    Tensor0SBundle.metricTensorField (I := I) (M := N) gRef

omit [CompleteSpace E] in
/-- Sanity: the difference tensor of a metric with itself is zero. -/
theorem metricDiffField_self {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] (g : SmoothRiemannianMetric I N) :
    metricDiffField (I := I) g g = 0 := by
  ext x
  simp [metricDiffField]

/-- The `C^j` metric error `[F^*g - ḡ]_j` of an admissible chart, as the sum of the
covariant-derivative norms of the difference tensor `F^*g - ḡ`. -/
noncomputable def metricJetError {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [T2Space N] {U : TopologicalSpace.Opens Sec07CylModel}
    (F : U → N) (g : SmoothRiemannianMetric I N)
    (hF : ContMDiff CylModelI I ∞ F)
    (himm : ∀ p, Function.Injective (mfderiv CylModelI I F p))
    (j : ℕ) (p : U) : ℝ :=
  Finset.sum (Finset.range (j + 1)) (fun a =>
    tensor02CovDerivNormWith (I := CylModelI) a
      (metricDiffField (I := CylModelI)
        (chartPullbackMetric F g hF himm) (cylMetric.restrictOpen U))
      (cylMetric.restrictOpen U) (cylMetric.restrictOpen U) p)
/-- The genuine covariant `[f]_j` of a smooth scalar function: the sum of `|∇^k f|_g` for
`k = 0,...,j`. -/
noncomputable def scalarJetNormAt {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N]
    (g : SmoothRiemannianMetric I N) (χ : N → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) (j : ℕ) (y0 : N) : ℝ :=
  Finset.sum (Finset.range (j + 1)) (fun m =>
    scalarCovJetNorm (I := I) g χ hf m y0)

/-- The `C^j` potential error `[F^*f - f̄]_j` of an admissible chart. -/
noncomputable def potentialJetError {N : Type*} [TopologicalSpace N]
    {U : TopologicalSpace.Opens Sec07CylModel}
    (F : U → N) (f : N → ℝ) (c : ℝ)
    (hχ : ContMDiff CylModelI 𝓘(ℝ, ℝ) ∞
      (fun q : U => f (F q) - cylPotential c (q : Sec07CylModel))) (j : ℕ) (p : U) : ℝ :=
  scalarJetNormAt (I := CylModelI) (N := U) (cylMetric.restrictOpen U)
    (fun q : U => f (F q) - cylPotential c (q : Sec07CylModel)) hχ j p

/-- The total chart error `[F^*g - ḡ]_j + [F^*f - f̄]_j` of `eq:proper-A-radius`. -/
noncomputable def chartError {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [T2Space N] {U : TopologicalSpace.Opens Sec07CylModel}
    (F : U → N) (g : SmoothRiemannianMetric I N) (f : N → ℝ) (c : ℝ)
    (hF : ContMDiff CylModelI I ∞ F)
    (himm : ∀ p, Function.Injective (mfderiv CylModelI I F p))
    (hχ : ContMDiff CylModelI 𝓘(ℝ, ℝ) ∞
      (fun q : U => f (F q) - cylPotential c (q : Sec07CylModel)))
    (j : ℕ) (p : U) : ℝ :=
  metricJetError (N := N) F g hF himm j p + potentialJetError (N := N) F f c hχ j p

/-- An admissible cylindrical chart of radius `s`: a smooth immersion of an open neighbourhood
of `D_s` whose fibres are exactly the deck orbits, and whose metric and potential errors obey
`[F^*g - ḡ]_j + [F^*f - f̄]_j ≤ exp((x²-s²)/16)` on `D_s` (lines 2586--2591). -/
structure Sec07CylChart (G : CylDeckGroup.{u}) {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [T2Space N]
    (g : SmoothRiemannianMetric I N) (f : N → ℝ) (j : ℕ) (s : ℝ) where
  /-- The model neighbourhood of the axial domain. -/
  U : TopologicalSpace.Opens Sec07CylModel
  /-- It contains the closed axial domain. -/
  contains : ∀ p : Sec07CylModel, |p.2| ≤ s → p ∈ U
  /-- The model neighbourhood is invariant under the deck group. -/
  invariant : ∀ (γ : G.Γ) {p : Sec07CylModel}, p ∈ U → γ • p ∈ U
  /-- The chart map. -/
  F : U → N
  /-- Smoothness of the chart map. -/
  hF : ContMDiff CylModelI I ∞ F
  /-- The chart is an immersion. -/
  himm : ∀ p, Function.Injective (mfderiv CylModelI I F p)
  /-- Smoothness of the chart potential error. -/
  hχ : ContMDiff CylModelI 𝓘(ℝ, ℝ) ∞
    (fun p : U => f (F p) - cylPotential G.c (p : Sec07CylModel))
  /-- The fibres are exactly the deck orbits: the map descends injectively to the quotient. -/
  fibers : ∀ p q : U, F p = F q ↔ ∃ γ : G.Γ, γ • (p : Sec07CylModel) = (q : Sec07CylModel)
  /-- The Gaussian chart error bound of `eq:proper-A-radius`. -/
  error_bound : ∀ p : U, |((p : Sec07CylModel).2)| ≤ s →
    chartError F g f G.c hF himm hχ j p ≤
      Real.exp ((((p : Sec07CylModel).2) ^ 2 - s ^ 2) / 16)

/-! ## Rescaled slices, entropy drop, and the chart radius -/

/-- The rescaled slice metric `g_i(-1) = lam^{-1} g(T-lam)`. -/
noncomputable def rescaledSliceMetric (lam : ℝ) : SmoothRiemannianMetric I M := by
  classical
  exact
    if h : 0 < lam then
      scaleMetric (lam⁻¹) (inv_pos.mpr h) (S.base.metric (T - lam))
    else S.base.metric 0

/-- The rescaled metric `g_i(-τ) = λ^{-1} g(T - λ τ)` at a backward time `τ > 0`, written as
`τ` times the metric at scale `λ τ`. -/
noncomputable def rescaledMetricAt (lam τ : ℝ) : SmoothRiemannianMetric I M := by
  classical
  exact
    if h : 0 < τ then
      scaleMetric τ h (rescaledSliceMetric (S := S) (T := T) (lam * τ))
    else rescaledSliceMetric (S := S) (T := T) lam

/-- The potential `f_i(-1)` of the terminal kernel on the rescaled slice. -/
noncomputable def rescaledSlicePotential (z : TerminalKernel S K) (lam : ℝ) : M → ℝ :=
  terminalKernelPotential (S := S) (K := K) z (T - lam)

/-- The density `K_i(-τ)` with respect to the rescaled metric `g_i(-τ)`. -/
noncomputable def rescaledKernelDensity (z : TerminalKernel S K) (lam τ : ℝ) (y : M) : ℝ :=
  lam * Real.sqrt lam * terminalKernelDensity (S := S) (K := K) z (T - lam * τ) y

/-- The entropy drop `δ_i = W_z(lam_i/2) - W_z(2lam_i)` of line 2603. -/
noncomputable def sec07EntropyDrop (z : TerminalKernel S K) (lam : ℝ) : ℝ :=
  terminalWEntropy (S := S) (K := K) z (lam / 2) -
    terminalWEntropy (S := S) (K := K) z (2 * lam)

/-- The Gaussian radius `E_i = 2 sqrt(log(1/δ_i))` of line 2604; the value at `δ_i = 0`
is not used because the theorem concludes `δ_i > 0` eventually. -/
noncomputable def entropyDropE (δ : ℝ) : ℝ :=
  2 * Real.sqrt (Real.log (1 / δ))

/-- The chart radius `A_i`, the supremum of radii `s` for which an admissible chart of order
`j` exists on the rescaled slice `g_i(-1)` (lines 2586--2593). -/
noncomputable def chartRadius (G : CylDeckGroup.{u}) (z : TerminalKernel S K)
    (lam : ℝ) (j : ℕ) : ℝ :=
  sSup {s : ℝ | 0 ≤ s ∧
    Nonempty (Sec07CylChart (I := I) (N := M) (H := H) G
      (rescaledSliceMetric (S := S) (T := T) lam)
      (rescaledSlicePotential (S := S) (K := K) z lam) j s)}

/-- A pointed model of the cylindrical tangent: the limit manifold is isometric to the
ordinary cylinder or one of the two DG quotient models, with the prescribed normalized
potential. -/
def IsCylindricalModel (G : CylDeckGroup.{u})
    (L : CheegerGromovCompactness.PointedRiemannianManifold.{u, uE, uH} (I := I))
    (fbar : L.M → ℝ) : Prop :=
  letI : TopologicalSpace L.M := L.topology
  letI : ChartedSpace H L.M := L.charted
  letI : IsManifold I ∞ L.M := L.smooth
  match G.kind with
  | CylQuotientKind.ordinary =>
      ∃ e : L.M ≃ₘ⟮I, CylModelI⟯ Sec07CylModel,
        Diffeomorph.pullbackMetricCross L.metric e.symm = cylMetric ∧
          (∀ x : L.M, fbar x = cylPotential G.c (e x)) ∧
            e L.basepoint = cylBase
  | CylQuotientKind.antipodal =>
      ∃ e : L.M ≃ₘ⟮I, CylModelI⟯ DifferentialGeometry.Geometry.CylinderAntipodalQuotient,
        Diffeomorph.pullbackMetricCross L.metric e.symm =
            DifferentialGeometry.Geometry.cylinderAntipodalQuotientMetric ∧
          (∀ x : L.M,
            fbar x = DifferentialGeometry.Geometry.cylinderAntipodalQuotientPotential (e x) -
              1 + G.c) ∧
            e L.basepoint = DifferentialGeometry.Geometry.cylinderAntipodalQuotientMap cylBase
  | CylQuotientKind.diagonal =>
      ∃ e : L.M ≃ₘ⟮I, CylModelI⟯ DifferentialGeometry.Geometry.CylinderDiagonalQuotient,
        Diffeomorph.pullbackMetricCross L.metric e.symm =
            DifferentialGeometry.Geometry.cylinderDiagonalQuotientMetric ∧
          (∀ x : L.M,
            fbar x = DifferentialGeometry.Geometry.cylinderDiagonalQuotientPotential (e x) -
              1 + G.c) ∧
            e L.basepoint = DifferentialGeometry.Geometry.cylinderDiagonalQuotientMap cylBase

/-- The pointed rescaled slice at scale `lam i`, with basepoint `x i`. -/
noncomputable def rescaledSlicePointedManifold (lam : ℝ) (x : M) :
    CheegerGromovCompactness.PointedRiemannianManifold.{u, uE, uH} (I := I) where
  M := M
  topology := inferInstance
  charted := inferInstance
  smooth := inferInstance
  sigmaCompact := inferInstance
  t2 := inferInstance
  t2TangentBundle := inferInstance
  basepoint := x
  metric := rescaledSliceMetric (S := S) (T := T) lam

/-- The sequence of pointed rescaled slices. -/
noncomputable def rescaledSlicePointedSeq (lam : ℕ → ℝ) (x : ℕ → M) :
    CheegerGromovCompactness.PointedRiemannianSeq.{u, uE, uH} (I := I) where
  obj i := rescaledSlicePointedManifold (S := S) (T := T) (lam i) (x i)

/-- `C^∞` convergence of the normalized potentials along the partial diffeomorphisms of a
pointed Riemannian convergence of the rescaled slices. -/
def PotentialConverges {L : CheegerGromovCompactness.PointedRiemannianManifold.{u, uE, uH}
    (I := I)} {lam : ℕ → ℝ} {x : ℕ → M} {subseq : ℕ → ℕ}
    (Φ : CheegerGromovCompactness.PointedRiemannianConvergenceMaps (I := I)
      (rescaledSlicePointedSeq (S := S) (T := T) lam x) L subseq)
    (φ : ℕ → M → ℝ) (fbar : L.M → ℝ) : Prop :=
  letI : TopologicalSpace L.M := L.topology
  letI : ChartedSpace H L.M := L.charted
  letI : IsManifold I ∞ L.M := L.smooth
  ∀ K : Set L.M, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ k0 : ℕ, ∀ k : ℕ, k0 ≤ k →
      letI : TopologicalSpace
        ((rescaledSlicePointedSeq (S := S) (T := T) lam x).obj (subseq k)).M :=
        ((rescaledSlicePointedSeq (S := S) (T := T) lam x).obj (subseq k)).topology
      letI : ChartedSpace H
        ((rescaledSlicePointedSeq (S := S) (T := T) lam x).obj (subseq k)).M :=
        ((rescaledSlicePointedSeq (S := S) (T := T) lam x).obj (subseq k)).charted
      letI : IsManifold I ∞
        ((rescaledSlicePointedSeq (S := S) (T := T) lam x).obj (subseq k)).M :=
        ((rescaledSlicePointedSeq (S := S) (T := T) lam x).obj (subseq k)).smooth
      K ⊆ (Φ.partialDiffeomorph k).source ∧
      ∀ y ∈ K,
        |φ (subseq k) ((Φ.partialDiffeomorph k) y) - fbar y| < ε

/-- The terminal kernel has a smooth cylindrical tangent on the scales `lam_i`: after passing
to a subsequence, the pointed rescaled slices converge in `C^∞` to one of the three round
cylinder models, and the normalized conjugate potentials converge on compact sets
(manuscript lines 2594--2597 and 3674--3680). -/
def HasSmoothCylindricalTangent (G : CylDeckGroup.{u}) (z : TerminalKernel S K)
    (lam : ℕ → ℝ) : Prop :=
  ∃ (x : ℕ → M)
      (L : CheegerGromovCompactness.PointedRiemannianManifold.{u, uE, uH} (I := I))
      (fbar : L.M → ℝ),
    IsCylindricalModel (I := I) (H := H) G L fbar ∧
      ∃ (subseq : ℕ → ℕ)
        (Φ : CheegerGromovCompactness.PointedRiemannianConvergenceMaps (I := I)
          (rescaledSlicePointedSeq (S := S) (T := T) lam x) L subseq),
        Nonempty (CheegerGromovCompactness.PointedRiemannianConverges (I := I)
          (rescaledSlicePointedSeq (S := S) (T := T) lam x) L subseq Φ) ∧
          PotentialConverges (I := I) (M := M) Φ
            (fun i y => terminalKernelPotential (S := S) (K := K) z (T - lam i) y) fbar


/-! ## The soliton defect and its jets -/

/-- The local-coordinate `C^j` jet norm of a `(0,s)`-tensor section at a point. -/
noncomputable def tensorSectionJetNormAt {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] (s : ℕ)
    (T : Π y : N, Tensor0SBundle.Tensor0SSpace s I y) (j : ℕ) (y0 : N) : ℝ :=
  Finset.sum (Finset.range (j + 1)) (fun m =>
    ‖iteratedFDerivWithin ℝ m
      (fun v : E => Tensor0SBundle.Tensor0SSpace.toModel
        (T ((extChartAt I y0).symm v)))
      (interior (extChartAt I y0).target) (extChartAt I y0 y0)‖)

/-- The single `k`-th local-coordinate jet seminorm of a tensor section. -/
noncomputable def tensorSectionJetAt {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] (s : ℕ)
    (T : Π y : N, Tensor0SBundle.Tensor0SSpace s I y) (k : ℕ) (y0 : N) : ℝ :=
  ‖iteratedFDerivWithin ℝ k
    (fun v : E => Tensor0SBundle.Tensor0SSpace.toModel
      (T ((extChartAt I y0).symm v)))
    (interior (extChartAt I y0).target) (extChartAt I y0 y0)‖

/-- The soliton defect `Φ = g/2 - Ric(g) - ∇² f` of a rescaled slice. -/
noncomputable def defectTensor (g : SmoothRiemannianMetric I M) (f : M → ℝ) (y : M) :
    Tensor0SBundle.Tensor0SSpace 2 I y :=
  (1 / 2 : ℝ) • Tensor0SBundle.metricTensorField (I := I) (M := M) g y -
    metricRicciAt (I := I) (M := M) g y - hessianTensorAt (I := I) (M := M) g f y

/-- The `C^k` norm of the soliton defect `|∇^k Φ|` at a point. -/
noncomputable def defectJetNorm (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (k : ℕ) (y : M) : ℝ :=
  covTensorJetNorm (I := I) (N := M) g (defectField (I := I) g f hf) k y

/-- The pullback of the defect to the model, extended by zero off the chart domain. -/
noncomputable def chartDefectAt {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [T2Space N] {U : TopologicalSpace.Opens Sec07CylModel}
    (F : U → N) (g : SmoothRiemannianMetric I N) (f : N → ℝ) (p : Sec07CylModel) :
    Tensor0SBundle.Tensor0SSpace 2 CylModelI p := by
  classical
  exact
    if hp : p ∈ U then
      pullbackTensor02 (I := I) (H := H) F
        (fun y => defectTensor (I := I) (M := N) g f y) ⟨p, hp⟩
    else 0

/-- The weighted `L²` norm of the pulled-back defect on the axial domain `|x| ≤ s` of a
chart.  The integral is against the model Gaussian `dμ`. -/
noncomputable def weightedDefectL2OnChart {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [T2Space N] {U : TopologicalSpace.Opens Sec07CylModel}
    (F : U → N) (g : SmoothRiemannianMetric I N) (f : N → ℝ) (s : ℝ) : ℝ :=
  Real.sqrt
    (∫ p : Sec07CylModel,
      if |p.2| ≤ s then
        Tensor0SBundle.normSq0S (I := CylModelI) (M := Sec07CylModel) cylMetric p 2
          (chartDefectAt (I := I) (H := H) F g f p)
      else 0
      ∂cylMeasure)

/-- The ambient `W`-neighbourhood in the slice of the image of the level `|x| = L-d`. -/
noncomputable def ambientCollar {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] {U : TopologicalSpace.Opens Sec07CylModel}
    (F : U → N) (g : SmoothRiemannianMetric I N) (L d W : ℝ) : Set N :=
  {y | ∃ p : U, |((p : Sec07CylModel).2)| = L - d ∧
    riemannianEDistOf (I := I) (M := N) g y (F p) ≤ ENNReal.ofReal W}


/-! ## The statements of Section 7 -/

/-- The pointwise bound on `|∇^k Φ|` in `lem:ambient-collar-phi`, with the signed axial
coordinate `X`.  The manuscript uses `X = |x|`; the statement below uses
`collarDefectBoundAbs`. -/
noncomputable def collarDefectBound (C A σ E L X : ℝ) : ℝ :=
  C * (1 + L) ^ A *
    Real.exp (-(1 - σ / 100) * E ^ 2 / 8 + X ^ 2 / 8 + C * (1 + X))

/-- The manuscript's pointwise collar bound with the axial variable entering through `|x|`
(`paper/generic-type-i.tex`, lines 2689--2701). -/
noncomputable def collarDefectBoundAbs (C A σ E L X : ℝ) : ℝ :=
  C * (1 + L) ^ A *
    Real.exp (-(1 - σ / 100) * E ^ 2 / 8 + X ^ 2 / 8 + C * (1 + |X|))

/-- `thm:proper-entropy-radius` (manuscript line 2636).  For every `0 < ε < 1` and every
`j ≥ 5`, the chart radius `A_i` is at least `(1-ε) E_i` for all sufficiently large scales,
where `E_i = 2 sqrt(log(1/δ_i))` and `δ_i = W_z(λ_i/2) - W_z(2λ_i)`; in particular
`δ_i > 0` eventually.  The assertion is stated for every deck group `Γ` of order one or two,
hence includes the ordinary cylinder and both projective-plane quotients. -/
def ThmProperEntropyRadiusStatement : Prop :=
  ∀ (ε : ℝ) (j : ℕ), 0 < ε → ε < 1 → 5 ≤ j →
  ∀ (z : TerminalKernel S K) (G : CylDeckGroup.{u}) (lam : ℕ → ℝ),
    IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    HasSmoothDensity (S := S) (K := K) z →
    (∀ i, 0 < lam i ∧ lam i < T) →
    Tendsto lam atTop (𝓝 0) →
    HasSmoothCylindricalTangent (S := S) (K := K) G z lam →
    ∃ i0 : ℕ, ∀ i : ℕ, i0 ≤ i →
      0 < sec07EntropyDrop (S := S) (K := K) z (lam i) ∧
      (1 - ε) * entropyDropE (sec07EntropyDrop (S := S) (K := K) z (lam i)) ≤
        chartRadius (S := S) (K := K) G z (lam i) j

/-- `lem:ambient-collar-phi` (manuscript line 2689).  On the inner portion `|x| ≤ L-d` of an
admissible chart of radius `L`, and on the closed ambient `W`-neighbourhood of the level
`|x| = L-d`, the defect jets obey the Gaussian bound displayed in the lemma with `X = |x|`,
and in particular are at most `exp(-σ L²/4)`.  The constants depend only on `d,W,σ,k` and the
flow. -/
def LemAmbientCollarPhiStatement : Prop :=
  ∀ (d W σ : ℝ) (k j : ℕ), 0 < d → 0 < W → 0 < σ → σ < 1 / 10 →
  5 ≤ j → k + 2 ≤ j →
  ∀ (z : TerminalKernel S K) (G : CylDeckGroup.{u}) (lam : ℕ → ℝ),
    IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    HasSmoothDensity (S := S) (K := K) z →
    (∀ i, 0 < lam i ∧ lam i < T) →
    Tendsto lam atTop (𝓝 0) →
    HasSmoothCylindricalTangent (S := S) (K := K) G z lam →
    (hfs : ∀ i : ℕ, ContMDiff I 𝓘(ℝ, ℝ) ∞
      (rescaledSlicePotential (S := S) (K := K) z (lam i))) →
    ∃ (C A : ℝ), 0 < C ∧ 0 ≤ A ∧
    ∀ (L : ℕ → ℝ), Tendsto L atTop atTop →
    (∀ i, L i ≤ (1 - 2 * σ) *
      entropyDropE (sec07EntropyDrop (S := S) (K := K) z (lam i))) →
    (F : ∀ i, Sec07CylChart (I := I) (N := M) (H := H) G
      (rescaledSliceMetric (S := S) (T := T) (lam i))
      (rescaledSlicePotential (S := S) (K := K) z (lam i)) j (L i)) →
    ∃ i0 : ℕ, ∀ i : ℕ, i0 ≤ i →
      let E := entropyDropE (sec07EntropyDrop (S := S) (K := K) z (lam i))
      (∀ p : (F i).U, |((p : Sec07CylModel).2)| ≤ L i - d →
        defectJetNorm (I := I) (M := M)
            (rescaledSliceMetric (S := S) (T := T) (lam i))
            (rescaledSlicePotential (S := S) (K := K) z (lam i)) (hfs i) k
            ((F i).F p) ≤
          collarDefectBoundAbs C A σ E (L i) (((p : Sec07CylModel).2)) ∧
        collarDefectBoundAbs C A σ E (L i) (((p : Sec07CylModel).2)) ≤
          Real.exp (-(σ * (L i) ^ 2) / 4)) ∧
      (∀ y : M, y ∈ ambientCollar (I := I) (N := M) (F i).F
          (rescaledSliceMetric (S := S) (T := T) (lam i)) (L i) d W →
        defectJetNorm (I := I) (M := M)
            (rescaledSliceMetric (S := S) (T := T) (lam i))
            (rescaledSlicePotential (S := S) (K := K) z (lam i)) (hfs i) k y ≤
          collarDefectBoundAbs C A σ E (L i) (L i) ∧
        collarDefectBoundAbs C A σ E (L i) (L i) ≤
          Real.exp (-(σ * (L i) ^ 2) / 4))


/-! ## Auxiliary quantitative predicates for the collar lemmas -/

/-- The `C^k` norm of the curvature jets at a point. -/
noncomputable def curvatureJetNorm (g : SmoothRiemannianMetric I M) (k : ℕ) (y : M) : ℝ :=
  covTensorJetNorm (I := I) (N := M) g
    (metricRm04 (I := I) (M := M) g) k y

/-- Quantitative comparability of the metric coefficients and their covariant derivatives,
with prescribed constants. -/
def MetricDerivBoundsOnWith (C : ℕ → ℝ) (gRef g : SmoothRiemannianMetric I M)
    (Ω : Set M) : Prop :=
  ∀ m : ℕ, 0 ≤ C m ∧ ∀ y ∈ Ω,
    metricCovDerivNorm (I := I) (M := M) m g gRef y ≤ C m

/-- Quantitative comparability of the metric coefficients and their covariant derivatives. -/
def MetricDerivBoundsOn (gRef g : SmoothRiemannianMetric I M) (Ω : Set M) : Prop :=
  ∃ C : ℕ → ℝ, MetricDerivBoundsOnWith (I := I) (M := M) C gRef g Ω

/-- Bounded geometry on a set: injectivity radius, curvature jets, and uniform
coefficient/inverse bounds relative to a reference metric. -/
def BoundedGeometryOnWith (C : ℕ → ℝ) (gRef g : SmoothRiemannianMetric I M) (Ω : Set M)
    (r Ccmp : ℝ) : Prop :=
  (∀ y ∈ Ω, ENNReal.ofReal r ≤
    DifferentialGeometry.Geometry.Riemannian.injRadius (I := I) (M := M) g y) ∧
    (∀ k : ℕ, 0 ≤ C k ∧ ∀ y ∈ Ω, curvatureJetNorm (I := I) (M := M) g k y ≤ C k) ∧
    MetricUniformEquivalentOn (I := I) (M := M) Ω gRef g Ccmp ∧
    MetricDerivBoundsOnWith (I := I) (M := M) C g gRef Ω

/-- Bounded geometry on a set: a uniform positive injectivity radius and uniform bounds for
every fixed number of curvature derivatives. -/
def BoundedGeometryOn (g : SmoothRiemannianMetric I M) (Ω : Set M) (r : ℝ) : Prop :=
  ∃ C : ℕ → ℝ, BoundedGeometryOnWith (I := I) (M := M) C g g Ω r 1

/-- The heat-jet bounds of `lem:buffered-collar-jets` (b). -/
def HeatJetsBounded (g : SmoothRiemannianMetric I M) (Kdens : M → ℝ)
    (Φ : Π y : M, Tensor0SBundle.Tensor0SSpace 2 I y) (Ω : Set M) (C : ℝ) : Prop :=
  (∀ y ∈ Ω, 0 < Kdens y ∧ Kdens y ≤ C) ∧
    (∀ y ∈ Ω,
      Real.sqrt (normGradSqFun (I := I) (M := M) g
        (fun y => Real.log (1 - Real.log (Kdens y / C))) y) ≤ C) ∧
    (∀ y ∈ Ω, tensorSectionJetNormAt (I := I) (N := M) 2
      (fun y => Real.sqrt (Kdens y) • Φ y) 2 y ≤ C)

/-- The coordinate mixed derivative `∂_τ^a D_x^b K` at a point. -/
noncomputable def heatDensityMixedJet {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] (K : ℝ → N → ℝ) (y : N) (a b : ℕ) (τ : ℝ) : ℝ :=
  ‖iteratedDeriv a (fun τ : ℝ =>
    iteratedFDerivWithin ℝ b
      (fun v : E => K τ ((extChartAt I y).symm v))
      (interior (extChartAt I y).target) (extChartAt I y y)) τ‖

/-- The full heat-jet bounds of `lem:buffered-collar-jets` (b), including the mixed
derivatives `∂_τ^a D_x^b K` and all fixed jets of `B = √K Φ`. -/
def HeatJetsBoundedFull {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] (g : ℝ → SmoothRiemannianMetric I N)
    (K : ℝ → N → ℝ) (Φ : ℝ → Π y : N, Tensor0SBundle.Tensor0SSpace 2 I y)
    (Ω : Set N) (Cmix : ℕ → ℕ → ℝ) (C h0 : ℝ) : Prop :=
  (∀ (τ : ℝ) (y : N), |τ - 1| ≤ h0 → y ∈ Ω →
    0 < K τ y ∧ K τ y ≤ C) ∧
  (∀ (τ : ℝ) (y : N), |τ - 1| ≤ h0 → y ∈ Ω →
    Real.sqrt (normGradSqFun (I := I) (M := N) (g τ)
      (fun y => Real.log (1 - Real.log (K τ y / C))) y) ≤ C) ∧
  (∀ (a b : ℕ), 0 ≤ Cmix a b) ∧
  (∀ (τ : ℝ) (y : N), |τ - 1| ≤ h0 → y ∈ Ω → ∀ a b : ℕ,
    |heatDensityMixedJet (I := I) (N := N) K y a b τ| ≤
      Cmix a b *
        (1 + Real.log (1 - Real.log (K τ y / C))) ^ (2 * a + b) * K τ y) ∧
  (∀ (τ : ℝ) (y : N), |τ - 1| ≤ h0 → y ∈ Ω → ∀ m : ℕ, m ≤ 2 →
    tensorSectionJetNormAt (I := I) (N := N) 2
      (fun y => Real.sqrt (K τ y) • Φ τ y) m y ≤ C)

/-- The weighted `L²` norm of the `C^k` defect jet on a material set `Ω`, against a prescribed
probability measure `ν` on the slice. -/
noncomputable def weightedDefectL2OnSet (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (Ω : Set M) (k : ℕ) (ν : Measure M) : ℝ := by
  classical
  exact Real.sqrt (∫ y : M, if y ∈ Ω then
    (covTensorJetNorm (I := I) (N := M) g
      (defectField (I := I) g f hf) k y) ^ 2 else 0 ∂ν)

/-- The weighted `L²` norm of the `C^k` defect jet over a model domain. -/
noncomputable def weightedChartDefectL2 {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] [T2Space N] {U : TopologicalSpace.Opens Sec07CylModel}
    (F : U → N) (g : SmoothRiemannianMetric I N) (f : N → ℝ) (Ω : Set Sec07CylModel)
    (k : ℕ) : ℝ := by
  classical
  exact Real.sqrt (∫ p : Sec07CylModel,
    if p ∈ Ω then
      (tensorSectionJetAt (I := CylModelI) (N := Sec07CylModel) 2
        (fun p => chartDefectAt (I := I) (H := H) F g f p) k p) ^ 2
    else 0 ∂cylMeasure)

/-! ## Model perturbations used in `lem:gaussian-inner-chart` -/

/-- The metric perturbation `h = G - ḡ` on the model. -/
noncomputable def modelMetricPerturbation (G : SmoothRiemannianMetric CylModelI Sec07CylModel)
    (p : Sec07CylModel) : Tensor0SBundle.Tensor0SSpace 2 CylModelI p :=
  Tensor0SBundle.metricTensorField (I := CylModelI) (M := Sec07CylModel) G p -
    Tensor0SBundle.metricTensorField (I := CylModelI) (M := Sec07CylModel) cylMetric p

/-- The metric perturbation `h = G - ḡ` as a smooth tensor field. -/
noncomputable def modelMetricPerturbationField
    (G : SmoothRiemannianMetric CylModelI Sec07CylModel) :
    Tensor0SBundle.Tensor0SField (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2) × ℝ)
      (H := CylSp) (I := CylModelI) (M := Sec07CylModel) (n := (∞ : WithTop ℕ∞)) 2 :=
  Tensor0SBundle.metricTensorField (I := CylModelI) (M := Sec07CylModel) G -
    Tensor0SBundle.metricTensorField (I := CylModelI) (M := Sec07CylModel) cylMetric

/-- The weighted divergence `div_f h` as a one-form on the model. -/
noncomputable def modelWeightedDivergence (G : SmoothRiemannianMetric CylModelI Sec07CylModel)
    (F : Sec07CylModel → ℝ) (p : Sec07CylModel) : Tensor0SBundle.Tensor0SSpace 1 CylModelI p :=
  DifferentialGeometry.RicciFlow.covDiv0SField (I := CylModelI) (M := Sec07CylModel)
      cylMetric (modelMetricPerturbationField G) p -
    (Tensor0SBundle.tensor0SCurry (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2) × ℝ)
      (H := CylSp) (I := CylModelI) (M := Sec07CylModel) 1 p
        (modelMetricPerturbationField G p))
      (gradientFun (I := CylModelI) (M := Sec07CylModel) cylMetric F p)

/-- The potential perturbation `χ = F - f̄` on the model. -/
noncomputable def modelPotentialError (F : Sec07CylModel → ℝ) (c : ℝ) (p : Sec07CylModel) : ℝ :=
  F p - cylPotential c p

/-- Smoothness of the model potential error. -/
theorem modelPotentialError_contMDiff
    (F : Sec07CylModel → ℝ) (c : ℝ) (hF : ContMDiff CylModelI 𝓘(ℝ, ℝ) ∞ F) :
    ContMDiff CylModelI 𝓘(ℝ, ℝ) ∞ (modelPotentialError F c) := by
  unfold modelPotentialError cylPotential
  exact hF.sub (contMDiff_const.add ((contMDiff_snd.pow 2).div_const 4))

/-- The soliton defect of a model pair `(G,F)`. -/
noncomputable def modelDefect (G : SmoothRiemannianMetric CylModelI Sec07CylModel)
    (F : Sec07CylModel → ℝ) (p : Sec07CylModel) : Tensor0SBundle.Tensor0SSpace 2 CylModelI p :=
  defectTensor (I := CylModelI) (M := Sec07CylModel) G F p

/-- The weighted `L²` norm of the model defect. -/
noncomputable def weightedL2ModelDefect (G : SmoothRiemannianMetric CylModelI Sec07CylModel)
    (F : Sec07CylModel → ℝ) : ℝ :=
  Real.sqrt (∫ p : Sec07CylModel,
    Tensor0SBundle.normSq0S (I := CylModelI) (M := Sec07CylModel) cylMetric p 2
      (modelDefect G F p) ∂cylMeasure)

/-- The `H¹(μ)` norm of the weighted divergence `div_f h`. -/
noncomputable def weightedH1ModelDivergence (G : SmoothRiemannianMetric CylModelI Sec07CylModel)
    (F : Sec07CylModel → ℝ) : ℝ :=
  Real.sqrt (∫ p : Sec07CylModel,
    (tensorSectionJetNormAt (I := CylModelI) (N := Sec07CylModel) 1
      (fun p => modelWeightedDivergence G F p) 1 p) ^ 2 ∂cylMeasure)

/-- The centre functional `B(h,χ) = 1/2 ∫ x (tr h / 2 - χ) dμ`. -/
noncomputable def modelCenterB (G : SmoothRiemannianMetric CylModelI Sec07CylModel)
    (F : Sec07CylModel → ℝ) (c : ℝ) : ℝ :=
  (1 / 2) * ∫ p : Sec07CylModel,
    p.2 * (metricTracePair0SAt (I := CylModelI) (M := Sec07CylModel) cylMetric
      (modelMetricPerturbation G p) / 2 - modelPotentialError F c p) ∂cylMeasure

/-- The quantity `E` of `lem:gaussian-inner-chart`. -/
noncomputable def gaussianInnerChartE (G : SmoothRiemannianMetric CylModelI Sec07CylModel)
    (F : Sec07CylModel → ℝ) (c : ℝ) : ℝ :=
  weightedL2ModelDefect G F + weightedH1ModelDivergence G F + |modelCenterB G F c|

/-- The total mass `V(G,F) = (4π)^{-3/2} ∫ e^{-F} dV_G` on the product cover. -/
noncomputable def modelMass (G : SmoothRiemannianMetric CylModelI Sec07CylModel)
    (F : Sec07CylModel → ℝ) : ℝ :=
  (4 * Real.pi) ^ (-(3 / 2 : ℝ)) *
    ∫ p : Sec07CylModel, Real.exp (-(F p))
      ∂(riemannianVolumeMeasure (I := CylModelI) (M := Sec07CylModel) G)

/-- The quotient-normalized total mass `V_Γ(G,F) = modelMass G F / |Γ|` on the quotient
`(S² × ℝ)/Γ` matching the quotient potential shift `Gq.c = log(2/|Γ|)`
(`paper/generic-type-i.tex`, lines 3770--3773). -/
noncomputable def modelMassQuot (Gq : CylDeckGroup.{u})
    (G : SmoothRiemannianMetric CylModelI Sec07CylModel) (F : Sec07CylModel → ℝ) : ℝ :=
  modelMass G F / (Nat.card Gq.Γ : ℝ)

/-- The model potential is compactly supported as a perturbation: it equals `f̄` off a compact
set. -/
def CompactSupportPotentialPerturbation (F : Sec07CylModel → ℝ) (c : ℝ) : Prop :=
  ∃ K : Set Sec07CylModel, IsCompact K ∧ ∀ p : Sec07CylModel, p ∉ K → F p = cylPotential c p

/-- The metric perturbation is compactly supported. -/
def CompactSupportMetricPerturbation (G : SmoothRiemannianMetric CylModelI Sec07CylModel) : Prop :=
  ∃ K : Set Sec07CylModel, IsCompact K ∧ ∀ p : Sec07CylModel, p ∉ K →
    Tensor0SBundle.metricTensorField (I := CylModelI) (M := Sec07CylModel) G p =
      Tensor0SBundle.metricTensorField (I := CylModelI) (M := Sec07CylModel) cylMetric p


/-- A chart with an exponential `C^k` error, used in `prop:fixed-collar-extension`. -/
structure ApproxCylChart (G : CylDeckGroup.{u}) {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
    (g : SmoothRiemannianMetric I N) (f : N → ℝ) (k : ℕ) (L D a d : ℝ) where
  U : TopologicalSpace.Opens Sec07CylModel
  contains : ∀ p : Sec07CylModel, |p.2| ≤ L + D → p ∈ U
  invariant : ∀ (γ : G.Γ) {p : Sec07CylModel}, p ∈ U → γ • p ∈ U
  F : U → N
  hF : ContMDiff CylModelI I ∞ F
  himm : ∀ p, Function.Injective (mfderiv CylModelI I F p)
  hχ : ContMDiff CylModelI 𝓘(ℝ, ℝ) ∞
    (fun p : U => f (F p) - cylPotential G.c (p : Sec07CylModel))
  fibers : ∀ p q : U, F p = F q ↔ ∃ γ : G.Γ, γ • (p : Sec07CylModel) = (q : Sec07CylModel)
  approx_error : ∀ p : U, |((p : Sec07CylModel).2)| ≤ L + D →
    chartError F g f G.c hF himm hχ k p ≤ Real.exp (-a * L)
  potential_exact : ∀ p : U, L - d ≤ |((p : Sec07CylModel).2)| →
    f (F p) = cylPotential G.c (p : Sec07CylModel)

/-- The material collar contains the inner chart image and the ambient `W`-collar. -/
def CollarContains {j : ℕ} (z : TerminalKernel S K) (G : CylDeckGroup.{u})
    (lam : ℕ → ℝ) (L : ℕ → ℝ)
    (F : ∀ i, Sec07CylChart (I := I) (N := M) (H := H) G
      (rescaledSliceMetric (S := S) (T := T) (lam i))
      (rescaledSlicePotential (S := S) (K := K) z (lam i)) j (L i))
    (Ω : Set M) (d W : ℝ) : Prop :=
  IsOpen Ω ∧
  (∀ (i : ℕ) (p : (F i).U), |((p : Sec07CylModel).2)| ≤ L i - d → (F i).F p ∈ Ω) ∧
    (∀ (i : ℕ) (y : M), y ∈ ambientCollar (I := I) (N := M) (F i).F
      (rescaledSliceMetric (S := S) (T := T) (lam i)) (L i) d W → y ∈ Ω) ∧
    Ω ⊆ ({y : M | ∃ (i : ℕ) (p : (F i).U), |((p : Sec07CylModel).2)| ≤ L i - d ∧
        riemannianEDistOf (I := I) (M := M)
          (rescaledSliceMetric (S := S) (T := T) (lam i)) y ((F i).F p) ≤
            ENNReal.ofReal 5} ∪
      {y : M | ∃ (i : ℕ) (p : (F i).U), |((p : Sec07CylModel).2)| = L i - d ∧
        riemannianEDistOf (I := I) (M := M)
          (rescaledSliceMetric (S := S) (T := T) (lam i)) y ((F i).F p) ≤
            ENNReal.ofReal (W + 5)})

/-- `lem:buffered-collar-jets` (manuscript line 2935).  On the buffered material collar the
rescaled geometries are uniformly controlled, the heat density has bounded jets, the weighted
defect obeys the Gaussian slice estimate, and the potential and its derivatives have polynomial
bounds.  Parts (a), (b) and the first assertion of (d) are stated without any relation between
`L_i` and `E_i`; only (c) and the final slice bound use that relation, as in lines 2936 and
2953.  The material set `Ω` is a fixed parameter of the statement. -/
def LemBufferedCollarJetsStatement : Prop :=
  ∀ (d W σ : ℝ) (j : ℕ), 0 < d → 0 < W → 0 < σ → σ < 1 / 10 → 5 ≤ j →
  ∀ (z : TerminalKernel S K) (G : CylDeckGroup.{u}) (lam : ℕ → ℝ) (L : ℕ → ℝ),
    IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    HasSmoothDensity (S := S) (K := K) z →
    (∀ i, 0 < lam i ∧ lam i < T) →
    Tendsto lam atTop (𝓝 0) →
    HasSmoothCylindricalTangent (S := S) (K := K) G z lam →
    (hfs : ∀ (i : ℕ) (τ : ℝ), ContMDiff I 𝓘(ℝ, ℝ) ∞
      (terminalKernelPotential (S := S) (K := K) z (T - lam i * τ))) →
    (hfs0 : ∀ i : ℕ, ContMDiff I 𝓘(ℝ, ℝ) ∞
      (rescaledSlicePotential (S := S) (K := K) z (lam i))) →
    Tendsto L atTop atTop →
    (F : ∀ i, Sec07CylChart (I := I) (N := M) (H := H) G
      (rescaledSliceMetric (S := S) (T := T) (lam i))
      (rescaledSlicePotential (S := S) (K := K) z (lam i)) j (L i)) →
    ∃ (Ω : Set M), CollarContains (S := S) (K := K) z G lam L F Ω d W ∧
    ∃ (h0 C A : ℝ) (Cmix : ℕ → ℕ → ℝ)
      (Ccurv Cmet Cw Aw Cpot Apot : ℕ → ℝ),
      0 < h0 ∧ 1 ≤ C ∧ 0 ≤ A ∧
      (∀ m : ℕ, 0 ≤ Ccurv m ∧ 0 ≤ Cmet m ∧ 0 ≤ Cw m ∧ 0 ≤ Aw m ∧
        0 ≤ Cpot m ∧ 0 ≤ Apot m) ∧
      (∀ a b : ℕ, 0 ≤ Cmix a b) ∧
      ∃ i0 : ℕ, ∀ i : ℕ, i0 ≤ i →
      let g₁ := rescaledSliceMetric (S := S) (T := T) (lam i)
      let f₁ := rescaledSlicePotential (S := S) (K := K) z (lam i)
      let E := entropyDropE (sec07EntropyDrop (S := S) (K := K) z (lam i))
      BoundedGeometryOnWith (I := I) (M := M) Ccurv g₁ g₁ Ω (1 / C) C ∧
      (∀ τ : ℝ, |τ - 1| ≤ 2 * h0 →
        MetricUniformEquivalentOn (I := I) (M := M) Ω g₁
          (rescaledMetricAt (S := S) (T := T) (lam i) τ) C ∧
        MetricDerivBoundsOnWith (I := I) (M := M) Cmet g₁
          (rescaledMetricAt (S := S) (T := T) (lam i) τ) Ω) ∧
      HeatJetsBoundedFull (I := I) (N := M)
        (fun τ : ℝ => rescaledMetricAt (S := S) (T := T) (lam i) τ)
        (fun τ y => rescaledKernelDensity (S := S) (K := K) z (lam i) τ y)
        (fun τ y => defectTensor (I := I) (M := M)
          (rescaledMetricAt (S := S) (T := T) (lam i) τ)
          (rescaledSlicePotential (S := S) (K := K) z (lam i * τ)) y) Ω Cmix C h0 ∧
      (∀ τ : ℝ, |τ - 1| ≤ h0 → ∀ m : ℕ, ∀ y ∈ Ω,
          scalarJetNormAt (I := I) (N := M)
            (rescaledMetricAt (S := S) (T := T) (lam i) τ)
            (terminalKernelPotential (S := S) (K := K) z (T - lam i * τ))
            (hfs i τ) m y ≤
            Cpot m * (1 + L i) ^ Apot m ∧
          defectJetNorm (I := I) (M := M)
            (rescaledMetricAt (S := S) (T := T) (lam i) τ)
            (terminalKernelPotential (S := S) (K := K) z (T - lam i * τ))
            (hfs i τ) m y ≤
            Cpot m * (1 + L i) ^ Apot m) ∧
      (∀ y ∈ Ω,
        |f₁ y| + Real.sqrt (normGradSqFun (I := I) (M := M) g₁ f₁ y) ≤
          C * (1 + L i) ^ 2) ∧
      ((∀ i : ℕ, L i ≤ (1 - 2 * σ) *
        entropyDropE (sec07EntropyDrop (S := S) (K := K) z (lam i))) →
        (∀ k : ℕ,
          weightedDefectL2OnSet (I := I) (M := M) g₁ f₁ (hfs0 i) Ω k
            (z.measureVal (T - lam i) : Measure M) ≤
          Cw k * (1 + L i) ^ Aw k *
            Real.exp (-(1 - σ / 100) * E ^ 2 / 8)))

/-- `prop:fixed-collar-extension` (manuscript line 3020).  Under the defect bound of
`lem:ambient-collar-phi`, an admissible chart extends to the prescribed quotient domain
`D_{L+D}^Γ` with an exponentially small `C^k` metric and potential error, and the extended
potential agrees exactly with `f̄` on the added collar. -/
def PropFixedCollarExtensionStatement : Prop :=
  ∀ (d D σ W : ℝ) (k j : ℕ),
    0 < d → 0 < D → 0 < σ → σ < 1 / 10 → 10 * (D + d + 5) < W → 5 ≤ j → k ≤ j →
  ∀ (z : TerminalKernel S K) (G : CylDeckGroup.{u}) (lam : ℕ → ℝ) (κ : ℝ),
    0 < κ →
    IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    HasSmoothDensity (S := S) (K := K) z →
    (∀ i, 0 < lam i ∧ lam i < T) →
    Tendsto lam atTop (𝓝 0) →
    HasSmoothCylindricalTangent (S := S) (K := K) G z lam →
    (hfs : ∀ i : ℕ, ContMDiff I 𝓘(ℝ, ℝ) ∞
      (rescaledSlicePotential (S := S) (K := K) z (lam i))) →
    ∃ a : ℝ, 0 < a ∧
    ∀ (L : ℕ → ℝ), Tendsto L atTop atTop →
    ∀ (F : ∀ i, Sec07CylChart (I := I) (N := M) (H := H) G
      (rescaledSliceMetric (S := S) (T := T) (lam i))
      (rescaledSlicePotential (S := S) (K := K) z (lam i)) j (L i)),
    (∀ (m : ℕ), ∃ Cm : ℝ, 0 ≤ Cm ∧ ∀ i : ℕ,
      (∀ p : (F i).U, |((p : Sec07CylModel).2)| ≤ L i - d →
        defectJetNorm (I := I) (M := M)
          (rescaledSliceMetric (S := S) (T := T) (lam i))
          (rescaledSlicePotential (S := S) (K := K) z (lam i)) (hfs i) m
          ((F i).F p) ≤
            Cm * Real.exp (-κ * (L i) ^ 2)) ∧
      (∀ y : M, y ∈ ambientCollar (I := I) (N := M) (F i).F
          (rescaledSliceMetric (S := S) (T := T) (lam i)) (L i) d W →
        defectJetNorm (I := I) (M := M)
          (rescaledSliceMetric (S := S) (T := T) (lam i))
          (rescaledSlicePotential (S := S) (K := K) z (lam i)) (hfs i) m y ≤
            Cm * Real.exp (-κ * (L i) ^ 2))) →
    ∃ i0 : ℕ, ∀ i : ℕ, i0 ≤ i →
      Nonempty (ApproxCylChart (I := I) (N := M) (H := H) G
        (rescaledSliceMetric (S := S) (T := T) (lam i))
        (rescaledSlicePotential (S := S) (K := K) z (lam i)) k (L i) D a d)

/-- `lem:extension-L2-defect` (manuscript line 3067).  The weighted `L²` norm of the defect
on the extended chart `D_{L+D}^Γ` of the single constructed extension chart `G_i` is at most
`exp(-(1+2σ)L²/8)`.  The pointwise defect bound is imposed on the whole axial domain
`|x| ≤ L+D`, because the manuscript restricts the true weighted estimate to the image of the
extension chart and the chart covers that domain (`paper/generic-type-i.tex:3067--3095`).
The incoming-chart clause of the manuscript is not a second, independent chart: it is the
same estimate on an inner subcylinder after increasing the incoming radius by the inner
margin `d`, so no unlinked chart family occurs here. -/
def LemExtensionL2DefectStatement : Prop :=
  ∀ (σ D a d c : ℝ) (j : ℕ),
    0 < σ → σ < 1 / 10 → 0 < D → 0 < a → 0 < d → 5 ≤ j →
  ∀ (z : TerminalKernel S K) (G : CylDeckGroup.{u}) (lam : ℕ → ℝ) (L : ℕ → ℝ),
    c = G.c →
    IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    HasSmoothDensity (S := S) (K := K) z →
    (∀ i, 0 < lam i ∧ lam i < T) →
    Tendsto lam atTop (𝓝 0) →
    HasSmoothCylindricalTangent (S := S) (K := K) G z lam →
    (hfs : ∀ i : ℕ, ContMDiff I 𝓘(ℝ, ℝ) ∞
      (rescaledSlicePotential (S := S) (K := K) z (lam i))) →
    Tendsto L atTop atTop →
    (∀ i, L i ≤ (1 - 2 * σ) *
      entropyDropE (sec07EntropyDrop (S := S) (K := K) z (lam i))) →
    (F : ∀ i, ApproxCylChart (I := I) (N := M) (H := H) G
      (rescaledSliceMetric (S := S) (T := T) (lam i))
      (rescaledSlicePotential (S := S) (K := K) z (lam i)) j (L i) D a d) →
    (∀ i : ℕ, ∀ p : (F i).U, |((p : Sec07CylModel).2)| ≤ L i + D →
      defectJetNorm (I := I) (M := M)
        (rescaledSliceMetric (S := S) (T := T) (lam i))
        (rescaledSlicePotential (S := S) (K := K) z (lam i)) (hfs i) 0
        ((F i).F p) ≤
          Real.exp (-(1 + 2 * σ) * (L i) ^ 2 / 8)) →
    ∃ i0 : ℕ, ∀ i : ℕ, i0 ≤ i →
      weightedChartDefectL2 (I := I) (N := M) (H := H) (F i).F
        (rescaledSliceMetric (S := S) (T := T) (lam i))
        (rescaledSlicePotential (S := S) (K := K) z (lam i))
        (axialClosed (L i + D)) 0 ≤
          Real.exp (-(1 + 2 * σ) * (L i) ^ 2 / 8)

/-- `lem:gaussian-inner-chart` (manuscript line 3099).  Gaussian bounds on the defect, weighted
divergence and centre, together with the mass normalization, recover an inner chart of radius
`T` with the model error `exp((b²-T²)/16)`. -/
def LemGaussianInnerChartStatement : Prop :=
  ∀ (j k : ℕ) (D d c : ℝ) (G : CylDeckGroup.{u}),
    0 ≤ j → max 1 (2 * j) ≤ k → 0 < d → d < D → c = G.c →
  ∀ (Gm : SmoothRiemannianMetric CylModelI Sec07CylModel) (F : Sec07CylModel → ℝ)
    (hF : ContMDiff CylModelI 𝓘(ℝ, ℝ) ∞ F),
    CompactSupportMetricPerturbation Gm →
    CompactSupportPotentialPerturbation F c →
    (∀ (γ : G.Γ) (p : Sec07CylModel) (v w : TangentSpace CylModelI p),
      modelMetricPerturbation Gm (γ • p)
        (fun i : Fin 2 => if i = 0
          then mfderiv CylModelI CylModelI (fun q : Sec07CylModel => γ • q) p v
          else mfderiv CylModelI CylModelI (fun q : Sec07CylModel => γ • q) p w) =
        modelMetricPerturbation Gm p (fun i : Fin 2 => if i = 0 then v else w)) →
    (∀ (γ : G.Γ) (p : Sec07CylModel), modelPotentialError F c (γ • p) =
      modelPotentialError F c p) →
    ∃ δ0 Cjet Ajet CE AE CV AV L0 : ℝ,
      0 < δ0 ∧ 0 ≤ Cjet ∧ 0 ≤ Ajet ∧ 0 ≤ CE ∧ 0 ≤ AE ∧
        0 ≤ CV ∧ 0 ≤ AV ∧
      ∀ (L : ℝ), L0 ≤ L → 0 < L →
        (∀ p : Sec07CylModel,
          tensorSectionJetNormAt (I := CylModelI) (N := Sec07CylModel) 2
            (fun p => modelMetricPerturbation Gm p) 2 p ≤ δ0 ∧
          scalarJetNormAt (I := CylModelI) (N := Sec07CylModel) cylMetric
            (modelPotentialError F c)
            (modelPotentialError_contMDiff F c hF) 2 p ≤ δ0) →
        (∀ p : Sec07CylModel, p.2 ^ 2 + 4 * c ≤ ((L + d) + 1 / L) ^ 2 →
          tensorSectionJetNormAt (I := CylModelI) (N := Sec07CylModel) 2
            (fun p => modelMetricPerturbation Gm p) k p +
          scalarJetNormAt (I := CylModelI) (N := Sec07CylModel) cylMetric
            (modelPotentialError F c)
            (modelPotentialError_contMDiff F c hF) k p ≤
            Cjet * L ^ Ajet) →
        (gaussianInnerChartE Gm F c ≤
          CE * L ^ AE * Real.exp (-(L + D) ^ 2 / 8)) →
        (|modelMassQuot G Gm F - 1| ≤
          CV * L ^ AV * Real.exp (-(L + D) ^ 2 / 16)) →
        ∀ p : Sec07CylModel, p.2 ^ 2 + 4 * c ≤ (L + d) ^ 2 →
          tensorSectionJetNormAt (I := CylModelI) (N := Sec07CylModel) 2
            (fun p => modelMetricPerturbation Gm p) j p +
          scalarJetNormAt (I := CylModelI) (N := Sec07CylModel) cylMetric
            (modelPotentialError F c)
            (modelPotentialError_contMDiff F c hF) j p ≤
            Real.exp (((p.2 ^ 2 + 4 * c) - (L + d) ^ 2) / 16)

/-- The unnumbered theorem "Entropy drop on a shorter window" (manuscript line 3394).  For each
fixed `0 < b ≤ log 2`, the radius `A_i` dominates `(1-ε) E_i(b)` where
`E_i(b) = 2 sqrt(log(1/d_i))` and `d_i = W_z(e^{-b}λ_i) - W_z(e^{b}λ_i)`. -/
def Sec07EntropyDropShorterWindowStatement : Prop :=
  ∀ (ε b : ℝ) (j : ℕ), 0 < ε → ε < 1 → 0 < b → b ≤ Real.log 2 → 5 ≤ j →
  ∀ (z : TerminalKernel S K) (G : CylDeckGroup.{u}) (lam : ℕ → ℝ),
    IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    HasSmoothDensity (S := S) (K := K) z →
    (∀ i, 0 < lam i ∧ lam i < T) →
    Tendsto lam atTop (𝓝 0) →
    HasSmoothCylindricalTangent (S := S) (K := K) G z lam →
    ∃ i0 : ℕ, ∀ i : ℕ, i0 ≤ i →
      let d := terminalWEntropy (S := S) (K := K) z (Real.exp (-b) * lam i) -
        terminalWEntropy (S := S) (K := K) z (Real.exp b * lam i)
      0 < d ∧
      (1 - ε) * (2 * Real.sqrt (Real.log (1 / d))) ≤
        chartRadius (S := S) (K := K) G z (lam i) j

/-- `prop:instant-radius` (manuscript line 3594).  With
`I_i = ∫ |Φ(g_i(-1), f_i(-1))|² dν_{i;-1}` and
`E_{I,i} = 2 sqrt(max 0 (log(1/I_i)))`, one has `I_i > 0` and `A_i ≥ (1-ε) E_{I,i}` for every
`ε > 0` and all sufficiently large `i`. -/
def PropInstantRadiusStatement : Prop :=
  ∀ (ε : ℝ) (j : ℕ), 0 < ε → 5 ≤ j →
  ∀ (z : TerminalKernel S K) (G : CylDeckGroup.{u}) (lam : ℕ → ℝ),
    IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    HasSmoothDensity (S := S) (K := K) z →
    (∀ i, 0 < lam i ∧ lam i < T) →
    Tendsto lam atTop (𝓝 0) →
    HasSmoothCylindricalTangent (S := S) (K := K) G z lam →
    ∃ i0 : ℕ, ∀ i : ℕ, i0 ≤ i →
      let I := solitonDefect (S := S) (K := K) z (Real.log (1 / lam i))
      let EI := 2 * Real.sqrt (max 0 (Real.log (1 / I)))
      0 < I ∧ (1 - ε) * EI ≤ chartRadius (S := S) (K := K) G z (lam i) j

end GenericTypeI
