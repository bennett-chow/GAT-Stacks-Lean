module

public import GenericTypeI.Statements.Section07
public import DifferentialGeometry.Geometry.Operator.Laplacian.Rough.Defs

/-!
# Statement layer for Section 8 of `generic-type-i.tex`

This file states, as `def ...Statement : Prop` (not as axioms and not proved), the seven
manuscript results of Section 8 (*The quadratic cylindrical mode at a terminal kernel*, lines
3673--4645), on top of the Section 7 vocabulary in `GenericTypeI.Statements.Section07`.

The localized quadratic mode `u(s)` is defined from the cutoff pair
`ξ_s(f) = ξ(f / log s)` and the component `U_s` of `{f < c₂ log s}` carrying more than half of
the kernel probability, exactly as in lines 3673--3692.  The model part is evaluated on the
probability-normalized product cover, where `f̄ - c_Γ = x²/4`.

## Sources
* Manuscript (`paper/generic-type-i.tex`), Section 8, lines 3673--4645.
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
open DifferentialGeometry.TensorMetric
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

local instance sec08LocalInst1 : MeasurableSpace M := borel M
local instance sec08LocalInst2 : BorelSpace M := ⟨rfl⟩

variable {T : ℝ} {hT : 0 < T}
variable {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
variable {K : M → ℝ → M → ℝ → ℝ}

/-! ## The sliced terminal data at `s = -log(T-t)` -/

/-- The terminal potential on the slice at `t = T - e^{-s}`. -/
noncomputable def slicePotential (z : TerminalKernel S K) (s : ℝ) : M → ℝ :=
  terminalKernelPotential (S := S) (K := K) z (T - Real.exp (-s))

/-- The rescaled metric on the slice at `t = T - e^{-s}`. -/
noncomputable def sliceMetric (s : ℝ) : SmoothRiemannianMetric I M :=
  rescaledSliceMetric (S := S) (T := T) (Real.exp (-s))

/-- The carrier measure `ν_s` of the terminal kernel. -/
noncomputable def sliceMeasure (z : TerminalKernel S K) (s : ℝ) : Measure M :=
  (z.measureVal (T - Real.exp (-s)) : Measure M)

/-- The entropy deficit `D(s) = Θ - W_z(e^{-s})` with the cylindrical
`Θ = c_Γ - 1 = log(2/|Γ|) - 1`. -/
noncomputable def properD (G : CylDeckGroup.{u}) (z : TerminalKernel S K) (s : ℝ) : ℝ :=
  G.theta - terminalWEntropy (S := S) (K := K) z (Real.exp (-s))

/-- `Δ(s) = D(s - log 2) - D(s + log 2)` (line 3677). -/
noncomputable def properDelta (G : CylDeckGroup.{u}) (z : TerminalKernel S K) (s : ℝ) : ℝ :=
  properD (S := S) (K := K) G z (s - Real.log 2) -
    properD (S := S) (K := K) G z (s + Real.log 2)

/-- `E(s) = 2 sqrt(log(1/Δ(s)))` (line 3678). -/
noncomputable def properE (G : CylDeckGroup.{u}) (z : TerminalKernel S K) (s : ℝ) : ℝ :=
  2 * Real.sqrt (Real.log (1 / properDelta (S := S) (K := K) G z s))

/-- The fixed smooth cutoff `ξ` of lines 3688--3691: one below `c₁` and zero at and above
`c₂`. -/
noncomputable def properCutoff (c₁ c₂ : ℝ) (t : ℝ) : ℝ :=
  1 - Real.smoothTransition ((t - c₁) / (c₂ - c₁))

/-- The cutoff `ξ` is one below `c₁`. -/
theorem properCutoff_eq_one {c₁ c₂ t : ℝ} (h : c₁ < c₂) (ht : t ≤ c₁) :
    properCutoff c₁ c₂ t = 1 := by
  unfold properCutoff
  have hden : 0 < c₂ - c₁ := sub_pos.mpr h
  have hq : (t - c₁) / (c₂ - c₁) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hden.le
  rw [Real.smoothTransition.zero_of_nonpos hq]
  ring

/-- The cutoff `ξ` is zero at and above `c₂`. -/
theorem properCutoff_eq_zero {c₁ c₂ t : ℝ} (h : c₁ < c₂) (ht : c₂ ≤ t) :
    properCutoff c₁ c₂ t = 0 := by
  unfold properCutoff
  have hden : 0 < c₂ - c₁ := sub_pos.mpr h
  have hq : 1 ≤ (t - c₁) / (c₂ - c₁) := by
    rw [le_div_iff₀ hden]
    linarith
  rw [Real.smoothTransition.one_of_one_le hq]
  ring

/-- The sublevel set `{f < c₂ log s}`. -/
def momentSublevel (z : TerminalKernel S K) (s c₂ : ℝ) : Set M :=
  {y : M | slicePotential (S := S) (K := K) z s y < c₂ * Real.log s}

/-- A distinguished component of `{f < c₂ log s}`: a maximal connected subset carrying more
than half of the kernel probability. -/
def IsMomentComponent (z : TerminalKernel S K) (s _c₁ c₂ : ℝ) (U : Set M) : Prop :=
  IsConnected U ∧
    U ⊆ momentSublevel (S := S) (K := K) z s c₂ ∧
    (1 / 2 : ℝ) < (sliceMeasure (S := S) (K := K) z s U).toReal ∧
    (∀ V : Set M, U ⊆ V → IsConnected V →
      V ⊆ momentSublevel (S := S) (K := K) z s c₂ →
        (1 / 2 : ℝ) < (sliceMeasure (S := S) (K := K) z s V).toReal → V = U)

attribute [local instance] Classical.propDecidable

/-- The distinguished component `U_s` carrying more than half of the kernel probability.  On
the tail where `lem:moment-domain` applies it is the unique component of
`IsMomentComponent`. -/
noncomputable def momentComponent (z : TerminalKernel S K) (s c₁ c₂ : ℝ) : Set M := by
  classical
  exact
    if h : ∃ U : Set M, IsMomentComponent (S := S) (K := K) z s c₁ c₂ U then
      Classical.choose h
    else ∅

/-- The scalar `y = f - c_Γ` of the moment. -/
noncomputable def momentY (G : CylDeckGroup.{u}) (f : M → ℝ) (y : M) : ℝ :=
  f y - G.c

/-- The scalar `b` of lines 3687--3688. -/
noncomputable def momentB (G : CylDeckGroup.{u}) (z : TerminalKernel S K) (s : ℝ)
    (y : M) : ℝ :=
  let g := sliceMetric (S := S) (T := T) s
  let f := slicePotential (S := S) (K := K) z s
  let yv := momentY G f y
  (2 * yv + 2) * metricScalarAt (I := I) (M := M) g y +
    2 * yv * normGradSqFun (I := I) (M := M) g f y +
      2 * yv ^ 2 - 2 * yv - 2

/-- The model contribution `∫_Z ξ_s(f̄) 4 (f̄ - c_Γ)² dμ` of the moment. -/
noncomputable def momentModelIntegral (G : CylDeckGroup.{u}) (s : ℝ) : ℝ :=
  ∫ p : Sec07CylModel,
    properCutoff 2 3 (cylPotential G.c p / Real.log s) *
      4 * (cylPotential G.c p - G.c) ^ 2 ∂cylMeasure

/-- The localized quadratic moment `u(s)` of lines 3687--3691. -/
noncomputable def properU (G : CylDeckGroup.{u}) (z : TerminalKernel S K) (s : ℝ) : ℝ := by
  classical
  exact (1 / 8) * ((∫ y : M, if y ∈ momentComponent (S := S) (K := K) z s 2 3 then
      properCutoff 2 3 (slicePotential (S := S) (K := K) z s y / Real.log s) *
        momentB (S := S) (K := K) G z s y
    else 0 ∂(sliceMeasure (S := S) (K := K) z s)) -
      momentModelIntegral G s)

/-- `df ⊗ df` as the pullback of the Euclidean metric on `ℝ` along `f`. -/
noncomputable def tensorDfSq (f : M → ℝ) (y : M) :
    Tensor0SBundle.Tensor0SSpace 2 I y :=
  TensorLieDeriv.mpullbackTensor0S (I := I) (M := M) (I' := 𝓘(ℝ, ℝ)) (M' := ℝ) f
    (fun t => Tensor0SBundle.metricTensorField (I := 𝓘(ℝ, ℝ)) (M := ℝ)
      (euclideanMetric (E := ℝ)) t) y

/-- The physical tensor `J` of the first variation of `8u` (lines 3985--3990). -/
noncomputable def properJ (G : CylDeckGroup.{u}) (z : TerminalKernel S K) (s : ℝ) :
    Π y : M, Tensor0SBundle.Tensor0SSpace 2 I y := fun y =>
  let g := sliceMetric (S := S) (T := T) s
  let f := slicePotential (S := S) (K := K) z s
  let yv := momentY G f y
  let R := metricScalarAt (I := I) (M := M) g y
  let gradsq := normGradSqFun (I := I) (M := M) g f y
  (4 * yv) • defectTensor (I := I) (M := M) g f y -
    (4 : ℝ) • metricRicciAt (I := I) (M := M) g y -
      (4 : ℝ) • tensorDfSq (I := I) (M := M) f y +
        (2 * R + 2 * gradsq + 2 * yv - 2) •
          Tensor0SBundle.metricTensorField (I := I) (M := M) g y

/-- The cutoff `ξ_s` evaluated at the physical potential and extended by zero off the
distinguished component. -/
noncomputable def properXi (z : TerminalKernel S K) (s : ℝ) (y : M) : ℝ :=
  if y ∈ momentComponent (S := S) (K := K) z s 2 3 then
    properCutoff 2 3 (slicePotential (S := S) (K := K) z s y / Real.log s)
  else 0

/-- The localized tensor `ξ_s J`. -/
noncomputable def properXiJ (G : CylDeckGroup.{u}) (z : TerminalKernel S K) (s : ℝ) :
    Π y : M, Tensor0SBundle.Tensor0SSpace 2 I y := fun y =>
  properXi (S := S) (K := K) z s y • properJ (S := S) (K := K) G z s y

/-- The integrand `‖Φ(v) + ξ_v J(v)/(8v²)‖²` of `prop:integrated-slow-defect`. -/
noncomputable def slowDefectIntegrand (G : CylDeckGroup.{u}) (z : TerminalKernel S K)
    (v : ℝ) : ℝ :=
  ∫ y : M,
    Tensor0SBundle.normSq0S (I := I) (M := M) (sliceMetric (S := S) (T := T) v) y 2
      (defectTensor (I := I) (M := M) (sliceMetric (S := S) (T := T) v)
          (slicePotential (S := S) (K := K) z v) y +
        (1 / (8 * v ^ 2)) • properXiJ (S := S) (K := K) G z v y)
    ∂(sliceMeasure (S := S) (K := K) z v)


/-! ## The quadratic cylindrical mode on the model -/

/-- The function `H = x² - 2` of the quadratic mode. -/
noncomputable def modelH (p : Sec07CylModel) : ℝ := p.2 ^ 2 - 2

/-- The spherical part `g_S` of the model metric, as a `(0,2)` tensor. -/
noncomputable def modelSphereTensor (p : Sec07CylModel) :
    Tensor0SBundle.Tensor0SSpace 2 CylModelI p :=
  Tensor0SBundle.metricTensorField (I := CylModelI) (M := Sec07CylModel) cylMetric p -
    tensorDfSq (I := CylModelI) (M := Sec07CylModel) (fun p : Sec07CylModel => p.2) p

/-- The quadratic Jacobi field `K = H g_S`. -/
noncomputable def modelK (p : Sec07CylModel) :
    Tensor0SBundle.Tensor0SSpace 2 CylModelI p :=
  modelH p • modelSphereTensor p

/-- The residual metric perturbation `ζ = h - a K`. -/
noncomputable def modelZeta (G : SmoothRiemannianMetric CylModelI Sec07CylModel) (a : ℝ)
    (p : Sec07CylModel) : Tensor0SBundle.Tensor0SSpace 2 CylModelI p :=
  modelMetricPerturbation G p - a • modelK p

/-- The residual potential `q = χ - a H`. -/
noncomputable def modelQ (F : Sec07CylModel → ℝ) (c a : ℝ) (p : Sec07CylModel) : ℝ :=
  modelPotentialError F c p - a * modelH p

/-- The `H²` norm of a tensor perturbation. -/
noncomputable def modelH2Tensor
    (T : Π p : Sec07CylModel, Tensor0SBundle.Tensor0SSpace 2 CylModelI p) : ℝ :=
  Real.sqrt (∫ p : Sec07CylModel,
    (tensorSectionJetNormAt (I := CylModelI) (N := Sec07CylModel) 2 T 2 p) ^ 2 ∂cylMeasure)

/-- Smoothness of `H = x² - 2`. -/
theorem modelH_contMDiff : ContMDiff CylModelI 𝓘(ℝ, ℝ) ∞ modelH := by
  unfold modelH
  exact (contMDiff_snd.pow 2).sub contMDiff_const

/-- The `H²` norm of a scalar perturbation. -/
noncomputable def modelH2Scalar (q : Sec07CylModel → ℝ)
    (hq : ContMDiff CylModelI 𝓘(ℝ, ℝ) ∞ q) : ℝ :=
  Real.sqrt (∫ p : Sec07CylModel,
    (scalarJetNormAt (I := CylModelI) (N := Sec07CylModel) cylMetric q hq 2 p) ^ 2 ∂cylMeasure)

/-- The residual norm `N = ‖ζ‖_{H²} + ‖q‖_{H²}`. -/
noncomputable def modelN (G : SmoothRiemannianMetric CylModelI Sec07CylModel)
    (F : Sec07CylModel → ℝ) (c a : ℝ)
    (hF : ContMDiff CylModelI 𝓘(ℝ, ℝ) ∞ F) : ℝ :=
  modelH2Tensor (modelZeta G a) +
    modelH2Scalar (modelQ F c a) (by
      unfold modelQ
      exact (modelPotentialError_contMDiff F c hF).sub
        (contMDiff_const.mul modelH_contMDiff))

/-- The pairing `∫ <K, Φ(G,F)> dμ` of the static projection lemma. -/
noncomputable def modelProjection (G : SmoothRiemannianMetric CylModelI Sec07CylModel)
    (F : Sec07CylModel → ℝ) : ℝ :=
  ∫ p : Sec07CylModel,
    Tensor0SBundle.inner0S (I := CylModelI) (M := Sec07CylModel) cylMetric p 2
      (modelK p) (modelDefect G F p) ∂cylMeasure

/-- The unconstrained `W`-functional of a model pair at scale one on the product cover. -/
noncomputable def modelW (G : SmoothRiemannianMetric CylModelI Sec07CylModel)
    (F : Sec07CylModel → ℝ) : ℝ :=
  DifferentialGeometry.RicciFlow.bamlerWFunctional (I := CylModelI) (M := Sec07CylModel)
    G F 1

/-- The quotient-normalized `W`-functional `W_Γ(G,F) = modelW G F / |Γ|` matching the quotient
entropy constant `Gq.theta = log(2/|Γ|) - 1` (`paper/generic-type-i.tex`, lines 3770--3773). -/
noncomputable def modelWQuot (Gq : CylDeckGroup.{u})
    (G : SmoothRiemannianMetric CylModelI Sec07CylModel) (F : Sec07CylModel → ℝ) : ℝ :=
  modelW G F / (Nat.card Gq.Γ : ℝ)

/-- The cylindrical entropy constant `Θ = c - 1` of a model potential `f̄ = c + x²/4`. -/
def modelThetaWith (c : ℝ) : ℝ := c - 1

/-- The cylindrical entropy constant `Θ = log 2 - 1` on the probability-normalized product
cover. -/
def modelTheta : ℝ := modelThetaWith (Real.log 2)

/-! ## Generalized localized moments -/

/-- The localized moment with cutoff levels `c₁ < c₂`. -/
noncomputable def properUWith (G : CylDeckGroup.{u}) (z : TerminalKernel S K) (s : ℝ)
    (c₁ c₂ : ℝ) : ℝ := by
  classical
  exact (1 / 8) * ((∫ y : M, if y ∈ momentComponent (S := S) (K := K) z s c₁ c₂ then
      properCutoff c₁ c₂
          (slicePotential (S := S) (K := K) z s y / Real.log s) *
        momentB (S := S) (K := K) G z s y
    else 0 ∂(sliceMeasure (S := S) (K := K) z s)) -
      ∫ p : Sec07CylModel,
        properCutoff c₁ c₂ (cylPotential G.c p / Real.log s) *
          4 * (cylPotential G.c p - G.c) ^ 2 ∂cylMeasure)


/-! ## The statements of Section 8 -/

/-- The hypothesis that the terminal kernel has a cylindrical tangent at all scales
`t = T - e^{-s}`. -/
def HasCylindricalTangentAtAllScales (G : CylDeckGroup.{u}) (z : TerminalKernel S K) : Prop :=
  ∀ (lam : ℕ → ℝ), (∀ i : ℕ, 0 < lam i ∧ lam i < T) →
    Tendsto lam atTop (𝓝 0) → HasSmoothCylindricalTangent (S := S) (K := K) G z lam

/-- The slow branch of `thm:proper-dichotomy` for the cutoff pair `c₁ < c₂`. -/
def ProperSlowBranch (G : CylDeckGroup.{u}) (z : TerminalKernel S K) (c₁ c₂ : ℝ) : Prop :=
  (∀ (ε : ℝ), 0 < ε → ∃ Cε : ℝ, 0 ≤ Cε ∧ ∃ s0 : ℝ, ∀ s : ℝ, s0 ≤ s →
    |properUWith (S := S) (K := K) G z s c₁ c₂ - 1 / (4 * s)| ≤
        Cε * Real.rpow s (-2 + ε) ∧
      |properD (S := S) (K := K) G z s - 1 / (6 * s ^ 3)| ≤
        Cε * Real.rpow s (-4 + ε) ∧
      |properDelta (S := S) (K := K) G z s| ≤ Cε * Real.rpow s (-4 + ε)) ∧
    Tendsto (fun s : ℝ => (properE (S := S) (K := K) G z s) ^ 2 / Real.log s)
      atTop (𝓝 16)

/-- The fast branch of `thm:proper-dichotomy` for the cutoff pair `c₁ < c₂`. -/
def ProperFastBranch (G : CylDeckGroup.{u}) (z : TerminalKernel S K) (c₁ c₂ : ℝ) : Prop :=
  (∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℝ in atTop,
    |properD (S := S) (K := K) G z s| ≤ C * Real.rpow s (-(N : ℝ)) ∧
      |properUWith (S := S) (K := K) G z s c₁ c₂| ≤ C * Real.rpow s (-(N : ℝ))) ∧
    ∀ j : ℕ, Tendsto
      (fun s : ℝ => chartRadius (S := S) (K := K) G z (Real.exp (-s)) j /
        Real.sqrt (Real.log s)) atTop atTop

/-- `thm:proper-dichotomy` (manuscript line 3695).  At a terminal kernel with a cylindrical
tangent, the localized moment for every fixed cutoff pair `2 < c₁ < c₂ < 3` satisfies the
slow or the fast alternative; the slow branch also has `E(s)²/log s → 16`. -/
def ThmProperDichotomyStatement : Prop :=
  ∀ (c₁ c₂ : ℝ), 2 < c₁ → c₁ < c₂ → c₂ < 3 →
  ∀ (z : TerminalKernel S K) (G : CylDeckGroup.{u}),
    IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    HasSmoothDensity (S := S) (K := K) z →
    HasCylindricalTangentAtAllScales (S := S) (K := K) G z →
    ProperSlowBranch (S := S) (K := K) G z c₁ c₂ ∨
      ProperFastBranch (S := S) (K := K) G z c₁ c₂

/-- `lem:cubic-taylor` (manuscript line 3805).  For a compactly supported cutoff pair with
`h = aK + ζ`, `χ = aH + q`, `∫<ζ,K> = 0`, `N = ‖ζ‖_{H²} + ‖q‖_{H²}` and `|a|R² ≤ 1`,
the entropy expansion has the cubic coefficient `-32/3` up to the stated Taylor error. -/
def LemCubicTaylorStatement : Prop :=
  ∃ (δ0 C : ℝ), 0 < δ0 ∧ 0 < C ∧
  ∀ (Gq : CylDeckGroup.{u}) (G : SmoothRiemannianMetric CylModelI Sec07CylModel)
    (F : Sec07CylModel → ℝ) (hF : ContMDiff CylModelI 𝓘(ℝ, ℝ) ∞ F) (c R a : ℝ),
    1 ≤ R → c = Gq.c →
    CompactSupportMetricPerturbation G →
    CompactSupportPotentialPerturbation F c →
    (∃ Kset : Set Sec07CylModel, IsCompact Kset ∧
      (∀ p : Sec07CylModel, p ∉ Kset → modelMetricPerturbation G p = 0) ∧
      (∀ p : Sec07CylModel, p ∉ Kset → modelPotentialError F c p = 0) ∧
      Kset ⊆ {p : Sec07CylModel | |p.2| ≤ R}) →
    (∀ (γ : Gq.Γ) (p : Sec07CylModel) (v w : TangentSpace CylModelI p),
      modelMetricPerturbation G (γ • p)
        (fun i : Fin 2 => if i = 0
          then mfderiv CylModelI CylModelI (fun q : Sec07CylModel => γ • q) p v
          else mfderiv CylModelI CylModelI (fun q : Sec07CylModel => γ • q) p w) =
        modelMetricPerturbation G p (fun i : Fin 2 => if i = 0 then v else w)) →
    (∀ (γ : Gq.Γ) (p : Sec07CylModel), modelPotentialError F c (γ • p) =
      modelPotentialError F c p) →
    (∀ p : Sec07CylModel, |p.2| ≤ R →
      tensorSectionJetNormAt (I := CylModelI) (N := Sec07CylModel) 2
        (fun p => modelMetricPerturbation G p) 2 p ≤ δ0 ∧
      scalarJetNormAt (I := CylModelI) (N := Sec07CylModel) cylMetric
        (modelPotentialError F c) (modelPotentialError_contMDiff F c hF) 2 p ≤ δ0) →
    (∀ p : Sec07CylModel, modelMetricPerturbation G p = a • modelK p + modelZeta G a p) →
    (∀ p : Sec07CylModel, modelPotentialError F c p = a * modelH p + modelQ F c a p) →
    (∫ p : Sec07CylModel,
      Tensor0SBundle.inner0S (I := CylModelI) (M := Sec07CylModel) cylMetric p 2
        (modelK p) (modelZeta G a p) ∂cylMeasure = 0) →
    |a| * R ^ 2 ≤ 1 →
    let N := modelN G F c a hF
    |Gq.theta - modelWQuot Gq G F + (Gq.theta - 1) * (modelMassQuot Gq G F - 1) -
        (32 / 3 : ℝ) * a ^ 3| ≤
      C * (1 + R) ^ C * (a ^ 4 + a ^ 2 * N + N ^ 2) ∧
    (∀ W : ℝ,
      |Gq.theta - W - (32 / 3 : ℝ) * a ^ 3| ≤
        C * (1 + R) ^ C * (a ^ 4 + a ^ 2 * N + N ^ 2) +
          C * |modelMassQuot Gq G F - 1| + |W - modelWQuot Gq G F|)

/-- `lem:moment-domain` (manuscript line 3900).  For `2 < c₁ < c₂ < 3` the distinguished
component of `{f < c₂ log s}` exists uniquely on a tail, and the localized moment is smooth
there. -/
def LemMomentDomainStatement : Prop :=
  ∀ (c₁ c₂ : ℝ), 2 < c₁ → c₁ < c₂ → c₂ < 3 →
  ∀ (z : TerminalKernel S K) (G : CylDeckGroup.{u}),
    IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    HasSmoothDensity (S := S) (K := K) z →
    HasCylindricalTangentAtAllScales (S := S) (K := K) G z →
    ∃ s0 : ℝ, (∀ s : ℝ, s0 ≤ s →
      IsMomentComponent (S := S) (K := K) z s c₁ c₂
        (momentComponent (S := S) (K := K) z s c₁ c₂) ∧
      (∀ V : Set M, IsMomentComponent (S := S) (K := K) z s c₁ c₂ V →
        V = momentComponent (S := S) (K := K) z s c₁ c₂)) ∧
      ContDiffOn ℝ ∞ (fun s : ℝ => properUWith (S := S) (K := K) G z s c₁ c₂)
        (Set.Ioi s0)

/-- `lem:static-cylinder-projection` (manuscript line 3976).  The projection of the soliton
defect on the quadratic mode is `-32a²` up to the stated Taylor error. -/
def LemStaticCylinderProjectionStatement : Prop :=
  ∃ C δ0 : ℝ, 0 < C ∧ 0 < δ0 ∧
  ∀ (Gq : CylDeckGroup.{u}) (G : SmoothRiemannianMetric CylModelI Sec07CylModel)
    (F : Sec07CylModel → ℝ) (hF : ContMDiff CylModelI 𝓘(ℝ, ℝ) ∞ F) (c L a : ℝ),
    1 ≤ L → c = Gq.c →
    CompactSupportMetricPerturbation G →
    CompactSupportPotentialPerturbation F c →
    (∃ Kset : Set Sec07CylModel, IsCompact Kset ∧
      (∀ p : Sec07CylModel, p ∉ Kset → modelMetricPerturbation G p = 0) ∧
      (∀ p : Sec07CylModel, p ∉ Kset → modelPotentialError F c p = 0) ∧
      Kset ⊆ {p : Sec07CylModel | |p.2| ≤ L + C}) →
    (∀ (γ : Gq.Γ) (p : Sec07CylModel) (v w : TangentSpace CylModelI p),
      modelMetricPerturbation G (γ • p)
        (fun i : Fin 2 => if i = 0
          then mfderiv CylModelI CylModelI (fun q : Sec07CylModel => γ • q) p v
          else mfderiv CylModelI CylModelI (fun q : Sec07CylModel => γ • q) p w) =
        modelMetricPerturbation G p (fun i : Fin 2 => if i = 0 then v else w)) →
    (∀ (γ : Gq.Γ) (p : Sec07CylModel), modelPotentialError F c (γ • p) =
      modelPotentialError F c p) →
    (∀ p : Sec07CylModel, |p.2| ≤ L + C →
      tensorSectionJetNormAt (I := CylModelI) (N := Sec07CylModel) 2
        (fun p => modelMetricPerturbation G p) 2 p ≤ δ0 ∧
      scalarJetNormAt (I := CylModelI) (N := Sec07CylModel) cylMetric
        (modelPotentialError F c) (modelPotentialError_contMDiff F c hF) 2 p ≤ δ0) →
    (∀ p : Sec07CylModel, modelMetricPerturbation G p = a • modelK p + modelZeta G a p) →
    (∀ p : Sec07CylModel, modelPotentialError F c p = a * modelH p + modelQ F c a p) →
    (∫ p : Sec07CylModel,
      Tensor0SBundle.inner0S (I := CylModelI) (M := Sec07CylModel) cylMetric p 2
        (modelK p) (modelZeta G a p) ∂cylMeasure = 0) →
    |a| * (1 + L) ^ 2 ≤ 1 →
    let N := modelN G F c a hF
    |modelProjection G F + 32 * a ^ 2| ≤
      C * (1 + L) ^ C * (|a| ^ 3 + |a| * N + N ^ 2)

/-- The chart of scale `L` contains the distinguished component and its transition region. -/
def momentTransition (z : TerminalKernel S K) (s c₁ c₂ : ℝ) : Set M :=
  {y : M | c₁ * Real.log s < slicePotential (S := S) (K := K) z s y ∧
    slicePotential (S := S) (K := K) z s y < c₂ * Real.log s}

def ChartContainsMoment (G : CylDeckGroup.{u}) (z : TerminalKernel S K) (s c₁ c₂ L : ℝ)
    (Gm : SmoothRiemannianMetric CylModelI Sec07CylModel) (Fm : Sec07CylModel → ℝ)
    (cm : ℝ) : Prop :=
  ∃ (j : ℕ) (F : Sec07CylChart (I := I) (N := M) (H := H) G
      (sliceMetric (S := S) (T := T) s) (slicePotential (S := S) (K := K) z s) j L),
    momentComponent (S := S) (K := K) z s c₁ c₂ ∪
      momentTransition (S := S) (K := K) z s c₁ c₂ ⊆ Set.range F.F ∧
    chartPullbackMetric (I := I) (N := M) (H := H) F.F
        (sliceMetric (S := S) (T := T) s) F.hF F.himm =
      Gm.restrictOpen F.U ∧
    (∀ p : F.U, slicePotential (S := S) (K := K) z s (F.F p) = Fm p) ∧
    cm = G.c

/-- `lem:moment-two-estimates` (manuscript line 4082).  Value and derivative of the localized
moment in terms of the quadratic coefficient, the residual norm and the cutoff error.  The
quantity `X` is the model expression of line 3721, tied to the same model pair as `N`. -/
def LemMomentTwoEstimatesStatement : Prop :=
  ∃ (C A : ℝ), 0 ≤ C ∧ 0 ≤ A ∧
  ∀ (G : CylDeckGroup.{u}) (z : TerminalKernel S K) (s s0 c₁ c₂ a L N X : ℝ)
    (Gm : SmoothRiemannianMetric CylModelI Sec07CylModel) (Fm : Sec07CylModel → ℝ)
    (hFm : ContMDiff CylModelI 𝓘(ℝ, ℝ) ∞ Fm) (cm am Achart : ℝ),
    2 < c₁ → c₁ < c₂ → c₂ < 3 → 1 ≤ L → 0 < Achart → 0 < s0 → s0 ≤ s →
    L ≤ Real.sqrt (Achart * Real.log s) → cm = G.c →
    IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    HasSmoothDensity (S := S) (K := K) z →
    HasCylindricalTangentAtAllScales (S := S) (K := K) G z →
    ChartContainsMoment (S := S) (K := K) G z s c₁ c₂ L Gm Fm cm →
    CompactSupportMetricPerturbation Gm →
    CompactSupportPotentialPerturbation Fm cm →
    N = modelN Gm Fm cm am hFm →
    a = am →
    X = gaussianInnerChartE Gm Fm cm →
    (∀ p : Sec07CylModel, modelMetricPerturbation Gm p = a • modelK p + modelZeta Gm a p) →
    (∀ p : Sec07CylModel, modelPotentialError Fm cm p = a * modelH p + modelQ Fm cm a p) →
    (∫ p : Sec07CylModel,
      Tensor0SBundle.inner0S (I := CylModelI) (M := Sec07CylModel) cylMetric p 2
        (modelK p) (modelZeta Gm a p) ∂cylMeasure = 0) →
    |properUWith (S := S) (K := K) G z s c₁ c₂ - a| ≤
      C * (1 + L) ^ A * (a ^ 2 + N ^ 2 + Real.rpow s (-c₁)) ∧
    |deriv (fun s : ℝ => properUWith (S := S) (K := K) G z s c₁ c₂) s + 4 * a ^ 2| ≤
      C * (1 + L) ^ A *
        (|a| ^ 3 + |a| * N + N ^ 2 + X * (|a| + N) + X ^ 2 +
          X * Real.rpow s (-c₁ / 2) + Real.rpow s (-1 - c₁))

/-- `prop:sharp-instant-gradient` (manuscript line 4290).  The precise instantaneous
inequalities for the entropy deficit, its dissipation and the integrated defect norm. -/
def PropSharpInstantGradientStatement : Prop :=
  ∀ (z : TerminalKernel S K) (G : CylDeckGroup.{u}),
    IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    HasSmoothDensity (S := S) (K := K) z →
    HasCylindricalTangentAtAllScales (S := S) (K := K) G z →
    ∀ (ε : ℝ), 0 < ε → ε < 1 / 4 →
      ∃ (C s0 : ℝ), 0 ≤ C ∧ ∀ s : ℝ, s0 ≤ s →
        let I := solitonDefect (S := S) (K := K) z s
        let D := properD (S := S) (K := K) G z s
        D ≤ (Real.sqrt 2 / 3) * Real.rpow I (3 / 4 : ℝ) +
            C * Real.rpow I (1 - ε) ∧
          D ≤ 1 / (6 * s ^ 3) + C * Real.rpow s (-4 + ε) ∧
          (∫ v : ℝ in Set.Ioi s, Real.sqrt (solitonDefect (S := S) (K := K) z v)
            ∂volume) ≤ 1 / (2 * s) + C * Real.rpow s (-2 + ε)

/-- `prop:integrated-slow-defect` (manuscript line 4548).  The integrated squared error in the
slow soliton defect is at most `C_ε s^{-4+ε}`. -/
def PropIntegratedSlowDefectStatement : Prop :=
  ∀ (z : TerminalKernel S K) (G : CylDeckGroup.{u}),
    IsClosedRicciFlowHeatKernel (S := S) (K := K) →
    HasSmoothDensity (S := S) (K := K) z →
    HasCylindricalTangentAtAllScales (S := S) (K := K) G z →
    ProperSlowBranch (S := S) (K := K) G z 2 3 →
    ∀ (ε : ℝ), 0 < ε → ∃ (C s0 : ℝ), 0 ≤ C ∧ ∀ s : ℝ, s0 ≤ s →
      (∫ v : ℝ in Set.Ioi s, slowDefectIntegrand (S := S) (K := K) G z v ∂volume) ≤
        C * Real.rpow s (-4 + ε)

end GenericTypeI
