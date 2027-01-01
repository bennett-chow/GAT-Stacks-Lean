/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import RicciFlow.Analysis.InnerProductSpace.Eikonal
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.SpecialFunctions.Exp
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Identities
import DifferentialGeometry.Geometry.Metric.Completeness
import DifferentialGeometry.Geometry.Metric.Pullback.Cross
import DifferentialGeometry.Geometry.Metric.Scaling

/-! # Contracts for rigidity of a four-dimensional steady soliton with a spherical end

The model functions and both pullbacks are tied to the same reference metric and potential.
The Euclidean reconstruction theorem discharges the eikonal target in all finite dimensions.
Scalar tracking and smooth matched-end rigidity are specifications for subsequent proofs.
-/
noncomputable section
open Set Filter Topology Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
namespace BryantBlueprint

/-- Euclidean space of dimension `n`. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The Euclidean eikonal conclusion of the manuscript in every finite dimension. -/
def EikonalDistance : Prop :=
  ∀ (n : ℕ) (t : Euc n → ℝ), Continuous t → (∀ x, 0 ≤ t x) →
    (∃ x, t x = 0) → DiscreteTopology {x : Euc n // t x = 0} →
    ContDiffOn ℝ 2 t {x | 0 < t x} →
    (∀ x, 0 < t x → ‖gradient t x‖ = 1) →
    ∃! a : Euc n, t a = 0 ∧ ∀ x, t x = dist x a

/-- The paper's eikonal lemma, with the exact smoothness assumptions of its blueprint. -/
theorem eikonalDistance : EikonalDistance := by
  intro n t ht hn hne hdiscrete hs hg
  exact EuclideanEikonal.existsUnique_center ht hn hne (hs.of_le (by decide)) hg

/-- A discrete retract of a preconnected space is subsingleton. -/
theorem zeroSet_subsingleton_of_retraction
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {Z : Set X} [DiscreteTopology Z] (P : X → Z) (hP : Continuous P)
    (fixes : ∀ z : Z, P z = z) : Subsingleton Z :=
  ⟨fun z w => (fixes z).symm.trans
    ((TotallyDisconnectedSpace.eq_of_continuous P hP z w).trans (fixes w))⟩

/-- Exponential smallness on a positive real tail, with one positive rate. -/
def ExpSmall (u : ℝ → ℝ) : Prop :=
  ∃ C > 0, ∃ b > 0, ∀ᶠ s in atTop, |u s| ≤ C * Real.exp (-b * s)

/-- The unique translation and its inverse-profile limit for the specified reference scalar. -/
def ScalarTracking (B : ℝ → ℝ) : Prop :=
  ∀ (s₀ : ℝ) (F : ℝ → ℝ), ContDiffOn ℝ 2 F (Ioi s₀) →
    (∀ s ∈ Ioi s₀, F s ∈ Ioo 0 1) →
    Tendsto (fun s => s * F s) atTop (𝓝 (3 / 2 : ℝ)) →
    Tendsto (deriv F) atTop (𝓝 0) →
    ExpSmall (fun s => (1 - F s) * deriv (deriv F) s + deriv F s +
      (2 / 3 : ℝ) * (F s ^ 2 + F s * deriv F s + deriv F s ^ 2)) →
    ∃ c : ℝ, Tendsto (fun s => Function.invFunOn B (Ioi 0) (F s) - s) atTop (𝓝 c) ∧
      ExpSmall (fun s => F s - B (s + c)) ∧
      ∀ d : ℝ, ExpSmall (fun s => F s - B (s + d)) → d = c

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M B : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M]
  [TopologicalSpace B] [ChartedSpace (Euc 4) B] [IsManifold I₄ ∞ B] [T3Space B]

/-- Uniform exponential smallness on a Cartesian exterior at each finite derivative order. -/
def ShellJetDecay (h : Euc 4 → ℝ) : Prop :=
  ∀ k : ℕ, ∃ C > 0, ∃ b > 0, ∃ S : ℝ, ∀ x : Euc 4, S < ‖x‖ →
    ∀ j ≤ k, ‖iteratedFDeriv ℝ j h x‖ ≤ C * Real.exp (-b * ‖x‖)

/-- The translated round Bryant form in potential-radius coordinates. -/
def shellForm (F b : ℝ → ℝ) (c : ℝ) (x v w : Euc 4) : ℝ :=
  let s := ‖x‖
  let ν := s⁻¹ • x
  let radial := inner ℝ ν v * inner ℝ ν w
  (1 - F (s + c))⁻¹ * radial + (b (s + c) / s) ^ 2 * (inner ℝ v w - radial)

/-- The radial and angular directions of the reference form are orthogonal. -/
theorem shellForm_radial_orthogonal (F b : ℝ → ℝ) (c : ℝ) (x v : Euc 4)
    (h : inner ℝ x v = 0) : shellForm F b c x x v = 0 := by
  simp [shellForm, inner_smul_left, h]

/-- The two-tensor obtained by pulling a metric back along the specified end chart. -/
def chartForm (g : SmoothRiemannianMetric I₄ M)
    (φ : PartialDiffeomorph I₄ I₄ (Euc 4) M ∞) (x v w : Euc 4) : ℝ :=
  let d := mfderiv I₄ I₄ φ x
  g.inner (φ x) (d v) (d w)

/-- Reference functions attached to the actual metric on the punctured model. -/
structure PolarData (gB : SmoothRiemannianMetric I₄ B) (fB : C^∞⟮I₄, B; ℝ⟯) where
  scalar : ℝ → ℝ
  radius : ℝ → ℝ
  tip : B
  tip_potential : fB tip = 0
  tip_scalar : scalar 0 = metricScalarAt gB tip
  tip_radius : radius 0 = 0
  radius_pos : ∀ z > 0, 0 < radius z
  chart : PartialDiffeomorph I₄ I₄ (Euc 4) B ∞
  source_eq : chart.source = {x | 0 < ‖x‖}
  target_eq : chart.target = {p | p ≠ tip}
  potential_eq : ∀ x ∈ chart.source, fB (chart x) = ‖x‖
  scalar_eq : ∀ x ∈ chart.source, metricScalarAt gB (chart x) = scalar ‖x‖
  metric_eq : ∀ x ∈ chart.source, ∀ v w,
    chartForm gB chart x v w = shellForm scalar radius 0 x v w

/-- Matching of the scalar and full metric in one exterior chart at the same phase. -/
def HasMatchedEnd (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯)
    (F b : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ (s₀ : ℝ) (φ : PartialDiffeomorph I₄ I₄ (Euc 4) M ∞),
    0 < s₀ ∧ 0 < s₀ + c ∧ φ.source = {x | s₀ < ‖x‖} ∧
    φ.target = {p | s₀ < f p} ∧ (∀ x ∈ φ.source, f (φ x) = ‖x‖) ∧
    (∀ x ∈ φ.source, ∀ v, inner ℝ x v = 0 → chartForm g φ x x v = 0) ∧
    ShellJetDecay (fun x => metricScalarAt g (φ x) - F (‖x‖ + c)) ∧
    ∀ v w, ShellJetDecay (fun x => chartForm g φ x v w - shellForm F b c x v w)

/-- Normalization, completeness and properness for the smooth matched-end criterion. -/
def NormalizedSmoothSoliton [SigmaCompactSpace M] (g : SmoothRiemannianMetric I₄ M)
    (f : C^∞⟮I₄, M; ℝ⟯) : Prop :=
  ConnectedSpace M ∧ NoncompactSpace M ∧ DifferentialGeometry.RiemannianMetricComplete g ∧
  gradientRicciSoliton g (-f) 0 ∧ IsProperMap (fun x : M => f x) ∧
  (∀ x, 0 ≤ f x) ∧ (∃ x, f x = 0) ∧
  ∀ x, 0 < metricScalarAt g x ∧
    metricScalarAt g x + g.inner x (gradFun g f x) (gradFun g f x) = 1

/-- One diffeomorphism pulls back the metric and the normalized potential. -/
def Identifies (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯)
    (gB : SmoothRiemannianMetric I₄ B) (fB : C^∞⟮I₄, B; ℝ⟯) : Prop :=
  ∃ T : M ≃ₘ⟮I₄, I₄⟯ B, Diffeomorph.pullbackMetricCross gB T = g ∧
    ∀ x, fB (T x) = f x

/-- The smooth matched-end rigidity proposition for a specified reference. -/
def SmoothCriterionFor [SigmaCompactSpace M]
    (gB : SmoothRiemannianMetric I₄ B) (fB : C^∞⟮I₄, B; ℝ⟯)
    (ref : PolarData gB fB) : Prop :=
  ∀ (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯),
    NormalizedSmoothSoliton g f → ∀ c : ℝ,
    HasMatchedEnd g f ref.scalar ref.radius c → Identifies g f gB fB

/-- The identity diffeomorphism identifies a metric and potential with themselves. -/
theorem identifies_self (g : SmoothRiemannianMetric I₄ M)
    (f : C^∞⟮I₄, M; ℝ⟯) : Identifies g f g f :=
  ⟨_root_.Diffeomorph.refl I₄ M ∞, Diffeomorph.pullbackMetricCross_refl g,
    fun _ => rfl⟩

/-- Identification at the input Hamilton scale, with the potential based at a minimizer. -/
def IdentifiesUpToScale (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯)
    (gB : SmoothRiemannianMetric I₄ B) (fB : C^∞⟮I₄, B; ℝ⟯) : Prop :=
  ∃ (C : ℝ) (hC : 0 < C) (p : M), (∀ x, f p ≤ f x) ∧
    (∀ x, metricScalarAt g x + g.inner x (gradFun g f x) (gradFun g f x) = C) ∧
    ∃ T : M ≃ₘ⟮I₄, I₄⟯ B, Diffeomorph.pullbackMetricCross gB T = scaleMetric C hC g ∧
      ∀ x, fB (T x) = f x - f p

end BryantBlueprint
