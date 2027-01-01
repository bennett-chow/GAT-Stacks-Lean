/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundDensityBound
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross

/-! # Axial differential and Hessian of the genuine distinguished potential -/
noncomputable section
open Set Filter Topology Manifold DifferentialGeometry MeasureTheory Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Entropy RicciFlow.Geometry
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal Manifold ContDiff
universe u v
namespace BryantBlueprint
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
local notation "P" => ofConjugateHeatFlowSupport μ
private abbrev Cyl := (𝓡 3).prod 𝓘(ℝ, ℝ)

/-- At every interior regular-chart point of an isometrically round time slice,
the true measured potential has no spherical differential. Its only Hessian
component is exactly one over twice backward time in the axial direction. -/
theorem EntropyFlatTangent.round_chart_axial_derivatives
    (E : EntropyFlatTangent S (P)) (B : PhysicalSourceSlabs E.toPhysicalTangentSequence)
    {ρ : ℕ → ℕ} (hρ : StrictMono ρ) {A J : Set ℝ} {H : ℝ≥0}
    {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) A}
    (hS : Setting (B.subsequencePairs ρ) C J H) (K : ConvergenceChart (B.subsequencePairs ρ) C J)
    {t : ℝ} (ht : t ∈ interior K.lim.times) (ht₀ : t < 0)
    (θ : (P).flow.Slice ⟨t, ht₀.le⟩ ≃ RoundCylinder)
    (hθ : ∀ x y, edist x y = cylinderSliceEDist ⟨t, ht₀⟩ (θ x) (θ y))
    (x : K.lim.Carrier) :
    let st : K.lim.times := ⟨t, interior_subset ht⟩
    let χ := θ ∘ K.lim.slice st
    let dχ := mfderiv (𝓡 K.lim.dim) Cyl χ x
    let g := K.lim.metric t
    let f := perelmanPotential K.lim.dim (-t) (fun y => pullFun K.lim id
      (nonterminalDensity (hS.ordConnected_times none) (P).conjugate) (t,y))
    (dχ (gradFun g f x)).1 = 0 ∧
      (∀ v, mvfderiv (𝓡 K.lim.dim) f x v = (dχ (gradFun g f x)).2 * (dχ v).2) ∧
      ∀ v w, hessFun g f x v w = (1 / (2 * (-t))) * (dχ v).2 * (dχ w).2 := by
  let φ := K.lim
  let st : φ.times := ⟨t, interior_subset ht⟩
  let χ := θ ∘ φ.slice st
  let D := mfderiv (𝓡 φ.dim) Cyl χ x
  let g := φ.metric t
  let G := cylinderSliceMetric ⟨t,ht₀⟩
  let f := perelmanPotential φ.dim (-t) (fun y => pullFun K.lim id
    (nonterminalDensity (hS.ordConnected_times none) (P).conjugate) (t,y))
  obtain ⟨hf,hsol⟩ := E.gradientRicciSoliton_on_regular_chart B hρ hS K ht ht₀
  let b : C^∞⟮𝓡 φ.dim, φ.Carrier; ℝ⟯ := ⟨f,hf⟩
  change gradientRicciSoliton g b (1 / (-t)) at hsol
  obtain ⟨hd,hχ,hinner⟩ := regularChart_round_slice φ st ht₀ θ hθ x
  have hg : localPullMetric G χ hχ = g := by
    ext y v w
    rw [localPullMetric_inner]
    exact hinner y v w
  let h := BryantLaw.roundLinkMetric
  have hric (v w : TangentSpace (𝓡 φ.dim) x) :
      ricciTensor g x v w = 2 * h.inner (χ x).1 (D v).1 (D w).1 := by
    rw [← hg,ricciTensor_localPull]
    exact BryantLaw.ricci_shrinking_cylinder (show 0 < -4*t by linarith) (χ x) (D v) (D w)
  have hpair (v w : TangentSpace (𝓡 φ.dim) x) :
      g.inner x v w = (-4*t) * h.inner (χ x).1 (D v).1 (D w).1 + (D v).2 * (D w).2 :=
    (hinner x v w).symm.trans (cylinderSliceMetric_inner ⟨t,ht₀⟩ (χ x) (D v) (D w))
  let V := gradFun g f x
  have hsc : (fun y : φ.Carrier => metricScalarAt g y) = fun _ => 6 / (-4 * t) := by
    funext y
    exact regularChart_scalar_of_round_slice φ st ht₀ θ hθ y
  have hgr := gradientRicciSoliton_differential_scalar hsol x V
  rw [differential1FormFun_apply_eq_mvfderiv,hsc] at hgr
  have h0 : mvfderiv (𝓡 φ.dim) (fun _ : φ.Carrier => 6 / (-4*t)) x = 0 := by
    simp [mvfderiv]
  rw [h0,zero_apply,hric] at hgr
  change (0 : ℝ) = 2 * (2 * h.inner (χ x).1 (D V).1 (D V).1) at hgr
  have hor : (D V).1 = 0 := by
    by_contra hn
    have hh := h.pos (χ x).1 (D V).1 hn
    linarith
  refine ⟨hor,?_,?_⟩
  · intro v
    change mvfderiv (𝓡 φ.dim) f x v = (D V).2 * (D v).2
    rw [DifferentialGeometry.mvfderiv_real_eq_mfderiv, ← gradFun_metricDual g f x v]
    change g.inner x V v = (D V).2 * (D v).2
    have hz : h.inner (χ x).1 (D V).1 (D v).1 = 0 := by
      calc
        _ = h.inner (χ x).1 (D v).1 (D V).1 := h.symm _ _ _
        _ = h.inner (χ x).1 (D v).1 0 := congrArg (h.inner (χ x).1 (D v).1) hor
        _ = 0 := (h.inner (χ x).1 (D v).1).map_zero
    have hh := hpair V v
    exact hh.trans (by rw [hz,mul_zero,zero_add])
  · intro v w
    have hh := hsol x v w
    change ricciTensor g x v w + hessFun g f x v w = (1 / (-t) / 2) * g.inner x v w at hh
    rw [hric,hpair] at hh
    change hessFun g f x v w = (1 / (2 * (-t))) * (D v).2 * (D w).2
    field_simp [ht₀.ne] at hh ⊢
    linarith

end BryantBlueprint
