/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundAxialDensity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.AxialGaussianCenter
import DifferentialGeometry.Geometry.Connection.Cylinder

/-! # The distinguished heat density on each connected part of an actual round chart -/
noncomputable section
open Set Filter Topology Manifold DifferentialGeometry Bamler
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
open SphericalEnd
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
local notation "P" => ofConjugateHeatFlowSupport μ
private abbrev Cyl := (𝓡 3).prod 𝓘(ℝ, ℝ)

/-- On any regular chart of an isometrically round slice, the genuine distinguished density
is a one-dimensional Gaussian in the geometric axial coordinate. Its prefactor is fixed
by the original limiting entropy. Its center is constant on each connected chart piece. -/
theorem EntropyFlatTangent.round_chart_gaussian_density
    (E : EntropyFlatTangent S (P)) (B : PhysicalSourceSlabs E.toPhysicalTangentSequence)
    {ρ : ℕ → ℕ} (hρ : StrictMono ρ) {A J : Set ℝ} {H : ℝ≥0}
    {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) A}
    (hS : Setting (B.subsequencePairs ρ) C J H) (K : ConvergenceChart (B.subsequencePairs ρ) C J)
    {t : ℝ} (ht : t ∈ interior K.lim.times) (ht₀ : t < 0)
    (θ : (P).flow.Slice ⟨t, ht₀.le⟩ ≃ RoundCylinder)
    (hθ : ∀ x y, edist x y = cylinderSliceEDist ⟨t, ht₀⟩ (θ x) (θ y)) :
    let st : K.lim.times := ⟨t, interior_subset ht⟩
    ∃ a : K.lim.Carrier → ℝ, IsLocallyConstant a ∧ ∀ y,
      pullFun K.lim id (nonterminalDensity (hS.ordConnected_times none) (P).conjugate) (t,y) =
        roundDensityCeiling E.entropy t *
          Real.exp (-(((θ (K.lim.slice st y)).2 - a y) ^ 2 / (4 * (-t)))) := by
  classical
  let φ := K.lim
  let st : φ.times := ⟨t, interior_subset ht⟩
  let χ := θ ∘ φ.slice st
  let D := fun y => mfderiv (𝓡 φ.dim) Cyl χ y
  let g := φ.metric t
  let G := cylinderSliceMetric ⟨t,ht₀⟩
  let U := fun y : φ.Carrier => pullFun K.lim id
    (nonterminalDensity (hS.ordConnected_times none) (P).conjugate) (t,y)
  let f := perelmanPotential φ.dim (-t) U
  rcases isEmpty_or_nonempty φ.Carrier with hEmpty | hne
  · exact ⟨fun _ => 0, IsLocallyConstant.const 0,fun x => (hEmpty.false x).elim⟩
  obtain ⟨hd,hχ,hinner⟩ := regularChart_round_slice φ st ht₀ θ hθ (Classical.choice hne)
  change IsLocalDiffeomorph (𝓡 φ.dim) Cyl ∞ χ at hχ
  have hg : localPullMetric G χ hχ = g := by
    ext y v w
    rw [localPullMetric_inner]
    exact hinner y v w
  obtain ⟨hf,_⟩ := E.gradientRicciSoliton_on_regular_chart B hρ hS K ht ht₀
  let b : C^∞⟮𝓡 φ.dim, φ.Carrier; ℝ⟯ := ⟨f,hf⟩
  let Z : C^∞⟮Cyl, RoundCylinder; ℝ⟯ := ⟨Prod.snd,contMDiff_snd⟩
  let z : C^∞⟮𝓡 φ.dim, φ.Carrier; ℝ⟯ := ⟨Prod.snd ∘ χ,contMDiff_snd.comp hχ.contMDiff⟩
  have hz (y) (v : TangentSpace (𝓡 φ.dim) y) : mvfderiv (𝓡 φ.dim) z y v = (D y v).2 := by
    change mvfderiv (𝓡 φ.dim) (Prod.snd ∘ χ) y v = _
    have hsnd : MDifferentiableAt Cyl 𝓘(ℝ) (Prod.snd : RoundCylinder → ℝ) (χ y) :=
      Z.contMDiff.mdifferentiableAt (by simp)
    apply (mvfderiv_comp_apply y hsnd (hχ.contMDiff.mdifferentiableAt (by simp)) v).trans
    rw [mvfderiv_real_eq_mfderiv,mfderiv_snd]
    rfl
  have hunit (y) : mvfderiv (𝓡 φ.dim) z y (gradFun g z y) = 1 := by
    rw [mvfderiv_real_eq_mfderiv, ← gradFun_metricDual g z]
    change normGradSqFun g z y = 1
    have hn := normGradSqFun_localPull G χ hχ Prod.snd y (Z.contMDiff.mdifferentiableAt (by simp))
    rw [hg] at hn
    apply hn.trans
    change normGradSqFun (cylinderMetric _) Prod.snd (χ y) = 1
    rw [normGradSqFun_def,gradFun_height_eq_cylinderAxis,cylinderMetric_axis_unit]
  have hpar (y) (v w : TangentSpace (𝓡 φ.dim) y) : hessFun g z y v w = 0 := by
    have hh := hessFun_localPull G χ hχ Z y v w
    rw [hg] at hh
    exact hh.trans (hessFun_height_cylinderMetric _ _ _ _)
  let c := 1 / (2 * (-t))
  let α := fun y : φ.Carrier => g.inner y (gradFun g b y) (gradFun g z y)
  have hAx (y) := E.round_chart_axial_derivatives B hρ hS K ht ht₀ θ hθ y
  have hess (y) (v w : TangentSpace (𝓡 φ.dim) y) :
      hessFun g b y v w = c * mvfderiv (𝓡 φ.dim) z y v * mvfderiv (𝓡 φ.dim) z y w := by
    rw [hz,hz]
    exact (hAx y).2.2 v w
  let a := fun y => z y - c⁻¹ * α y
  have hτ : 0 < -t := neg_pos.mpr ht₀
  have hA : IsLocallyConstant a :=
    isLocallyConstant_axial_center g b z (by dsimp only [c]; positivity) hunit hpar hess
  refine ⟨a,hA,?_⟩
  intro y
  have hα : α y = (D y (gradFun g b y)).2 := by
    have hh := (hAx y).2.1 (gradFun g z y)
    change mvfderiv (𝓡 φ.dim) b y (gradFun g z y) =
      (D y (gradFun g b y)).2 * (D y (gradFun g z y)).2 at hh
    rw [← hz y (gradFun g z y), hunit, mul_one] at hh
    exact (gradFun_metricDual g b y (gradFun g z y)).trans hh
  have hN : normGradSqFun g b y = (α y)^2 := by
    rw [hα,pow_two]
    exact (gradFun_metricDual g b y (gradFun g b y)).trans ((hAx y).2.1 _)
  have hsc := regularChart_scalar_of_round_slice φ st ht₀ θ hθ y
  have hham := E.hamilton_on_regular_chart B hρ hS K ht ht₀ y
  change b y - (-t) * (metricScalarAt g y + normGradSqFun g b y) = E.entropy at hham
  change metricScalarAt g y = 6 / (-4*t) at hsc
  rw [hsc,hN] at hham
  have hsq : ((χ y).2 - a y)^2 / (4*(-t)) = (-t)*(α y)^2 := by
    change ((χ y).2 - ((χ y).2 - (1 / (2*(-t)))⁻¹ * α y))^2 / (4*(-t)) = _
    field_simp [ht₀.ne]
    ring
  have hfval : b y = (E.entropy+3/2) + ((χ y).2-a y)^2/(4*(-t)) := by
    rw [hsq]
    have h3 : (-t)*(6/(-4*t)) = 3 / 2 := by field_simp [ht₀.ne]; ring
    linarith only [hham,h3]
  have hpos (p : φ.Carrier) : 0 < U p :=
    φ.pullFun_nonterminalDensity_pos (P) (hS.ordConnected_times none) ht
  have hden := congrFun (density_potential φ.dim U hτ hpos) y
  change perelmanDensityPrefactor φ.dim (-t) * Real.exp (-(b y)) = U y at hden
  change U y = roundDensityCeiling E.entropy t * Real.exp (-(((χ y).2 - a y)^2/(4*(-t))))
  rw [← hden,hfval,neg_add,Real.exp_add,hd,roundDensityCeiling,mul_assoc]

end BryantBlueprint
