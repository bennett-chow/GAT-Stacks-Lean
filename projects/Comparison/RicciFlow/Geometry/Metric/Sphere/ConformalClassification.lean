/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Curvature.Metric.SectionalEinstein
import RicciFlow.Geometry.Metric.Sphere.ConformalHessian
import RicciFlow.Geometry.Metric.Sphere.NormalizedHessian
import DifferentialGeometry.Geometry.Curvature.RoundSphere
import DifferentialGeometry.Geometry.Curvature.RicciPullback

/-!
# Curvature-one conformal metrics on the actual three-sphere

The parameter is extracted from actual smooth functions by finite evaluations.
Metric pullbacks and curvature tensors are the installed geometric constructions.
-/

noncomputable section
open scoped Manifold ContDiff RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry RoundThreeSphere Topology Filter
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator

namespace SphereConformal

private local instance : Fact (Module.finrank ℝ Ambient = 3 + 1) := ⟨by simp [Ambient]⟩

private local instance : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) := by
  rw [finrank_euclideanSpace_fin]
  infer_instance

/-- The candidate parameter is defined on every smooth logarithmic conformal factor. -/
def parameter (u : C^∞⟮𝓡 3, Carrier; ℝ⟯) : Ambient :=
  SphereHessian.lorentzParameter (PositiveSmoothFunctions.exp (-u)).val

/-- Extraction recovers the actual parameter of each Lorentz conformal factor. -/
theorem parameter_factor (c : Ambient) :
    parameter (-PositiveSmoothFunctions.log (SphereLorentz.denominator c)) = c := by
  simp only [parameter, neg_neg, PositiveSmoothFunctions.exp_log,
    SphereHessian.lorentzParameter_denominator]

/-- Every actual round pullback has its Ricci tensor equal to twice the metric. -/
theorem ricciTensor_roundPullback (Φ : Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Carrier)
    (x : Carrier) (v w : TangentSpace (𝓡 3) x) :
    ricciTensor (Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) Φ) x v w =
      2 * (Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) Φ).inner x v w := by
  rw [ricciTensor_pullbackMetricCross, ricciTensor_roundSphere,
    Diffeomorph.pullbackMetricCross_inner]
  norm_num

/-- Every actual round pullback has sectional curvature exactly one on all genuine planes. -/
theorem sectionalCurvature_roundPullback (Φ : Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Carrier)
    (x : Carrier) (v w : TangentSpace (𝓡 3) x) (hLI : LinearIndependent ℝ ![v, w]) :
    Riemannian.sectionalCurvature
      (Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) Φ) x v w = 1 := by
  let g := Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) Φ
  have hden : 0 < g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 := by
    simpa only [Riemannian.sectionalCurvatureDenominator_def] using
      Riemannian.sectionalCurvatureDenominator_pos_of_linearIndependent g x v w hLI
  have hnum : metricRm04StandardAt g x v w w v =
      g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2 := by
    rw [metricRm04Standard_pullbackCross, roundMetric_sec_value]
    simp only [g, Diffeomorph.pullbackMetricCross_inner, pow_two]
  change Riemannian.sectionalCurvature g x v w = 1
  rw [Riemannian.sectionalCurvature_eq_metricRm04StandardAt_div, hnum]
  exact div_self hden.ne'

/-- The conformal Lorentz metric satisfies the actual normalized Einstein equation. -/
theorem ricciTensor_factor (c : Ambient) (x : Carrier) (v w : TangentSpace (𝓡 3) x) :
    ricciTensor (conformalMetric (roundMetric (n := 3))
      (-PositiveSmoothFunctions.log (SphereLorentz.denominator c))) x v w =
      2 * (conformalMetric (roundMetric (n := 3))
        (-PositiveSmoothFunctions.log (SphereLorentz.denominator c))).inner x v w := by
  rw [← SphereLorentz.pullback_roundMetric]
  exact ricciTensor_roundPullback (SphereLorentz.diffeomorph c) x v w

/-- The conformal Lorentz metric has fixed sectional curvature one. -/
theorem sectionalCurvature_factor (c : Ambient) (x : Carrier)
    (v w : TangentSpace (𝓡 3) x) (hLI : LinearIndependent ℝ ![v, w]) :
    Riemannian.sectionalCurvature (conformalMetric (roundMetric (n := 3))
      (-PositiveSmoothFunctions.log (SphereLorentz.denominator c))) x v w = 1 := by
  rw [← SphereLorentz.pullback_roundMetric]
  exact sectionalCurvature_roundPullback (SphereLorentz.diffeomorph c) x v w hLI

/-- Actual conformal curvature produces the factor, exponent and constant coefficient. -/
theorem factor_of_conformal_ricci (u : C^∞⟮𝓡 3, Carrier; ℝ⟯)
    (hRic : ∀ x (v w : TangentSpace (𝓡 3) x),
      ricciTensor (conformalMetric (roundMetric (n := 3)) u) x v w =
        2 * (conformalMetric (roundMetric (n := 3)) u).inner x v w) :
    (PositiveSmoothFunctions.exp (-u)).val = (SphereLorentz.denominator (parameter u)).val ∧
      u = -PositiveSmoothFunctions.log (SphereLorentz.denominator (parameter u)) ∧
      ∀ x, SphereHessian.normalizedHessianCoefficient (PositiveSmoothFunctions.exp (-u)) x +
        (PositiveSmoothFunctions.exp (-u)).val x = LorentzBoost.radius (parameter u) := by
  obtain ⟨a, ha, hH, hE⟩ :=
    SphereHessian.exists_normalizationConstant_of_conformal_ricci u hRic
  have hr := SphereHessian.normalized_hessian_realization a
    (PositiveSmoothFunctions.exp (-u)).val (PositiveSmoothFunctions.exp (-u)).property
    hH (SphereHessian.basisPoint 0) (hE (SphereHessian.basisPoint 0))
  refine ⟨hr.1, ?_, ?_⟩
  · have hp : PositiveSmoothFunctions.exp (-u) =
        SphereLorentz.denominator (parameter u) := Subtype.ext hr.1
    have hu := congrArg (fun L : PositiveSmoothFunctions (EuclideanSpace ℝ (Fin 3)) Carrier =>
      -PositiveSmoothFunctions.log L) hp
    simpa only [PositiveSmoothFunctions.log_exp, neg_neg] using hu
  · intro x
    exact (ha x).symm.trans hr.2.1

/-- The normalized Einstein equation is equivalent to a unique actual Lorentz exponent. -/
theorem conformal_ricci_iff_existsUnique_factor (u : C^∞⟮𝓡 3, Carrier; ℝ⟯) :
    (∀ x (v w : TangentSpace (𝓡 3) x),
      ricciTensor (conformalMetric (roundMetric (n := 3)) u) x v w =
        2 * (conformalMetric (roundMetric (n := 3)) u).inner x v w) ↔
      ∃! c : Ambient, u = -PositiveSmoothFunctions.log (SphereLorentz.denominator c) := by
  constructor
  · intro hRic
    refine ⟨parameter u, (factor_of_conformal_ricci u hRic).2.1, ?_⟩
    intro c hc
    have hp := congrArg parameter hc
    rw [parameter_factor] at hp
    exact hp.symm
  · rintro ⟨c, rfl, _⟩
    exact ricciTensor_factor c

/-- The classified conformal metric is literally the pullback by the extracted Lorentz map. -/
theorem pullback_of_conformal_ricci (u : C^∞⟮𝓡 3, Carrier; ℝ⟯)
    (hRic : ∀ x (v w : TangentSpace (𝓡 3) x),
      ricciTensor (conformalMetric (roundMetric (n := 3)) u) x v w =
        2 * (conformalMetric (roundMetric (n := 3)) u).inner x v w) :
    conformalMetric (roundMetric (n := 3)) u =
      Diffeomorph.pullbackMetricCross (roundMetric (n := 3))
        (SphereLorentz.diffeomorph (parameter u)) := by
  rw [SphereLorentz.pullback_roundMetric]
  exact congrArg (conformalMetric (roundMetric (n := 3)))
    (factor_of_conformal_ricci u hRic).2.1

/-- On these actual sphere metrics the normalized Einstein condition forces curvature one. -/
theorem sectionalCurvature_of_conformal_ricci (u : C^∞⟮𝓡 3, Carrier; ℝ⟯)
    (hRic : ∀ x (v w : TangentSpace (𝓡 3) x),
      ricciTensor (conformalMetric (roundMetric (n := 3)) u) x v w =
        2 * (conformalMetric (roundMetric (n := 3)) u).inner x v w)
    (x : Carrier) (v w : TangentSpace (𝓡 3) x) (hLI : LinearIndependent ℝ ![v, w]) :
    Riemannian.sectionalCurvature (conformalMetric (roundMetric (n := 3)) u) x v w = 1 := by
  rw [pullback_of_conformal_ricci u hRic]
  exact sectionalCurvature_roundPullback (SphereLorentz.diffeomorph (parameter u)) x v w hLI

/-- Fixed sectional curvature one is equivalent to the unique Lorentz exponent. -/
theorem conformal_sectionalCurvature_iff_existsUnique_factor
    (u : C^∞⟮𝓡 3, Carrier; ℝ⟯) :
    (∀ x (v w : TangentSpace (𝓡 3) x), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature (conformalMetric (roundMetric (n := 3)) u) x v w = 1) ↔
      ∃! c : Ambient, u = -PositiveSmoothFunctions.log (SphereLorentz.denominator c) := by
  constructor
  · intro hK
    apply (conformal_ricci_iff_existsUnique_factor u).mp
    intro x v w
    convert ricciTensor_of_sectionalCurvature_eq
      (conformalMetric (roundMetric (n := 3)) u) 1 hK x v w using 1
    norm_num
  · rintro ⟨c, rfl, _⟩
    exact sectionalCurvature_factor c

/-- A supplied actual round representative determines the same canonical exponent. -/
theorem factor_of_pullback (u : C^∞⟮𝓡 3, Carrier; ℝ⟯)
    (Φ : Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Carrier)
    (hΦ : conformalMetric (roundMetric (n := 3)) u =
      Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) Φ) :
    u = -PositiveSmoothFunctions.log (SphereLorentz.denominator (parameter u)) := by
  apply (factor_of_conformal_ricci u ?_).2.1
  intro x v w
  rw [hΦ]
  exact ricciTensor_roundPullback Φ x v w

/-- The normalized Einstein condition is equivalent to being an actual round pullback. -/
theorem conformal_ricci_iff_exists_pullback (u : C^∞⟮𝓡 3, Carrier; ℝ⟯) :
    (∀ x (v w : TangentSpace (𝓡 3) x),
      ricciTensor (conformalMetric (roundMetric (n := 3)) u) x v w =
        2 * (conformalMetric (roundMetric (n := 3)) u).inner x v w) ↔
      ∃ Φ : Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Carrier,
        conformalMetric (roundMetric (n := 3)) u =
          Diffeomorph.pullbackMetricCross (roundMetric (n := 3)) Φ := by
  constructor
  · intro hRic
    exact ⟨SphereLorentz.diffeomorph (parameter u), pullback_of_conformal_ricci u hRic⟩
  · rintro ⟨Φ, hΦ⟩ x v w
    rw [hΦ]
    exact ricciTensor_roundPullback Φ x v w

/-- Positive curvature-one factors are exactly the unique actual Lorentz denominators. -/
theorem positive_sectionalCurvature_iff_existsUnique_denominator
    (L : PositiveSmoothFunctions (EuclideanSpace ℝ (Fin 3)) Carrier) :
    (∀ x (v w : TangentSpace (𝓡 3) x), LinearIndependent ℝ ![v, w] →
      Riemannian.sectionalCurvature
        (conformalMetric (roundMetric (n := 3)) (-PositiveSmoothFunctions.log L)) x v w = 1) ↔
      ∃! c : Ambient, L.val = (SphereLorentz.denominator c).val := by
  constructor
  · intro hK
    obtain ⟨c, hc, _⟩ :=
      (conformal_sectionalCurvature_iff_existsUnique_factor
        (-PositiveSmoothFunctions.log L)).mp hK
    have hL : L = SphereLorentz.denominator c := by
      have he := congrArg (fun u : C^∞⟮𝓡 3, Carrier; ℝ⟯ =>
        PositiveSmoothFunctions.exp (-u)) hc
      simpa only [neg_neg, PositiveSmoothFunctions.exp_log] using he
    refine ⟨c, congrArg Subtype.val hL, ?_⟩
    intro b hb
    exact SphereHessian.denominator_injective (hb.symm.trans (congrArg Subtype.val hL))
  · rintro ⟨c, hc, _⟩
    have hL : L = SphereLorentz.denominator c := Subtype.ext hc
    rw [hL]
    exact sectionalCurvature_factor c

/-- The normalized coefficient of an actual denominator is its radius minus the denominator. -/
theorem normalizedHessianCoefficient_factor (c : Ambient) (x : Carrier) :
    SphereHessian.normalizedHessianCoefficient (SphereLorentz.denominator c) x =
      LorentzBoost.radius c - (SphereLorentz.denominator c).val x := by
  have h := (factor_of_conformal_ricci
    (-PositiveSmoothFunctions.log (SphereLorentz.denominator c)) (ricciTensor_factor c)).2.2 x
  simp only [neg_neg, PositiveSmoothFunctions.exp_log, parameter_factor] at h
  linarith

/-- Extraction is continuous on the full existing smooth-function space. -/
theorem continuous_parameter : Continuous parameter :=
  SphereHessian.continuous_lorentzParameter.comp
    (continuous_subtype_val.comp (PositiveSmoothFunctions.continuous_exp.comp continuous_neg))

/-- Continuous families of logarithmic factors give continuous extracted parameters. -/
theorem continuous_parameter_of_continuous {P : Type*} [TopologicalSpace P]
    {u : P → C^∞⟮𝓡 3, Carrier; ℝ⟯} (hu : Continuous u) :
    Continuous (fun p => parameter (u p)) := continuous_parameter.comp hu

/-- Extraction preserves arbitrary filter limits in the full smooth topology. -/
theorem tendsto_parameter {P : Type*} {l : Filter P}
    {u : P → C^∞⟮𝓡 3, Carrier; ℝ⟯} {u₀ : C^∞⟮𝓡 3, Carrier; ℝ⟯}
    (hu : Tendsto u l (𝓝 u₀)) :
    Tendsto (fun p => parameter (u p)) l (𝓝 (parameter u₀)) :=
  (continuous_parameter.tendsto u₀).comp hu

end SphereConformal
