/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitPositivity
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitRestrict
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitParabolicExamples
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimatesExamples

/-!
# Non-vacuity of the positivity of limit conjugate heat densities (lane L4)

- `posDens`: the non-constant positive conjugate heat solution `2 + e^{-4π²(1-σ)} cos 2πθ` of the
  static flat circle (`R = 0`), with its smoothness, equation and bounds.
- `staticCircle_posDens_backward`: the strong maximum principle core
  (`BackwardPositivity.conjugateHeat_exists_pos_on_of_pos`) applied directly on the circle.
- `staticCircle_density_limit_pos`: the headline `exists_density_smooth_limit_pos` applied to the
  local flow limit `HardenedExamples.staticCircleLimit` with `u = posDens`, `σ₀ = 1/2`, `α = 2`:
  every hypothesis is discharged; the limit is `≥ 2` at the centre, positive on `(0, 1/2]` times
  the connected component of the centre, and positive slightly past `1/2` on compacts there.
- `staticCircle_density_limit_pos_on_ball`: task 4 on a D5 ball
  (`pos_on_ball_of_density_limit_pos`).
- `staticCircle_restrict_sub`: the restriction of `staticCircleLimit` along `n ↦ 2n`.
- Two consumer `example`s on an abstract `LocalFlowLimit`: positivity on an open product
  neighbourhood of `(σ₀, centre)` for kernels of total mass at most `1`; and two density limits on
  one common subsequence through `LocalFlowLimit.restrict` (R-L2 A3).
-/

open Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open RicciFlow.Geometry.LocalFlowLimitAdapter.HardenedExamples
open RicciFlow.Analysis.Parabolic
open Bamler.StdParabolic.StaticCircle
open Bamler.StdParabolic.Circle (deriv_deriv_cos_mode)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RicciFlow.Geometry.LocalFlowLimitAdapter.PositivityExamples

/-- The profile `2 + e^{-4π²(1 - σ)} cos 2πx` of a positive conjugate heat solution. -/
def posDensProfile (p : ℝ × ℝ) : ℝ :=
  2 + Real.exp (-(4 * Real.pi ^ 2) * (1 - p.1)) * Real.cos (2 * Real.pi * p.2)

/-- The profile is smooth. -/
theorem contDiff_posDensProfile : ContDiff ℝ ∞ posDensProfile := by
  unfold posDensProfile
  fun_prop

/-- The profile is `1`-periodic in space. -/
theorem posDensProfile_periodic (σ : ℝ) :
    Function.Periodic (fun x => posDensProfile (σ, x)) 1 := by
  intro x
  simp only [posDensProfile, mul_add, mul_one, Real.cos_add_two_pi]

/-- The positive conjugate heat solution `2 + e^{-4π²(1 - σ)} cos 2πθ` on the circle. -/
def posDens (σ : ℝ) (z : AddCircle (1 : ℝ)) : ℝ :=
  (posDensProfile_periodic σ).lift z

/-- The solution at a lifted point. -/
theorem posDens_coe (σ x : ℝ) :
    posDens σ (x : AddCircle (1 : ℝ)) =
      2 + Real.exp (-(4 * Real.pi ^ 2) * (1 - σ)) * Real.cos (2 * Real.pi * x) :=
  rfl

/-- Each slice of the solution is smooth. -/
theorem contMDiff_posDens (σ : ℝ) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (posDens σ) :=
  AddCircle.contMDiff_periodic_lift
    (contDiff_posDensProfile.comp (contDiff_const.prodMk contDiff_id)) (posDensProfile_periodic σ)

/-- The solution is jointly smooth. -/
theorem contMDiff_uncurry_posDens :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry posDens) :=
  AddCircle.contMDiff_periodic_lift_family contDiff_posDensProfile posDensProfile_periodic

/-- For `σ ≤ 1` the solution takes values in `[1, 3]`. -/
theorem posDens_bounds {σ : ℝ} (hσ : σ ≤ 1) (z : AddCircle (1 : ℝ)) :
    1 ≤ posDens σ z ∧ posDens σ z ≤ 3 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [posDens_coe]
  have h1 : 0 ≤ 4 * Real.pi ^ 2 * (1 - σ) := mul_nonneg (by positivity) (by linarith)
  have he : Real.exp (-(4 * Real.pi ^ 2) * (1 - σ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      rw [show -(4 * Real.pi ^ 2) * (1 - σ) = -(4 * Real.pi ^ 2 * (1 - σ)) by ring]
      exact neg_nonpos.mpr h1)
  have he0 := Real.exp_pos (-(4 * Real.pi ^ 2) * (1 - σ))
  have hc1 := Real.cos_le_one (2 * Real.pi * x)
  have hc2 := Real.neg_one_le_cos (2 * Real.pi * x)
  constructor <;> nlinarith

/-- The solution at the base point `0`. -/
theorem posDens_zero (σ : ℝ) : posDens σ 0 = 2 + Real.exp (-(4 * Real.pi ^ 2) * (1 - σ)) := by
  rw [← AddCircle.coe_zero (p := (1 : ℝ)), posDens_coe, mul_zero, Real.cos_zero, mul_one]

/-- **The solution solves the conjugate heat equation of the static circle**:
`∂_σ w = -(Δ w - R w)` with `R = 0`. -/
theorem hasDerivAt_posDens (σ : ℝ) (z : AddCircle (1 : ℝ)) :
    HasDerivAt (fun σ' => posDens σ' z)
      (-(laplacian (LeviCivita (staticCircle σ)) (staticCircle σ) (posDens σ) z -
        metricScalarAt (staticCircle σ) z * posDens σ z)) σ := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  have h0 : metricScalarAt AddCircle.flatMetric (x : AddCircle (1 : ℝ)) = 0 :=
    metricScalarAt_eq_zero_of_finrank_le_one _ (by simp) _
  have hlap : laplacian (LeviCivita AddCircle.flatMetric) AddCircle.flatMetric
      (posDens σ) (x : AddCircle (1 : ℝ)) =
      -(4 * Real.pi ^ 2) * (Real.exp (-(4 * Real.pi ^ 2) * (1 - σ)) *
        Real.cos (2 * Real.pi * x)) := by
    rw [AddCircle.laplacian_flatMetric_coe ((contMDiff_posDens σ).of_le (by simp))]
    have hfun : (fun y : ℝ => posDens σ (y : AddCircle (1 : ℝ))) = fun y =>
        2 + Real.exp (-(4 * Real.pi ^ 2) * (1 - σ)) * Real.cos (2 * Real.pi * y) := rfl
    have hd1 : deriv (fun y : ℝ =>
          2 + Real.exp (-(4 * Real.pi ^ 2) * (1 - σ)) * Real.cos (2 * Real.pi * y)) =
        deriv (fun y : ℝ =>
          Real.exp (-(4 * Real.pi ^ 2) * (1 - σ)) * Real.cos (2 * Real.pi * y)) := by
      funext y
      exact deriv_const_add _
    rw [hfun, hd1, deriv_deriv_cos_mode]
  change HasDerivAt (fun s => posDens s (x : AddCircle (1 : ℝ)))
    (-(laplacian (LeviCivita AddCircle.flatMetric) AddCircle.flatMetric
        (posDens σ) (x : AddCircle (1 : ℝ)) -
      metricScalarAt AddCircle.flatMetric (x : AddCircle (1 : ℝ)) *
        posDens σ (x : AddCircle (1 : ℝ)))) σ
  rw [hlap, h0]
  have h := ((((hasDerivAt_id' σ).const_sub 1).const_mul
    (-(4 * Real.pi ^ 2))).exp.mul_const (Real.cos (2 * Real.pi * x))).const_add 2
  have h' : HasDerivAt (fun s => posDens s (x : AddCircle (1 : ℝ)))
      (Real.exp (-(4 * Real.pi ^ 2) * (1 - σ)) * (-(4 * Real.pi ^ 2) * -1) *
        Real.cos (2 * Real.pi * x)) σ := h
  exact h'.congr_deriv (by ring)

/-- **The strong maximum principle core on the static circle** (task 3, non-vacuity of
`BackwardPositivity.conjugateHeat_exists_pos_on_of_pos`): for the static flat circle on
`(0, 1)`, the solution `posDens` (positive at `(1/2, 0)`) and the compact circle itself, there is
`ε > 0` with `posDens > 0` on `(0, min(1, 1/2 + ε)) × S¹`. -/
theorem staticCircle_posDens_backward :
    ∃ ε > 0, ∀ σ ∈ Ioo (0 : ℝ) 1, σ < 1 / 2 + ε → ∀ z : AddCircle (1 : ℝ), 0 < posDens σ z := by
  have hg : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) ∞
      (fun p : ℝ × AddCircle (1 : ℝ) => (⟨p.2, (staticCircle p.1).inner p.2⟩ :
        Bundle.TotalSpace (ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
          (fun x => TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ)))
      (Ioo 0 1 ×ˢ univ) :=
    (AddCircle.flatMetric.contMDiff.comp contMDiff_snd).contMDiffOn
  have hR : ContinuousOn (fun p : ℝ × AddCircle (1 : ℝ) => metricScalarAt (staticCircle p.1) p.2)
      (Ioo 0 1 ×ˢ univ) := by
    refine (continuousOn_const (c := (0 : ℝ))).congr fun p _ => ?_
    exact metricScalarAt_eq_zero_of_finrank_le_one _ (by simp) _
  obtain ⟨ε, hε, h⟩ := BackwardPositivity.conjugateHeat_exists_pos_on_of_pos staticCircle hg
    isOpen_univ isPreconnected_univ hR posDens contMDiff_uncurry_posDens.contMDiffOn
    (fun σ hσ z _ => zero_le_one.trans (posDens_bounds hσ.2.le z).1)
    (fun σ _ z _ => hasDerivAt_posDens σ z) (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)
    (mem_univ (0 : AddCircle (1 : ℝ))) (by rw [posDens_zero]; positivity) isCompact_univ
    subset_rfl
  exact ⟨ε, hε, fun σ hσ hσε z => h σ hσ hσε z (mem_univ z)⟩

/-- The total slice mass of `posDens` on the static circle is at most `3 · vol`. -/
theorem lintegral_posDens_le {σ : ℝ} (hσ : σ ≤ 1) :
    ∫⁻ z, ENNReal.ofReal (posDens σ z) ∂riemannianVolumeMeasure 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))
        AddCircle.flatMetric ≤
      ENNReal.ofReal (3 * (riemannianVolumeMeasure 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))
        AddCircle.flatMetric univ).toReal) := by
  have hfin : IsFiniteMeasure (riemannianVolumeMeasure 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))
      AddCircle.flatMetric) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  calc ∫⁻ z, ENNReal.ofReal (posDens σ z) ∂riemannianVolumeMeasure 𝓘(ℝ, ℝ)
        (AddCircle (1 : ℝ)) AddCircle.flatMetric
      ≤ ∫⁻ _, ENNReal.ofReal 3 ∂riemannianVolumeMeasure 𝓘(ℝ, ℝ)
        (AddCircle (1 : ℝ)) AddCircle.flatMetric :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal (posDens_bounds hσ z).2
    _ = ENNReal.ofReal 3 * riemannianVolumeMeasure 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))
        AddCircle.flatMetric univ := lintegral_const _
    _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
          ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- **Claim 9.23.2 (qualitative) on the static circle** (non-vacuity of
`exists_density_smooth_limit_pos`): with `u = posDens` (non-constant, `R = 0`), `σ₀ = 1/2` and
`α = 2` (`posDens σ 0 ≥ 2` at the base points `0`), the density limit `v` on
`(0, 1) × domain` is `≥ 2` at `(1/2, centre)`, positive on `(0, 1/2]` times the connected
component of the centre, and positive slightly past `1/2` on every compact subset of it. -/
theorem staticCircle_density_limit_pos :
    ∃ (φ : ℕ → ℕ) (v : ℝ × staticCircleLimit.Q → ℝ), StrictMono φ ∧
      (∀ σ ∈ Ioo ((-1 + 1) / 2 : ℝ) 1, ∀ x : staticCircleLimit.domain,
        HasDerivAt (fun σ' => v (σ', x.val))
          (-(laplacian (LeviCivita (staticCircleLimit.limit σ)) (staticCircleLimit.limit σ)
              (fun z : staticCircleLimit.domain => v (σ, z.val)) x -
            metricScalarAt (staticCircleLimit.limit σ) x * v (σ, x.val))) σ) ∧
      2 ≤ v (1 / 2, staticCircleLimit.center) ∧
      (∀ σ ∈ Ioc ((-1 + 1) / 2 : ℝ) (1 / 2),
        ∀ q ∈ connectedComponent (⟨staticCircleLimit.center, staticCircleLimit.center_mem⟩ :
          staticCircleLimit.domain), 0 < v (σ, q.val)) ∧
      ∀ K : Set staticCircleLimit.domain, IsCompact K →
        K ⊆ connectedComponent (⟨staticCircleLimit.center, staticCircleLimit.center_mem⟩ :
          staticCircleLimit.domain) →
        ∃ ε > 0, ∀ σ ∈ Ioo ((-1 + 1) / 2 : ℝ) 1, σ < 1 / 2 + ε → ∀ q ∈ K, 0 < v (σ, q.val) := by
  have : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩
  obtain ⟨φ, v, hφ, -, -, hvpde, -, hα, hpos, hε⟩ :=
    staticCircleLimit.exists_density_smooth_limit_pos
      (D := RealTimeInterval.closed (-1) 1 (by norm_num))
      (fun _ => isSolutionOn_staticCircle (show (-1 : ℝ) < 1 by norm_num))
      (fun _ hσ => ⟨by linarith [hσ.1], hσ.2⟩) (fun _ hσ => ⟨by linarith [hσ.1], hσ.2⟩)
      (fun _ => posDens)
      (M₀ := 3 * (riemannianVolumeMeasure 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) AddCircle.flatMetric
        univ).toReal) (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
      (fun _ => contMDiff_uncurry_posDens.contMDiffOn)
      (fun _ σ _ z => hasDerivAt_posDens σ z)
      (fun _ σ hσ z => zero_le_one.trans (posDens_bounds hσ.2.le z).1)
      (fun _ σ hσ => (setLIntegral_le_lintegral _ _).trans (lintegral_posDens_le hσ.2.le))
      (show (1 / 2 : ℝ) ∈ Ioo ((-1 + 1) / 2) 1 by norm_num) two_pos
      (fun α' hα' => Eventually.of_forall fun _ => by
        rw [posDens_zero]
        linarith [Real.exp_pos (-(4 * Real.pi ^ 2) * (1 - 1 / 2))])
  exact ⟨φ, v, hφ, hvpde, hα, hpos, hε⟩

/-- **Task 4 on a D5 ball of the static circle's limit** (non-vacuity of
`pos_on_ball_of_density_limit_pos`): for the density limit of `posDens` and a connected
relatively compact ball `B` about the centre, `v > 0` on `(0, 1/2] × B` and on
`(0, min(1, 1/2 + ε)) × closure(B)` for some `ε > 0`. -/
theorem staticCircle_density_limit_pos_on_ball :
    ∃ (v : ℝ × staticCircleLimit.Q → ℝ) (ρ : ℝ) (B : staticCircleLimit.Ball
        ⟨staticCircleLimit.center, staticCircleLimit.center_mem⟩ ρ),
      (∀ z ∈ Ioc ((-1 + 1) / 2 : ℝ) (1 / 2) ×ˢ
        (Subtype.val '' (B.opens : Set staticCircleLimit.domain)), 0 < v z) ∧
      ∃ ε > 0, ∀ z ∈ (Ioo ((-1 + 1) / 2 : ℝ) 1 ∩ Iio (1 / 2 + ε)) ×ˢ
        closure (Subtype.val '' (B.opens : Set staticCircleLimit.domain)), 0 < v z := by
  have : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩
  obtain ⟨φ, v, hφ, hvs, hvl, hvpde, hv0, hα, -, -⟩ :=
    staticCircleLimit.exists_density_smooth_limit_pos
      (D := RealTimeInterval.closed (-1) 1 (by norm_num))
      (fun _ => isSolutionOn_staticCircle (show (-1 : ℝ) < 1 by norm_num))
      (fun _ hσ => ⟨by linarith [hσ.1], hσ.2⟩) (fun _ hσ => ⟨by linarith [hσ.1], hσ.2⟩)
      (fun _ => posDens)
      (M₀ := 3 * (riemannianVolumeMeasure 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) AddCircle.flatMetric
        univ).toReal) (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
      (fun _ => contMDiff_uncurry_posDens.contMDiffOn)
      (fun _ σ _ z => hasDerivAt_posDens σ z)
      (fun _ σ hσ z => zero_le_one.trans (posDens_bounds hσ.2.le z).1)
      (fun _ σ hσ => (setLIntegral_le_lintegral _ _).trans (lintegral_posDens_le hσ.2.le))
      (show (1 / 2 : ℝ) ∈ Ioo ((-1 + 1) / 2) 1 by norm_num) two_pos
      (fun α' hα' => Eventually.of_forall fun _ => by
        rw [posDens_zero]
        linarith [Real.exp_pos (-(4 * Real.pi ^ 2) * (1 - 1 / 2))])
  obtain ⟨ρ₀, hρ₀, hB⟩ :=
    staticCircleLimit.exists_ball ⟨staticCircleLimit.center, staticCircleLimit.center_mem⟩
  obtain ⟨B⟩ := hB ρ₀ hρ₀ le_rfl
  exact ⟨v, ρ₀, B, staticCircleLimit.pos_on_ball_of_density_limit_pos hvs hvpde hv0
    (show (1 / 2 : ℝ) ∈ Ioo ((-1 + 1) / 2) 1 by norm_num) B B.mem
    (two_pos.trans_le hα)⟩

/-- **The restriction of the static circle's limit along `n ↦ 2n`** (non-vacuity of
`LocalFlowLimit.restrict`): its subsequence is `n ↦ sub (2n)`, its limit flow and domain are those
of `staticCircleLimit`. -/
theorem staticCircle_restrict_sub (k : ℕ) :
    (staticCircleLimit.restrict (fun n => 2 * n) (strictMono_mul_left_of_pos two_pos)).sub k =
        staticCircleLimit.sub (2 * k) ∧
      (staticCircleLimit.restrict (fun n => 2 * n)
        (strictMono_mul_left_of_pos two_pos)).limit = staticCircleLimit.limit :=
  ⟨rfl, rfl⟩

section Consumer

universe u

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)] [NeZero (Module.finrank ℝ E)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t : ℝ}
  {hst : s < t} {r R : ℝ}

/- **Consumer (L7 shape): an open product neighbourhood of positivity.** For conjugate heat
kernels of total mass at most `1` on an abstract local flow limit, with the base-point lower bound
at an interior time `σ₀`, the density limit is positive on `((s + t)/2, min(t, σ₀ + ε))` times
the closure of a connected relatively compact ball about the centre. -/
example (L : LocalFlowLimit g y hst r R) {D : RealTimeInterval}
    (hS : ∀ k, IsSolutionOn (toSolutionOn (g (L.sub k)) D))
    (hslab : Icc ((s + t) / 2) t ⊆ D.carrier) (hreg : Ioo ((s + t) / 2) t ⊆ D.regular)
    (u : ∀ i, ℝ → M i → ℝ)
    (hu : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u i)) (Ioo ((s + t) / 2) t ×ˢ univ))
    (hPDE : ∀ i, ∀ σ ∈ Ioo ((s + t) / 2) t, ∀ x,
      HasDerivAt (fun σ' => u i σ' x)
        (-(laplacian (LeviCivita (g i σ)) (g i σ) (u i σ) x -
          metricScalarAt (g i σ) x * u i σ x)) σ)
    (hu0 : ∀ i, ∀ σ ∈ Ioo ((s + t) / 2) t, ∀ x, 0 ≤ u i σ x)
    (hmass : ∀ i, ∀ σ ∈ Ioo ((s + t) / 2) t,
      ∫⁻ x, ENNReal.ofReal (u i σ x) ∂riemannianVolumeMeasure 𝓘(ℝ, E) (M i) (g i σ) ≤ 1)
    {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo ((s + t) / 2) t) {α : ℝ} (hα0 : 0 < α)
    (hα : ∀ α' < α, ∀ᶠ i in atTop, α' ≤ u i σ₀ (y i)) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × L.Q → ℝ) (ρ : ℝ) (B : L.Ball ⟨L.center, L.center_mem⟩ ρ) (ε : ℝ),
      StrictMono φ ∧ 0 < ε ∧
      TendstoLocallyUniformlyOn (fun n => L.pullbackFun u (φ n)) v atTop
        (Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q)) ∧
      ∀ σ ∈ Ioo ((s + t) / 2) t, σ < σ₀ + ε →
        ∀ q ∈ closure (B.opens : Set L.domain), 0 < v (σ, q.val) := by
  have : LocallyConnectedSpace L.domain := ChartedSpace.locallyConnectedSpace E L.domain
  obtain ⟨φ, v, hφ, -, hvl, -, -, -, -, hε⟩ :=
    L.exists_density_smooth_limit_pos hS hslab hreg u zero_le_one
      (fun k => hu (L.sub k)) (fun k => hPDE (L.sub k)) (fun k => hu0 (L.sub k))
      (fun k σ hσ => (setLIntegral_le_lintegral _ _).trans
        ((hmass (L.sub k) σ hσ).trans ENNReal.ofReal_one.symm.le)) hσ₀ hα0
      (fun α' h => L.strictMono_sub.tendsto_atTop.eventually (hα α' h))
  obtain ⟨ρ₀, hρ₀, hB⟩ := L.exists_ball ⟨L.center, L.center_mem⟩
  obtain ⟨B⟩ := hB ρ₀ hρ₀ le_rfl
  obtain ⟨ε, hε0, hεpos⟩ := hε _ B.isCompact_closure
    (B.isConnected.closure.isPreconnected.subset_connectedComponent (subset_closure B.mem))
  exact ⟨φ, v, ρ₀, B, ε, hφ, hε0, hvl, hεpos⟩

/- **Consumer (L5/L6 shape): two density limits on one common subsequence** through
`LocalFlowLimit.restrict` (R-L2 A3). The second headline is applied to `L.restrict φ₁ hφ₁`; both
limits are then taken along `n ↦ φ₁ (φ₂ n)`. -/
example (L : LocalFlowLimit g y hst r R) {D : RealTimeInterval}
    (hS : ∀ i, IsSolutionOn (toSolutionOn (g i) D))
    (hslab : Icc ((s + t) / 2) t ⊆ D.carrier) (hreg : Ioo ((s + t) / 2) t ⊆ D.regular)
    (u₁ u₂ : ∀ i, ℝ → M i → ℝ)
    (hu : ∀ j : Fin 2, ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (![u₁, u₂] j i)) (Ioo ((s + t) / 2) t ×ˢ univ))
    (hPDE : ∀ j : Fin 2, ∀ i, ∀ σ ∈ Ioo ((s + t) / 2) t, ∀ x,
      HasDerivAt (fun σ' => ![u₁, u₂] j i σ' x)
        (-(laplacian (LeviCivita (g i σ)) (g i σ) (![u₁, u₂] j i σ) x -
          metricScalarAt (g i σ) x * ![u₁, u₂] j i σ x)) σ)
    (hu0 : ∀ j : Fin 2, ∀ i, ∀ σ ∈ Ioo ((s + t) / 2) t, ∀ x, 0 ≤ ![u₁, u₂] j i σ x)
    (hmass : ∀ j : Fin 2, ∀ i, ∀ σ ∈ Ioo ((s + t) / 2) t,
      ∫⁻ x, ENNReal.ofReal (![u₁, u₂] j i σ x)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) (M i) (g i σ) ≤ 1) :
    ∃ (ψ : ℕ → ℕ) (v₁ v₂ : ℝ × L.Q → ℝ), StrictMono ψ ∧
      TendstoLocallyUniformlyOn (fun n => L.pullbackFun u₁ (ψ n)) v₁ atTop
        (Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q)) ∧
      TendstoLocallyUniformlyOn (fun n => L.pullbackFun u₂ (ψ n)) v₂ atTop
        (Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q)) := by
  obtain ⟨φ₁, v₁, hφ₁, -, hv₁, -⟩ :=
    L.exists_density_smooth_limit_of_total_mass (fun k => hS (L.sub k)) hslab hreg u₁
      zero_le_one (fun k => hu 0 (L.sub k)) (fun k => hPDE 0 (L.sub k))
      (fun k => hu0 0 (L.sub k))
      (fun k σ hσ => (hmass 0 (L.sub k) σ hσ).trans ENNReal.ofReal_one.symm.le)
  obtain ⟨φ₂, v₂, hφ₂, -, hv₂, -⟩ :=
    (L.restrict φ₁ hφ₁).exists_density_smooth_limit_of_total_mass
      (fun k => hS (L.sub (φ₁ k))) hslab hreg u₂ zero_le_one
      (fun k => hu 1 (L.sub (φ₁ k))) (fun k => hPDE 1 (L.sub (φ₁ k)))
      (fun k => hu0 1 (L.sub (φ₁ k)))
      (fun k σ hσ => (hmass 1 (L.sub (φ₁ k)) σ hσ).trans ENNReal.ofReal_one.symm.le)
  refine ⟨φ₁ ∘ φ₂, v₁, v₂, hφ₁.comp hφ₂, ?_, hv₂⟩
  intro w hw x hx
  obtain ⟨T, hT, hev⟩ := hv₁ w hw x hx
  exact ⟨T, hT, hφ₂.tendsto_atTop.eventually hev⟩

end Consumer

end RicciFlow.Geometry.LocalFlowLimitAdapter.PositivityExamples

end
