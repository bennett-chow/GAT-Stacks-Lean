/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.MatchedChart

/-! # Scalar curvature decay of the shifted conformal metric -/

open Set Filter Manifold
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature
noncomputable section
namespace BryantBlueprint.BryantModel
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop
variable (m : BryantModel)

theorem mass_profile_ode (z : ℝ) (hz : 0 ≤ z) :
    6 * (1 - m.polar.scalar z) * (deriv (deriv m.profiles.logFactor) z +
      deriv m.profiles.logFactor z ^ 2) =
      m.polar.scalar z * (1 - 6 * deriv m.profiles.logFactor z) := by
  obtain ⟨hD, _⟩ := m.profiles.model_pullback (E := Euc 4) m.radial m.smoothA m.unitA m.positiveA
    m.smoothV (fun _ => rfl) (fun _ _ => rfl)
  exact m.polar.flat_profile_identity m.normalized m.profiles.logFactor_smooth _ hD hz

/-- The coefficient multiplying the scalar error after a conformal change. -/
def massScalarCoefficient (z : ℝ) := 1 - 6 * deriv m.profiles.logFactor z +
  6 * (deriv (deriv m.profiles.logFactor) z + deriv m.profiles.logFactor z ^ 2)

theorem massScalarCoefficient_pos {z : ℝ} (hz : 0 ≤ z) : 0 < m.massScalarCoefficient z := by
  have h := m.profiles.logFactor_smooth.deriv' (n := ∞)
  exact conformal_coefficient_pos (m.profiles.tip_scalar m.radial)
    (m.profiles.tip_scalar_deriv m.radial) (fun _ hz => (m.reference.range_pos hz).2)
    (h.differentiable (by simp)) ((h.deriv' (n := ∞)).differentiable (by simp) 0)
    m.mass_profile_ode hz

theorem logFactor_mono : MonotoneOn m.profiles.logFactor (Ici 0) :=
  (m.profiles.logFactor_strictMono m.radial m.smoothA m.unitA m.positiveA
    (fun _ _ => rfl)).monotoneOn

/-- On the tail, the coefficient is at most two. This uses the exact flatness ODE, its
positive coefficient, monotonicity of the conformal factor, and the scalar limit zero. -/
theorem massScalarCoefficient_le : ∀ᶠ z in atTop, m.massScalarCoefficient z ≤ 2 := by
  have hlim := tendsto_zero_of_mul_argument m.reference.leading
  filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with z hz hsmall
  have hd := m.logFactor_mono.derivWithin_nonneg (x := z)
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hz)] at hd
  have hcoe : (1 - m.polar.scalar z) * m.massScalarCoefficient z =
      1 - 6 * deriv m.profiles.logFactor z := by
    unfold massScalarCoefficient
    linear_combination m.mass_profile_ode z hz.le
  have hpos := m.massScalarCoefficient_pos hz.le
  change m.polar.scalar z < 1 / 2 at hsmall
  nlinarith [mul_nonneg (show 0 ≤ 1 / 2 - m.polar.scalar z by linarith) hpos.le]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} {s₀ c : ℝ}

/-- Uniform integrable-power tail of the actual scalar in the actual mass chart. -/
theorem massChart_scalar_bound (hs : 0 < s₀) (hc : 0 < s₀ + c) (hc' : 0 ≤ c)
    (e : PartialDiffeomorph I₄ I₄ (Euc 4) M ∞) (he : e.source = {x | s₀ < ‖x‖})
    (hf : ∀ x ∈ e.source, f (e x) = ‖x‖) (hsol : PositiveSolitonChart g f)
    (herr : ShellJetDecay (fun x => metricScalarAt g (e x) - m.polar.scalar (‖x‖ + c))) :
    ∃ C > 0, ∀ᶠ y in L∞,
      |metricScalarAt (m.shiftedMetric g f c) (((m.massChart hs hc).trans e) y)| ≤ C / ‖y‖ ^ 6 := by
  let ψ := m.massChart hs hc
  have ht : Tendsto (norm : Euc 4 → ℝ) L∞ atTop := tendsto_comap
  have herr' := herr.along_radius (ψ := ψ) (ρ := fun s => m.massRadius (s + c))
    (by filter_upwards [eventually_gt_atTop (-c)] with s hz using m.massRadius_pos (by linarith))
    (m.log_shift_massRadius_sublinear c) (m.massChart_tendsto hs hc)
    (by filter_upwards [m.massChart_tail hs hc] with y hy
        rw [m.norm_massChart hs hc hy, sub_add_cancel]
        exact (m.massInverse.2.1 _ ((m.massRadius_pos hc).trans hy)).2.1) 0 6
  let A := Real.exp (-(2 * m.profiles.logFactor 0))
  refine ⟨A * 2, mul_pos (Real.exp_pos _) (by norm_num), ?_⟩
  filter_upwards [m.massChart_tail hs hc, herr',
    (m.massPotential_atTop.comp ht).eventually m.massScalarCoefficient_le] with y hy hb hco
  have heq := hf _ (m.massChart_maps hs hc e he hy)
  have hnorm := m.norm_massChart hs hc hy
  have hz := (m.massInverse.2.1 ‖y‖ ((m.massRadius_pos hc).trans hy)).1
  have hf' : f (e (ψ y)) + c = m.massPotential ‖y‖ := by rw [heq, hnorm, sub_add_cancel]
  have hexp : Real.exp (-(2 * m.profiles.logFactor (m.massPotential ‖y‖))) ≤ A := by
    apply Real.exp_le_exp.mpr
    linarith [m.logFactor_mono (show (0 : ℝ) ∈ Ici 0 from self_mem_Ici) hz.le hz.le]
  have he₀ := hb 0 le_rfl
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at he₀
  change |metricScalarAt (m.shiftedMetric g f c) (e (ψ y))| ≤ _
  rw [hsol.scalar_conformal_shift_eq m.profiles.logFactor_smooth m.mass_profile_ode hc', hf']
  change |Real.exp _ * m.massScalarCoefficient (m.massPotential ‖y‖) *
    (metricScalarAt g (e (ψ y)) - m.polar.scalar (m.massPotential ‖y‖))| ≤ _
  rw [abs_mul, abs_of_pos (mul_pos (Real.exp_pos _) (m.massScalarCoefficient_pos hz.le))]
  have hh : ‖ψ y‖ + c = m.massPotential ‖y‖ := by rw [hnorm, sub_add_cancel]
  change |metricScalarAt g (e (ψ y)) - m.polar.scalar (‖ψ y‖ + c)| ≤ _ at he₀
  rw [hh] at he₀
  calc
    _ ≤ (A * 2) * (1 / ‖y‖ ^ 6) := mul_le_mul
      (mul_le_mul hexp hco (m.massScalarCoefficient_pos hz.le).le (Real.exp_pos _).le)
      he₀ (abs_nonneg _) (by positivity)
    _ = _ := by ring

end BryantBlueprint.BryantModel
