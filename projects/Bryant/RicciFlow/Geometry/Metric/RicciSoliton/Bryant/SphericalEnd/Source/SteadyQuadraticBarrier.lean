/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyHeatSupersolution

/-! # A quadratic physical supersolution and recovery of unbounded initial moments -/
noncomputable section
open Set Filter MeasureTheory Manifold Topology
open scoped Manifold Topology ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
namespace BryantBlueprint.SphericalEnd

/-- Compactly supported approximations agreeing with the test on an
exhaustion and with uniformly bounded integrals recover its full moment.
The conclusion includes integrability of the possibly unbounded test. -/
theorem integrable_le_of_compact_covering_tests {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (v : X → ℝ) (hc : Continuous v) (hn : ∀ x, 0 ≤ v x)
    {C : ℝ} (hC : 0 ≤ C)
    (htest : ∀ n : ℕ, ∃ u : X → ℝ, Continuous u ∧ HasCompactSupport u ∧ (∀ x, 0 ≤ u x) ∧
      EqOn u v (compactCovering X n) ∧ ∫ x, u x ∂μ ≤ C) :
    Integrable v μ ∧ ∫ x, v x ∂μ ≤ C := by
  choose u hu hs hp he hb using htest
  let F := fun n x => ENNReal.ofReal (u n x)
  have hlim (x : X) : liminf (fun n => F n x) atTop = ENNReal.ofReal (v x) := by
    apply Tendsto.liminf_eq
    obtain ⟨N,hN⟩ := exists_mem_compactCovering x
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_ge_atTop N] with n hn'
    exact congrArg ENNReal.ofReal (he n (compactCovering_subset X hn' hN))
  have hfat := lintegral_liminf_le (μ := μ) (u := atTop) (f := F)
    (fun n => (hu n).measurable.ennreal_ofReal)
  simp only [hlim] at hfat
  have hfinal := hfat.trans (liminf_le_of_frequently_le' (Frequently.of_forall fun n => by
    change (∫⁻ x, ENNReal.ofReal (u n x) ∂μ) ≤ ENNReal.ofReal C
    rw [← ofReal_integral_eq_lintegral_ofReal ((hu n).integrable_of_hasCompactSupport (hs n))
      (Eventually.of_forall (hp n))]
    exact ENNReal.ofReal_le_ofReal (hb n)))
  have hnn : 0 ≤ᵐ[μ] v := Eventually.of_forall hn
  have hi : Integrable v μ := ⟨hc.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hnn).mpr (hfinal.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hnn] at hfinal
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hfinal

/-- The time derivative of the drifting quadratic barrier on a slab starting at b. -/
theorem hasDerivAt_squareHeightBarrier_time (y F E b r : ℝ) :
    HasDerivAt (fun z => (y-F+E*(z-b))^2 + 2*E*(z-b)) (2*(y-F+E*(r-b))*E+2*E) r := by
  have htime := (hasDerivAt_id r).sub_const b
  have h := (((htime.const_mul E).const_add (y-F)).pow 2).add (htime.const_mul (2*E))
  convert h using 1 <;> first | rfl | dsimp; ring

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄, M; ℝ⟯)

/-- The forward heat supersolution for the square of the potential relative
to an arbitrary real center, on the original unnormalized scale. -/
def squareHeightBarrier (F E r : ℝ) : C^∞⟮I₄, M; ℝ⟯ :=
  let ψ := fun u : ℝ => (u-F+E*r)^2 + 2*E*r
  ⟨ψ ∘ f,((((contDiff_id.sub contDiff_const).add contDiff_const).pow 2).add
    contDiff_const).contMDiff.comp f.contMDiff⟩

theorem weighted_squareHeightBarrier_le [T3Space M] {E : ℝ}
    (hE : ∀ x, hamiltonEnergy g f x = E) (hs : gradientRicciSoliton g (-f) 0)
    (hR : ∀ x, 0 ≤ metricScalarAt g x) (F r : ℝ) (x : M) :
    weightedLaplacian g (-f) (squareHeightBarrier f F E r) x ≤ 2*(f x-F+E*r)*E+2*E := by
  let ψ := fun u : ℝ => (u-F+E*r)^2 + 2*E*r
  have hψ : ContDiff ℝ ∞ ψ :=
    ((((contDiff_id.sub contDiff_const).add contDiff_const).pow 2).add contDiff_const)
  have hd : deriv ψ = fun z => 2*(z-F+E*r) := by
    funext z
    convert (((((hasDerivAt_id z).sub_const F).add_const (E*r)).pow 2).add_const (2*E*r)).deriv
      using 1 <;> simp [ψ]
  have hdd (z : ℝ) : deriv (deriv ψ) z = 2 := by
    rw [hd]
    simpa only [id_eq,mul_one] using
      (((hasDerivAt_id z).sub_const F).add_const (E*r)).const_mul 2 |>.deriv
  have hb : normGradSqFun g f x ≤ E := by
    rw [← hE x]
    exact le_add_of_nonneg_left (hR x)
  change weightedLaplacian g (-f) ⟨ψ ∘ f,_⟩ x ≤ _
  rw [weightedLaplacian_scalar_comp g (-f) f hψ x,hdd,hd,weightedLaplacian_outward_eq_energy,hE]
  · linarith only [hb]
  · exact hs

end BryantBlueprint.SphericalEnd
