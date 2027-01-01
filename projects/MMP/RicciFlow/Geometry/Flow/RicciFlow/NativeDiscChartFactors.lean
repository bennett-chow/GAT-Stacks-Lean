/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscAmbientFunctions

/-! # Local divisor equations on the physical charts -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

/-- Transport the divisor equations from a centered crossing
chart to the given physical chart. The chosen common neighborhood
can be required to lie inside any prescribed neighborhood. -/
def nativeDiscChartFactorsContract (c : OpenPartialHomeomorph M E) : Prop :=
  c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M →
  ∀ {ι : Type*} [Fintype ι] (r : M → ι → ℝ),
    (∀ i, ContMDiff II 𝓘(ℝ) ∞ (fun x => r x i)) →
    ∀ (n : ℕ) (p : M), p ∈ c.source →
    ∀ (χ : OpenPartialHomeomorph M (Model (n + 2))), p ∈ χ.source → χ p = 0 →
    ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, Model (n + 2)) ∞ χ χ.source →
    ∀ (I : Finset ι) (j : ι → Fin (n + 2)), nativeDiscAxisGerms r p χ I j →
    ∀ A ∈ 𝓝 (c p), ∃ U : Set E, IsOpen U ∧ c p ∈ U ∧ U ⊆ A ∧
      ∀ i, ∃ (L : E → ℝ) (D : E → ℂ), ContDiffOn ℝ 2 L U ∧ AnalyticOnNhd ℂ D U ∧
        ∀ z ∈ U, r (c.symm z) i = Real.exp (L z) * ‖D z‖ ^ 2

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- In an active direction transport the complex coordinate
and take the logarithm of its positive multiplier. On an
inactive component use the factor itself and the constant one. -/
theorem native_disc_chart_factors (c : OpenPartialHomeomorph M E) :
    nativeDiscChartFactorsContract c := by
  intro hc ι _ r hr n p hp χ hp' h₀ hχ I j haxis A hA
  have hcp := c.map_source hp
  have hpc : c.symm (c p) = p := c.left_inv hp
  have hnear : ∀ᶠ z in 𝓝 (c p), z ∈ c.target ∧ c.symm z ∈ χ.source :=
    (c.open_target.eventually_mem hcp).and ((c.continuousAt_symm hcp).eventually
      (χ.open_source.eventually_mem (hpc.symm ▸ hp')))
  let Y := χ ∘ c.symm
  have hY (z) (hz : z ∈ c.target) (hz' : c.symm z ∈ χ.source) : ContDiffAt ℂ ∞ Y z :=
    contMDiffAt_iff_contDiffAt.mp ((hχ.contMDiffAt (χ.open_source.mem_nhds hz')).comp z
      (contMDiffAt_symm_of_mem_maximalAtlas hc hz))
  have hlim : Tendsto Y (𝓝 (c p)) (𝓝 0) := by
    have hy := (hY _ hcp hnear.self_of_nhds.2).continuousAt.tendsto
    rwa [show Y (c p) = 0 by simp [Y, hpc, h₀]] at hy
  have he (i : ι) : ∃ (L : E → ℝ) (D : E → ℂ), ∀ᶠ z in 𝓝 (c p),
      ContDiffAt ℝ 2 L z ∧ ContDiffAt ℂ ∞ D z ∧
      r (c.symm z) i = Real.exp (L z) * ‖D z‖ ^ 2 := by
    by_cases hi : i ∈ I
    · obtain ⟨u, hpos, hu⟩ := haxis.2 i hi
      have hv := hu.self_of_nhds.1.continuousAt.eventually (lt_mem_nhds hpos)
      refine ⟨fun z => Real.log (u (Y z)), (coord n (j i)) ∘ Y, ?_⟩
      filter_upwards [hnear, hlim.eventually hu, hlim.eventually hv] with z hz he hv'
      have hy := hY z hz.1 hz.2
      refine ⟨((he.1.comp z (hy.restrict_scalars ℝ)).log hv'.ne').of_le (by decide),
        (coord n (j i)).contDiff.contDiffAt.comp z hy, ?_⟩
      rw [Real.exp_log hv']
      simpa only [Y, Function.comp_apply, χ.left_inv hz.2] using he.2
    let u := fun z => r (c.symm z) i
    have hu (z) (hz : z ∈ c.target) : ContDiffAt ℝ ∞ u z :=
      contMDiffAt_iff_contDiffAt.mp ((hr i _).comp z
        (contMDiffAt_symm_of_mem_maximalAtlas (ComplexManifold.maximalAtlas_real hc) hz))
    have hpos : 0 < u (c p) := by unfold u; rw [hpc]; exact haxis.1 i hi
    refine ⟨fun z => Real.log (u z), fun _ => 1, ?_⟩
    filter_upwards [hnear, (hu _ hcp).continuousAt.eventually (lt_mem_nhds hpos)] with z hz hv
    exact ⟨((hu z hz.1).log hv.ne').of_le (by decide), contDiffAt_const, by
      rw [Real.exp_log hv, norm_one, one_pow, mul_one]⟩
  choose L D hLD using he
  obtain ⟨U, hs, ho, hpU⟩ := mem_nhds_iff.mp
    ((eventually_mem_set.mpr hA).and (eventually_all.mpr hLD))
  refine ⟨U, ho, hpU, fun _ h => (hs h).1, ?_⟩
  intro i
  exact ⟨L i, D i, fun _ h => ((hs h).2 i).1.contDiffWithinAt,
    native_disc_chart_analytic (D i) U ho (fun _ h => ((hs h).2 i).2.1),
    fun _ h => ((hs h).2 i).2.2⟩

end DifferentialGeometry.PDE.RicciFlow
end
