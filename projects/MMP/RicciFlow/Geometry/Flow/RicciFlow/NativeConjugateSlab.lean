/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeConjugateOrder

/-! # Uniform control of the reverse initial trace -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- One compact set controls the missing part of every density with the given cap. -/
def nativeRestrictionTailContract (g : SmoothRiemannianMetric I M) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  IsFiniteMeasure μ → ∀ (B ε : ℝ), 0 ≤ B → 0 < ε →
    ∃ C : Set M, IsCompact C ∧ ∀ W : TopologicalSpace.Opens M, C ⊆ (W : Set M) →
      let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
      let R := (exists_unique_scalar_open_L2_restriction g W).choose
      ∀ h : Lp ℝ 2 μ, (∀ᵐ x ∂μ, 0 ≤ h x ∧ h x ≤ B) →
        let l := scalarOpenL2Isometry g W (R h)
        (∀ᵐ x ∂μ, 0 ≤ l x ∧ l x ≤ h x) ∧
        (∫ x, |h x - l x| ∂μ) ≤ ε ∧ (∫ x, (h x - l x) ^ 2 ∂μ) ≤ B * ε


/-- Use a compact set for the final volume before seeing any density.
The actual extension of the restriction is the indicator almost everywhere. -/
theorem native_restriction_tail (g : SmoothRiemannianMetric I M) :
    nativeRestrictionTailContract g := by
  unfold nativeRestrictionTailContract
  intro μ hμ B ε hb he
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  have hp : 0 < B + 1 := by positivity
  have hδ := div_pos he hp
  obtain ⟨C, _, hC, hc⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt
    (μ := μ) (measure_ne_top μ _) (ENNReal.ofReal_pos.mpr hδ).ne'
  rw [show (univ : Set M) \ C = Cᶜ by ext; simp] at hc
  have hsmall : μ.real Cᶜ * B ≤ ε := by
    have hd : μ.real Cᶜ < ε / (B + 1) := by
      rw [← ENNReal.ofReal_lt_ofReal_iff hδ, ofReal_measureReal]
      exact hc
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      measureReal_nonneg).trans ((lt_div_iff₀ hp).mp hd).le
  refine ⟨C, hC, ?_⟩
  intro W hW _σ R h hh l
  have hR := (exists_unique_scalar_open_L2_restriction g W).choose_spec.1
  have hle : ∀ᵐ x ∂μ, 0 ≤ l x ∧ l x ≤ h x :=
    (hR.2.2.2.2.2 h (hh.mono fun _ hx => hx.1)).2
  have hmeas := hC.measurableSet.compl
  have hi : Integrable (fun x => |h x - l x|) μ :=
    (((Lp.memLp h).integrable (by norm_num)).sub
      ((Lp.memLp l).integrable (by norm_num))).abs
  have hmass : (∫ x, |h x - l x| ∂μ) ≤ ε := by
    refine le_trans (integral_mono_ae hi ((integrable_const B).indicator hmeas) ?_) ?_
    · have hEq : (l : M → ℝ) =ᵐ[μ] (W : Set M).indicator (h : M → ℝ) := hR.2.2.2.2.1 h
      filter_upwards [hEq, hle, hh] with x hx hy hz
      by_cases hxc : x ∈ C
      · rw [hx, indicator_of_mem (hW hxc), sub_self, abs_zero,
          indicator_of_notMem (notMem_compl_iff.mpr hxc)]
      rw [indicator_of_mem (mem_compl hxc), abs_of_nonneg (sub_nonneg.mpr hy.2)]
      exact (sub_le_self _ hy.1).trans hz.2
    rw [integral_indicator_const B hmeas, smul_eq_mul]
    exact hsmall
  refine ⟨hle, hmass, le_trans ?_ (mul_le_mul_of_nonneg_left hmass hb)⟩
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (hi.const_mul B) ?_
  filter_upwards [hle, hh] with x hx hy
  rw [abs_of_nonneg (sub_nonneg.mpr hx.2), sq]
  exact mul_le_mul_of_nonneg_right ((sub_le_self _ hx.1).trans hy.2) (sub_nonneg.mpr hx.2)

end DifferentialGeometry.PDE.RicciFlow
end
