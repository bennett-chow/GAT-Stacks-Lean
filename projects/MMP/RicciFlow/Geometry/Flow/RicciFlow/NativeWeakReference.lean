/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeSignedForcing

/-! # Weak continuity in one reference space -/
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

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem

/-- Represent a family of capped probabilities against a single
physical volume. Compact smooth tests determine every weak pairing. -/
def nativeWeakReferenceContract (g : SmoothRiemannianMetric I M) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  IsFiniteMeasure μ → ∀ (J : Set ℝ) (ν : ℝ → Measure M) (C : ℝ), 0 ≤ C →
    (∀ t ∈ J, IsProbabilityMeasure (ν t) ∧ ν t ≤ ENNReal.ofReal C • μ) →
    (∀ f : C^∞⟮I, M; ℝ⟯, HasCompactSupport f →
      ContinuousOn (fun t => ∫ x, f x ∂ν t) J) →
    ∃ v : ℝ → Lp ℝ 2 μ,
      (∀ t ∈ J, (∀ᵐ x ∂μ, v t x ∈ Icc 0 C) ∧ ‖v t‖ ^ 2 ≤ C ∧
        (∀ f : M → ℝ, (∫ x, v t x * f x ∂μ) = ∫ x, f x ∂ν t)) ∧
      ∀ h : Lp ℝ 2 μ, ContinuousOn (fun t => ⟪v t, h⟫_ℝ) J

open private real_l2_pair from RicciFlow.Geometry.Flow.RicciFlow.NativePositiveForwardOperator

private lemma capped_class {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsProbabilityMeasure ν] {C : ℝ} (hc : 0 ≤ C)
    (h : ν ≤ ENNReal.ofReal C • μ) :
    ∃ v : Lp ℝ 2 μ, (∀ᵐ x ∂μ, v x ∈ Icc 0 C) ∧ ‖v‖ ^ 2 ≤ C ∧
      ∀ f : X → ℝ, (∫ x, v x * f x ∂μ) = ∫ x, f x ∂ν := by
  have ha := Measure.absolutelyContinuous_of_le_smul h
  let d := fun x => (ν.rnDeriv μ x).toReal
  have hcap : ν.rnDeriv μ ≤ᵐ[μ] fun _ => ENNReal.ofReal C := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _) ?_
    intro s hs _
    rw [Measure.setLIntegral_rnDeriv ha, setLIntegral_const]
    simpa only [Measure.smul_apply, smul_eq_mul] using h s
  have hd : ∀ᵐ x ∂μ, d x ∈ Icc 0 C := by
    filter_upwards [hcap] with x hx
    exact ⟨ENNReal.toReal_nonneg, (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq
      (ENNReal.toReal_ofReal hc)⟩
  have hm : MemLp d 2 μ := MemLp.of_bound
    (Measure.measurable_rnDeriv ν μ).ennreal_toReal.aestronglyMeasurable C
    (hd.mono fun x hx => by rw [Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2)
  let v := hm.toLp d
  have hv : ∀ᵐ x ∂μ, v x ∈ Icc 0 C := by
    filter_upwards [hm.coeFn_toLp, hd] with x he hx
    exact (show v x = d x from he).symm ▸ hx
  have he (f : X → ℝ) : (∫ x, v x * f x ∂μ) = ∫ x, f x ∂ν := by
    rw [← integral_toReal_rnDeriv_mul ha]
    exact integral_congr_ae (hm.coeFn_toLp.mono fun x hx => congrArg (· * f x) hx)
  refine ⟨v, hv, ?_, he⟩
  rw [← real_inner_self_eq_norm_sq, real_l2_pair, he]
  have hi := (integrable_toReal_rnDeriv_mul_iff ha (f := (v : X → ℝ))).mp
    (hm.integrable_mul (Lp.memLp v))
  have hb := integral_mono_ae hi (integrable_const C) (ha.ae_le (hv.mono fun _ hx => hx.2))
  rwa [integral_const, probReal_univ, one_smul] at hb

omit [I.Boundaryless] in
/-- The approximation error is uniform over the whole family, since
all densities satisfy the same Hilbert norm bound. -/
theorem native_weak_reference (g : SmoothRiemannianMetric I M) :
    nativeWeakReferenceContract g := by
  classical
  unfold nativeWeakReferenceContract
  intro μ hμ J ν C hc hν htest
  have h (t : ℝ) : ∃ v : Lp ℝ 2 μ, t ∈ J →
      (∀ᵐ x ∂μ, v x ∈ Icc 0 C) ∧ ‖v‖ ^ 2 ≤ C ∧
      ∀ f : M → ℝ, (∫ x, v x * f x ∂μ) = ∫ x, f x ∂ν t := by
    by_cases ht : t ∈ J
    · let : IsProbabilityMeasure (ν t) := (hν t ht).1
      obtain ⟨v, hv⟩ := capped_class μ (ν t) hc (hν t ht).2
      exact ⟨v, fun _ => hv⟩
    exact ⟨0, fun h' => False.elim (ht h')⟩
  choose v hv using h
  refine ⟨v, hv, ?_⟩
  intro u
  apply continuousOn_of_uniform_approx_of_continuousOn
  intro U hU
  obtain ⟨ε, he, hu⟩ := Metric.uniformity_basis_dist.mem_iff.mp hU
  have hpos : 0 < Real.sqrt C + 1 := by positivity
  obtain ⟨f, hf, hnear⟩ := compactlySupportedSmoothFunctions_denseRange_in_Lp g
    (p := 2) (by norm_num) (by norm_num) u (div_pos he hpos)
  have hm : MemLp (f : M → ℝ) 2 μ := compactlySupportedSmoothFunctions_memLp g hf
  let w := hm.toLp (f : M → ℝ)
  refine ⟨fun t => ∫ x, f x ∂ν t, htest f hf, ?_⟩
  intro t ht
  have hw : ⟪v t, w⟫_ℝ = ∫ x, f x ∂ν t := by
    rw [real_l2_pair, ← (hv t ht).2.2 f]
    exact integral_congr_ae (hm.coeFn_toLp.mono fun x hx => congrArg (v t x * ·) hx)
  apply hu
  change dist ⟪v t, u⟫_ℝ (∫ x, f x ∂ν t) < ε
  rw [← hw, dist_eq_norm, ← inner_sub_right]
  have hb := Real.sqrt_le_sqrt (hv t ht).2.1
  rw [Real.sqrt_sq (norm_nonneg _)] at hb
  have hn : ‖u - w‖ < ε / (Real.sqrt C + 1) := hnear
  exact (norm_inner_le_norm _ _).trans_lt
    ((mul_le_mul_of_nonneg_right (hb.trans (le_add_of_nonneg_right zero_le_one))
      (norm_nonneg _)).trans_lt ((lt_div_iff₀' hpos).mp hn))

end DifferentialGeometry.PDE.RicciFlow
end
