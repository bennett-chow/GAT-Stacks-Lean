/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeConjugateProduct
import OriginalWeakReferenceSources

/-! # Space-time identity for the completed measures -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)

/-- The variable r is the lag from the proper anchor b. The derivative
inside F is in the original increasing time coordinate. -/
def nativeCompletedProductContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  IsSolutionOn S →
    ∀ (a T B K m : ℝ) (ν : ℝ → Measure M) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    let μ := fun r => riemannianVolumeMeasure II M (S.family.metric r)
    0 ≤ B → 0 ≤ K → 0 ≤ m → IsFiniteMeasure (μ a) →
    (∀ t ∈ Ioo a T, ∀ x, -B ≤ S.scalar t x) →
    nativeFixedPoleHeat a T ν P →
    (∀ s ∈ Ico a T, ∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P) →
    (∀ t ∈ Ico a T, ν t ≤ ENNReal.ofReal (K / (T - t) ^ m) • μ t) →
    ∀ b ∈ Ioo a T,
      let d := b - a
      let τ := timeMeasure d
      let C := K / (T - b) ^ m * Real.exp (B * (T - a))
      ∃ (v : ℝ → Lp ℝ 2 (μ a)) (U : Lp ℝ 2 (τ.prod (μ a))),
        MemLp v 2 τ ∧
        (∀ r ∈ Icc 0 d, (∀ᵐ x ∂μ a, v r x ∈ Icc 0 C) ∧ ‖v r‖ ^ 2 ≤ C ∧
          (∀ f : M → ℝ, (∫ x, v r x * f x ∂μ a) = ∫ x, f x ∂ν (b - r))) ∧
        (∀ᵐ r ∂τ, (fun x => U (r, x)) =ᵐ[μ a] (v r : M → ℝ)) ∧
        (∀ (f : Lp ℝ 2 (μ a)) (Z : ℝ → ℝ), ContinuousOn Z (Icc 0 d) →
          (∀ᵐ r ∂τ, Z r = ∫ x, U (r, x) * f x ∂μ a) →
          ∀ r ∈ Icc 0 d, Z r = ∫ x, f x ∂ν (b - r)) ∧
        ∀ (Y : ℝ → C^∞⟮II, M; ℝ⟯) (L : Set M),
          ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ, ℝ) ∞
            (fun p : ℝ × M => Y p.1 p.2) (D.regular ×ˢ (univ : Set M)) →
          IsCompact L → (∀ t, tsupport (Y t) ⊆ L) →
          let F := fun t x => deriv (fun s => Y s x) t - ΔG (S.family.metric t) (Y t) x
          let A := fun r => ∫ x, U (r, x) * F (b - r) x ∂μ a
          Integrable A τ ∧ (∫ r, A r ∂τ) = (∫ x, Y b x ∂ν b) - ∫ x, Y a x ∂ν a

open private real_l2_pair from RicciFlow.Geometry.Flow.RicciFlow.NativePositiveForwardOperator

/-- The test residual is evaluated in increasing time. Reflection
reverses the integration endpoints and contributes no further sign. -/
theorem native_completed_product {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeCompletedProductContract S := by
  intro hS a T B K m ν P μ hB hK hm hμ hR hν hs hcap b hb d τ C
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (Lp ℝ 2 (μ a)) := Lp.SecondCountableTopology
  obtain ⟨w, hw, hc⟩ := native_reference_conjugate S hS a T B K m ν P hB hK hm hμ hR
    hν hs hcap b hb
  let v := fun r => w (b - r)
  have hd : 0 < d := sub_pos.mpr hb.1
  have hr : MapsTo (fun r => b - r) (Icc 0 d) (Icc a b) := by
    intro r h
    change b - r ∈ Icc a b
    exact ⟨le_sub_comm.mp h.2, sub_le_self _ h.1⟩
  have ht (f : Lp ℝ 2 (μ a)) : ContinuousOn (fun r => ⟪v r, f⟫_ℝ) (Icc 0 d) :=
    (hc f).comp (continuous_const.sub continuous_id).continuousOn hr
  obtain ⟨hv, U, hu, hz⟩ := native_conjugate_product (μ a) hμ inferInstance d C v hd
    (fun _ h => (hw _ (hr h)).2.1) ht
  refine ⟨v, U, hv, fun _ h => hw _ (hr h), hu, ?_, ?_⟩
  · intro f Z hZ he r h
    rw [hz f Z hZ he r h, real_l2_pair]
    exact (hw _ (hr h)).2.2 f
  intro Y L hY hL hsup F A
  let G := fun t => ∫ x, F t x ∂ν t
  obtain ⟨hi, he⟩ := (native_weak_conjugate S hS a T ν P hν hs Y L hY hL hsup).1
    a b le_rfl hb.1 hb.2
  have heq : A =ᵐ[τ] fun r => G (b - r) := by
    filter_upwards [hu, ae_restrict_mem measurableSet_Icc] with r h h'
    refine (integral_congr_ae ?_).trans ((hw _ (hr h')).2.2 (F (b - r)))
    exact h.mono fun x hx => congrArg (· * F (b - r) x) hx
  have hj : IntervalIntegrable G volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le).mpr hi
  have hk : IntervalIntegrable (fun r => G (b - r)) volume 0 d := by
    simpa only [sub_self] using (hj.comp_sub_left b).symm
  constructor
  · refine Integrable.congr ?_ heq.symm
    change IntegrableOn (fun r => G (b - r)) (Icc 0 d)
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hd.le).mp hk
  rw [integral_congr_ae heq]
  change (∫ r in Icc 0 d, G (b - r)) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hd.le,
    intervalIntegral.integral_comp_sub_left, sub_zero, show b - d = a from sub_sub_cancel b a,
    intervalIntegral.integral_of_le hb.1.le]
  exact he

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_completed_product))

end DifferentialGeometry.PDE.RicciFlow
end
