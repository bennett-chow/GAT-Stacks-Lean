/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeVarianceUpper
import OriginalVarianceTraceSources

/-! # Two sharp bounds for compact scalar tests -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- For the original three caloric paths the variance divided by
twice the lag lies between the squared target gradient and the heat
of the squared source gradient. No density or adjoint input. -/
def nativeLogSandwichContract {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ s b d : ℝ, s < b → b < d → s ∈ D.regular →
    nativeVarianceGeometry S s d → slabLogLaplacian S s (b - s) →
    ∀ K : ℝ, 0 ≤ K → (∀ r ∈ Ioc s b, ∀ x, -K ≤ metricScalarAt (S.family.metric r) x) →
    ∀ h u v w, nativeCompactStart S s b d h u → nativeCompactStart S s b d (h * h) v →
      nativeCompactStart S s b d
        ⟨_, normGradSqFun_contMDiff (S.family.metric s) h.contMDiff⟩ w →
      (∀ r ∈ Ioo s d, ∀ x, u r x ^ 2 ≤ v r x) →
      ∀ B : ℝ, 0 ≤ B → (∀ r ∈ Ioo s d, ∀ x, |u r x| ≤ B) →
      ∀ x, normGradSqFun (S.family.metric b) (u b) x ≤
          (v b x - u b x ^ 2) / (2 * (b - s)) ∧
        (v b x - u b x ^ 2) / (2 * (b - s)) ≤ w b x ∧
        normGradSqFun (S.family.metric b) (u b) x ≤ w b x

/-- The three actual solutions, with a common logarithmic geometry.
The uniform source expansion fixes the normalized variance trace. -/
theorem native_log_sandwich {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, E)) (M := M) D) : nativeLogSandwichContract S := by
  intro hS s b d hsb hbd hs hG hl K hk hr h u v w hu hv hw hj B hb hB
  have hrev := native_log_variance S hS s d hG u v hu.2.1 hv.2.1 hj B hb hB
  have hi : Ioc s b ⊆ Ioo s d := fun _ ht => ⟨ht.1, ht.2.trans_lt hbd⟩
  have hupper : ∀ x, (v b x - u b x ^ 2) / (2 * (b - s)) ≤ w b x := by
    refine native_variance_upper S hS s b d hsb hbd hG.1 ?_ u v w hu.2.1 hv.2.1 hw.2.1
      hv.2.2.2.2 hw.2.2.2.2 (fun t ht => hrev t (hi ht)) ?_
    · intro a ha
      exact ⟨(hG.2 a b ha.1 ha.2 hbd).2.1, K, hk,
        fun t ht => hr t ⟨ha.1.trans ht.1, ht.2⟩⟩
    intro ε he
    obtain ⟨C, hC⟩ := hw.2.2.2.2
    obtain ⟨N, hn, _, hN⟩ := native_initial_rate S hS s b K C (Ioo s d) hsb hs hk
      isOpen_Ioo hG.1 hi hl hr _ w hw.1 hw.2.2.1 hw.2.1.1 hw.2.2.2.1 hC hw.2.1.2
    obtain ⟨δ, hd, hδ⟩ := native_variance_trace S hS s b d K hsb hbd hs hG.1 hk hl hr
      h u v hu hv (ε / 2) (half_pos he)
    have hp : 0 < N + 1 := by positivity
    obtain ⟨a, ha, ha'⟩ := exists_between (lt_min hsb
      (lt_add_of_pos_right s (lt_min hd (div_pos (half_pos he) hp))))
    obtain ⟨hab, hsmall⟩ := lt_min_iff.mp ha'
    obtain ⟨had, han⟩ := lt_min_iff.mp (sub_lt_iff_lt_add'.mpr hsmall)
    have hcost := (lt_div_iff₀ hp).mp han
    refine ⟨a, ⟨ha, hab⟩, fun x => ?_⟩
    have ht := (abs_le.mp (hδ a ⟨ha, hab.le⟩ had x)).2
    have hw' : -(N * (a - s)) ≤ w a x - normGradSqFun (S.family.metric s) h x :=
      (abs_le.mp (hN a ⟨ha.le, hab.le⟩ x)).1
    linarith only [ht, hw', hcost, ha]
  intro x
  have hlo := (le_div_iff₀ (mul_pos two_pos (sub_pos.mpr hsb))).mpr
    ((mul_comm _ _).le.trans (hrev b ⟨hsb, hbd⟩ x))
  exact ⟨hlo, hupper x, hlo.trans (hupper x)⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_log_sandwich))

end DifferentialGeometry.PDE.RicciFlow
end
