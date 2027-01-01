/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFirstExpansion
import OriginalLogVarianceSources

/-! # Trace of the normalized scalar variance -/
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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Identify the right trace without a derivative trace for the heat path. -/
def nativeVarianceTraceContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ s b d K : ℝ, s < b → b < d → s ∈ D.regular → Ioo s d ⊆ D.regular →
    0 ≤ K → slabLogLaplacian S s (b - s) →
    (∀ r ∈ Ioc s b, ∀ x, -K ≤ metricScalarAt (S.family.metric r) x) →
    ∀ h u v, nativeCompactStart S s b d h u → nativeCompactStart S s b d (h * h) v →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ t ∈ Ioc s b, t - s < δ → ∀ x,
          |(v t x - u t x ^ 2) / (2 * (t - s)) -
            normGradSqFun (S.family.metric s) h x| ≤ ε

private lemma trace_error {A N τ ε η u v f l G : ℝ}
    (ha : 0 ≤ A) (ht : 0 < τ) (hη' : η * (1 + 2 * A) = ε)
    (hd : τ < ε / (1 + N ^ 2)) (hf : |f| ≤ A) (hn : |u - f| ≤ N * τ)
    (hu : |u - f - τ * l| ≤ η * τ)
    (hv : |v - f * f - τ * (2 * f * l + 2 * G)| ≤ η * τ) :
    |(v - u ^ 2) / (2 * τ) - G| ≤ ε := by
  have hq : |(u - f) ^ 2| ≤ ε * τ := by
    rw [abs_of_nonneg (sq_nonneg _)]
    have hs : N ^ 2 * τ ≤ ε := by
      have h := (lt_div_iff₀ (by positivity : 0 < 1 + N ^ 2)).mp hd
      linarith
    calc
      _ = |u - f| ^ 2 := (sq_abs _).symm
      _ ≤ (N * τ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hn _
      _ = N ^ 2 * τ * τ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs ht.le
  have hm : |2 * f * (u - f - τ * l)| ≤ 2 * A * (η * τ) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hf (by norm_num)) hu (abs_nonneg _) (by positivity)
  have hpos : 0 < 2 * τ := by positivity
  rw [div_sub' hpos.ne', abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc
    _ = |(v - f * f - τ * (2 * f * l + 2 * G)) -
        2 * f * (u - f - τ * l) - (u - f) ^ 2| := by congr 1; ring
    _ ≤ η * τ + 2 * A * (η * τ) + ε * τ :=
      (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hv hm)) hq)
    _ = ε * (2 * τ) := by linear_combination τ * hη'

open private compact_residual from RicciFlow.Geometry.Flow.RicciFlow.NativeFirstExpansion in
open private scalar_square from RicciFlow.Geometry.Flow.RicciFlow.NativeRowDissipation in
/-- The two real remainders give the sharp trace with factor two. -/
theorem native_variance_trace {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeVarianceTraceContract S := by
  intro hS s b d K hsb hbd hs hr hk hl hR h u v hu hv ε he
  obtain ⟨A, ha, hf, _⟩ := compact_residual S hS hs h hu.1
  obtain ⟨B, hB⟩ := hu.2.2.2.2
  have hj : Ioc s b ⊆ Ioo s d := fun _ h' => ⟨h'.1, h'.2.trans_lt hbd⟩
  obtain ⟨N, _, _, hN⟩ := native_initial_rate S hS s b K B (Ioo s d) hsb hs hk
    isOpen_Ioo hr hj hl hR h u hu.1 hu.2.2.1 hu.2.1.1 hu.2.2.2.1 hB hu.2.1.2
  let η := ε / (1 + 2 * A)
  have hη : 0 < η := by unfold η; positivity
  have hη' : η * (1 + 2 * A) = ε := div_mul_cancel₀ _ (by positivity)
  have hstart := native_first_expansion S hS s b d K hsb hbd hs hr hk hl hR
  obtain ⟨r, hr', hur⟩ := hstart _ _ hu η hη
  obtain ⟨p, hp, hvp⟩ := hstart _ _ hv η hη
  refine ⟨min r (min p (ε / (1 + N ^ 2))), by positivity, ?_⟩
  intro t ht hdt x
  obtain ⟨ht₁, ht₂⟩ := lt_min_iff.mp hdt
  obtain ⟨ht₃, ht₄⟩ := lt_min_iff.mp ht₂
  refine trace_error ha (sub_pos.mpr ht.1) hη' ht₄ (hf x).1
    (hN t (Ioc_subset_Icc_self ht) x) (hur t ht ht₁ x) ?_
  have hq := hvp t ht ht₃ x
  rw [scalar_square] at hq
  exact hq

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_variance_trace))

end DifferentialGeometry.PDE.RicciFlow
end
