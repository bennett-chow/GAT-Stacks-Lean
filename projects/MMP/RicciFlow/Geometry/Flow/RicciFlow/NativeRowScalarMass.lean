/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCurvatureCost

/-! # Quadratic endpoint tests on one coherent probability row -/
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

/-- A sequence of tests with vanishing right endpoint bounds the
limiting left datum. The row and left data precede the stopping times. -/
def nativeQuadraticMassContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
    ∀ (a T s B m : ℝ) (ν : ℝ → Measure M) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    nativeFixedPoleHeat a T ν P → s ∈ Ico a T → 0 ≤ B → 0 ≤ m →
    (∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P) →
    ∀ (u : ℕ → M → ℝ) (f : M → ℝ),
      (∀ j, Integrable (u j) (ν s) ∧ ∀ x, 0 ≤ u j x) →
      (∀ x, Tendsto (fun j => u j x) atTop (𝓝 (f x))) →
      (∀ j, ∀ b ∈ Ioo s T, ∃ Y : ℝ → C^∞⟮I, M; ℝ⟯,
        nativeBoundedTrial s b T Y ∧ (∀ x, Y b x = 0) ∧
        (∀ x, Y s x = (b - s) ^ 2 * (u j x - B)) ∧
        ∀ r ∈ Ioc s b, ∀ x,
          -m / 2 ≤ deriv (fun t => Y t x) r - ΔG (S.family.metric r) (Y r) x) →
      Integrable f (ν s) ∧ (∫ x, f x ∂ν s) ≤ B + m / (2 * (T - s))

open DifferentialGeometry.Analysis DifferentialGeometry.Integral.DivergenceTheorem
open private mass_limit from RicciFlow.Geometry.Flow.RicciFlow.NativeActionLimit

variable {D : RealTimeInterval}
local notation "Sc" => C^∞⟮I, M; ℝ⟯

private lemma quadratic_endpoint (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a T s b B m : ℝ} {ν : ℝ → Measure M}
    {P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ} (hν : nativeFixedPoleHeat a T ν P)
    (hs : s ∈ Ico a T) (hb : b ∈ Ioo s T)
    (hg : nativeForcingSlab S s b T) (hp : nativeForcingHeat S s b T P)
    (u : M → ℝ) (hu : Integrable u (ν s)) (Y : ℝ → Sc)
    (hy : nativeBoundedTrial s b T Y) (hf : ∀ x, Y b x = 0)
    (hi : ∀ x, Y s x = (b - s) ^ 2 * (u x - B))
    (hd : ∀ r ∈ Ioc s b, ∀ x,
      -m / 2 ≤ deriv (fun t => Y t x) r - ΔG (S.family.metric r) (Y r) x) :
    (∫ x, u x ∂ν s) ≤ B + m / (2 * (b - s)) := by
  let W : ℝ → Sc := fun _ => ContMDiffMap.const (-m / 2)
  have hw : nativeBoundedTrial s b T W :=
    ⟨continuousOn_const, contMDiffOn_const, |-m / 2|, fun _ _ _ => le_rfl⟩
  have h := (native_smooth_forcing S a T ν P hS hν s b T hs.1 hb.1 hb.2 le_rfl
    hg hp Y W hy hw hd ⟨0, le_rfl, by
      intro r _ x
      change |deriv (fun _ : ℝ => -m / 2) r - ΔG (S.family.metric r) (W r) x| ≤ 0
      rw [deriv_const, show ΔG (S.family.metric r) (W r) x = 0 from Δ_g_const _ _ _]
      simp⟩).2.2
  have he : (∫ r in s..b, ∫ x, W r x ∂ν r) = (b - s) * (-m / 2) := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hb.1.le]
    intro t ht
    let : IsProbabilityMeasure (ν t) := hν.1 t ⟨hs.1.trans ht.1, ht.2.trans_lt hb.2⟩
    change (∫ _ : M, -m / 2 ∂ν t) = -m / 2
    rw [integral_const, probReal_univ, one_smul]
  let : IsProbabilityMeasure (ν s) := hν.1 s hs
  rw [he, show (fun x => Y b x) = fun _ => 0 from funext hf, integral_zero,
    show (fun x => Y s x) = _ from funext hi, integral_const_mul,
    integral_sub hu (integrable_const B), integral_const, probReal_univ, one_smul] at h
  have hbs := sub_pos.mpr hb.1
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hbs
  linarith only [h]

/-- Take the stopping-time limit with the left trial fixed. Only then
use Fatou to recover the possibly unbounded left datum. -/
theorem native_quadratic_mass (S : SolutionOn (I := I) (M := M) D) :
    nativeQuadraticMassContract S := by
  intro hS a T s B m ν P hν hs hB hm hg u f hi ht hY
  let C := B + m / (2 * (T - s))
  have hp : 0 < T - s := sub_pos.mpr hs.2
  have hc : 0 ≤ C := by unfold C; positivity
  have hu (j : ℕ) : Integrable (u j) (ν s) ∧ (∀ᵐ x ∂ν s, 0 ≤ u j x) ∧
      (∫ x, u j x ∂ν s) ≤ C := by
    refine ⟨(hi j).1, ae_of_all _ (hi j).2, ?_⟩
    have hl : Tendsto (fun b => B + m / (2 * (b - s))) (𝓝[<] T) (𝓝 C) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      exact (tendsto_const_nhds.div ((tendsto_id.sub_const s).const_mul 2)
        (by positivity : 2 * (T - s) ≠ 0)).const_add B
    apply ge_of_tendsto hl
    filter_upwards [Ioo_mem_nhdsLT hs.2] with b hb
    obtain ⟨Y, hy, hf, he, hd⟩ := hY j b hb
    exact quadratic_endpoint S hS hν hs hb (hg b hb).1 (hg b hb).2
      (u j) (hi j).1 Y hy hf he hd
  have hl := (ENNReal.tendsto_ofReal
    (show Tendsto (fun _ : ℕ => C) atTop (𝓝 C) from tendsto_const_nhds)).liminf_eq
  obtain ⟨hf, _, hle⟩ := mass_limit (ν s) u f (fun _ => C) hu (ae_of_all _ ht)
    (hl.trans_lt ENNReal.ofReal_lt_top)
  rw [hl, ENNReal.toReal_ofReal hc] at hle
  exact ⟨hf, hle⟩

end DifferentialGeometry.PDE.RicciFlow
end
