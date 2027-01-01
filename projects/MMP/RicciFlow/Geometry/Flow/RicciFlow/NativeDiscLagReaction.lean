/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscLagTrace

/-! # Uniform exponential reaction of the horizontal trace -/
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- A lag potential with a uniform parabolic margin gives
a common reaction on the full positive-time tail. -/
def nativeDiscLagReactionContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ (p a T r U : ℝ) (W : ℝ → C^∞⟮II, M; ℝ⟯) (Q : ℝ → M → ℝ),
    let g := S.family.metric
    let V := fun t x => Real.log (1 + Q t x)
    let d : ℝ := Module.finrank ℝ E
    p < a → 0 < r → 0 ≤ U →
    ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞ (fun z : ℝ × M => W z.1 z.2) (Ioo p T ×ˢ univ) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞ (fun z : ℝ × M => V z.1 z.2) (Ioo p T ×ˢ univ) →
    (∀ t ∈ Ico a T, ∀ x, |W t x| ≤ U ∧ 0 ≤ Q t x ∧
      deriv (fun u => V u x) t - laplacian (LeviCivita (g t)) (g t) (V t) x ≤ 8 * Q t x ∧
      4 * r * Q t x - d ≤ deriv (fun u => W u x) t - ΔG (g t) (W t) x) →
    ∃ (A C lam : ℝ) (Y : ℝ → C^∞⟮II, M; ℝ⟯), 0 < A ∧ 0 ≤ C ∧ 0 < lam ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞ (fun z : ℝ × M => Y z.1 z.2) (Ioo p T ×ˢ univ) ∧
      (∀ t ∈ Ioo p T, ∀ x, Y t x = V t x - A * W t x + (1 + A * U)) ∧
      ∀ t ∈ Ico a T, ∀ x, 1 ≤ Y t x ∧
        deriv (fun u => Y u x) t - ΔG (g t) (Y t) x ≤ C - lam * Real.exp (Y t x)

open private laplace_scale from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier

open SchwarzPotential

omit [SigmaCompactSpace M] in
/-- Choose A before any proper truncation. The lag field
is bounded even when its derivative is unbounded. -/
theorem native_disc_lag_reaction {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeDiscLagReactionContract S := by
  classical
  intro p a T r U f Q g W d hpa hr hU hf hw hdata
  let J₀ := Ioo p T
  have hJ : IsOpen J₀ := isOpen_Ioo
  have hj : Ico a T ⊆ J₀ := fun _ ht => ⟨hpa.trans_le ht.1, ht.2⟩
  have hs (t) (ht : t ∈ J₀) : ContMDiff II 𝓘(ℝ) ∞ (W t) := by
    intro x
    have hp := hw.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds
      (show (t, x) ∈ J₀ ×ˢ (univ : Set M) from ⟨ht, mem_univ x⟩))
    exact hp.comp x ((contMDiffAt_const (c := t)).prodMk contMDiffAt_id)
  have hExt (t : ℝ) : ∃ F : C^∞⟮II, M; ℝ⟯, t ∈ J₀ → ⇑F = W t := by
    by_cases ht : t ∈ J₀
    · exact ⟨⟨W t, hs t ht⟩, fun _ => rfl⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose Z hz using hExt
  let A := 9 / (4 * r)
  have hA : 0 < A := by unfold A; positivity
  have he : A * (4 * r) = 9 := div_mul_cancel₀ _ (by positivity)
  let C := 1 + A * d
  let lam := Real.exp (-(1 + 2 * A * U))
  have hd₀ : 0 ≤ d := Nat.cast_nonneg _
  have hC : 0 ≤ C := by unfold C; positivity
  have hlam : 0 < lam := Real.exp_pos _
  let Y : ℝ → C^∞⟮II, M; ℝ⟯ := fun t => Z t + (-A) • f t + ContMDiffMap.const (1 + A * U)
  have hy (t) (ht : t ∈ J₀) (x) : Y t x = W t x - A * f t x + (1 + A * U) := by
    change Z t x + -A * f t x + (1 + A * U) = _
    rw [hz t ht, neg_mul, sub_eq_add_neg]
  refine ⟨A, C, lam, Y, hA, hC, hlam, ?_, hy, ?_⟩
  · exact ((hw.sub (contMDiffOn_const.mul hf)).add contMDiffOn_const).congr
      (fun z h => hy z.1 h.1 z.2)
  intro t ht x
  obtain ⟨hval, hq, hl, hΔ⟩ := hdata t ht x
  have ht' := hj ht
  have hw' := hw.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds
    (show (t, x) ∈ J₀ ×ˢ (univ : Set M) from ⟨ht', mem_univ x⟩))
  have htime : DifferentiableAt ℝ (fun r => W r x) t :=
    (contMDiffAt_iff_contDiffAt.mp
      (hw'.comp t (contMDiffAt_id.prodMk (contMDiffAt_const (c := x))))).differentiableAt
        (by simp)
  have hf' := hf.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds
    (show (t, x) ∈ J₀ ×ˢ (univ : Set M) from ⟨ht', mem_univ x⟩))
  have hd' : DifferentiableAt ℝ (fun u => f u x) t :=
    (contMDiffAt_iff_contDiffAt.mp
      (hf'.comp t (contMDiffAt_id.prodMk (contMDiffAt_const (c := x))))).differentiableAt
        (by simp)
  have hd := hd'.hasDerivAt
  have htY : HasDerivAt (fun r => Y r x) (deriv (fun r => W r x) t - A * deriv (fun u => f u x) t)
      t := by
    apply ((htime.hasDerivAt.sub (hd.const_mul A)).add_const (1 + A * U)).congr_of_eventuallyEq
    filter_upwards [hJ.mem_nhds ht'] with r hr using hy r hr x
  have hlZ : laplacian (LeviCivita (g t)) (g t) (W t) x = ΔG (g t) (Z t) x := by
    rw [← hz t ht']
    exact laplacian_levi_eq (g t) (Z t).contMDiff x
  have hδ : ΔG (g t) (Y t) x = ΔG (g t) (Z t) x - A * ΔG (g t) (f t) x := by
    unfold Y
    rw [Δ_g_add, Δ_g_const, Δ_g_add, laplace_scale, neg_mul, sub_eq_add_neg, add_zero]
  have hle : lam * Real.exp (Y t x) ≤ 1 + Q t x := by
    have h₀ : 0 < 1 + Q t x := by positivity
    have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hval).1 hA.le
    unfold lam
    rw [← Real.exp_add, hy t ht']
    apply (Real.exp_le_exp.mpr (show _ ≤ W t x by linarith only [h₁])).trans
    exact le_of_eq (Real.exp_log h₀)
  refine ⟨by rw [hy t ht']; exact one_le_schwarz hq hA.le (abs_le.mp hval).2, ?_⟩
  rw [hlZ] at hl
  rw [htY.deriv, hδ]
  have ha := mul_le_mul_of_nonneg_left hΔ hA.le
  have he' := congrArg (fun z => z * Q t x) he
  unfold C
  linarith only [hle, hl, ha, he']

end DifferentialGeometry.PDE.RicciFlow
end
