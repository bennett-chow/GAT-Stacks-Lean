/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSchwarzEnergy

/-! # The reaction of the normalized source trace -/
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

/-- Build a single smooth test for the reaction estimate. The
inputs use the real trace, the original potential and its speed.
The time interval J₀ is open around the entire closed slab. -/
def nativeDiscSchwarzReactionContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : Prop :=
  ∀ (J₀ : Set ℝ) (a b c U V : ℝ) (f v : ℝ → C^∞⟮II, M; ℝ⟯) (Q : ℝ → M → ℝ),
    IsOpen J₀ → Icc a b ⊆ J₀ → 0 < c → 0 ≤ U → 0 ≤ V →
    let g := S.family.metric
    let W := fun t x => Real.log (1 + Q t x)
    let d : ℝ := Module.finrank ℝ E
    ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞ (fun p : ℝ × M => f p.1 p.2) (J₀ ×ˢ univ) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞ (fun p : ℝ × M => W p.1 p.2) (J₀ ×ˢ univ) →
    (∀ t ∈ Icc a b, ∀ x, |f t x| ≤ U ∧ -V ≤ v t x ∧
      HasDerivAt (fun r => f r x) (v t x) t ∧ 0 ≤ Q t x ∧
      deriv (fun r => W r x) t - laplacian (LeviCivita (g t)) (g t) (W t) x ≤ 8 * Q t x ∧
      ΔG (g t) (f t) x + c * Q t x ≤ d) →
    ∃ (A C lam : ℝ) (Y : ℝ → C^∞⟮II, M; ℝ⟯), 0 < A ∧ 0 ≤ C ∧ 0 < lam ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod II) 𝓘(ℝ) ∞ (fun p : ℝ × M => Y p.1 p.2) (J₀ ×ˢ univ) ∧
      (∀ t ∈ J₀, ∀ x, Y t x = W t x - A * f t x + (1 + A * U)) ∧
      ∀ t ∈ Icc a b, ∀ x, deriv (fun r => Y r x) t - ΔG (g t) (Y t) x ≤
        C - lam * Real.exp (Y t x)

open private laplace_scale from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier

open SchwarzPotential

omit [SigmaCompactSpace M] in
/-- Keep the comparison field unchanged on the open time interval.
The auxiliary values outside the interval contribute no derivatives. -/
theorem native_disc_schwarz_reaction {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) : nativeDiscSchwarzReactionContract S := by
  classical
  intro J₀ a b c U V f v Q hJ hj hc hU hV g W d hf hw hdata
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
  obtain ⟨A, hA, he⟩ := exists_positive_eta (κ := 2) (half_pos hc)
  obtain ⟨hlam, hC⟩ := reaction_constants (d := Module.finrank ℝ E) (M₀ := U) hA he hV
  let Y : ℝ → C^∞⟮II, M; ℝ⟯ := fun t => Z t + (-A) • f t + ContMDiffMap.const (1 + A * U)
  have hy (t) (ht : t ∈ J₀) (x) : Y t x = W t x - A * f t x + (1 + A * U) := by
    change Z t x + -A * f t x + (1 + A * U) = _
    rw [hz t ht, neg_mul, sub_eq_add_neg]
  refine ⟨A, _, _, Y, hA, hC, hlam, ?_, hy, ?_⟩
  · exact ((hw.sub (contMDiffOn_const.mul hf)).add contMDiffOn_const).congr
      (fun z h => hy z.1 h.1 z.2)
  intro t ht x
  obtain ⟨hval, hv, hd, hq, hl, hΔ⟩ := hdata t ht x
  have ht' := hj ht
  have hw' := hw.contMDiffAt ((hJ.prod isOpen_univ).mem_nhds
    (show (t, x) ∈ J₀ ×ˢ (univ : Set M) from ⟨ht', mem_univ x⟩))
  have htime : DifferentiableAt ℝ (fun r => W r x) t :=
    (contMDiffAt_iff_contDiffAt.mp
      (hw'.comp t (contMDiffAt_id.prodMk (contMDiffAt_const (c := x))))).differentiableAt
        (by simp)
  have htY : HasDerivAt (fun r => Y r x) (deriv (fun r => W r x) t - A * v t x) t := by
    apply ((htime.hasDerivAt.sub (hd.const_mul A)).add_const (1 + A * U)).congr_of_eventuallyEq
    filter_upwards [hJ.mem_nhds ht'] with r hr using hy r hr x
  have hlZ : laplacian (LeviCivita (g t)) (g t) (W t) x = ΔG (g t) (Z t) x := by
    rw [← hz t ht']
    exact laplacian_levi_eq (g t) (Z t).contMDiff x
  have hδ : ΔG (g t) (Y t) x = ΔG (g t) (Z t) x - A * ΔG (g t) (f t) x := by
    unfold Y
    rw [Δ_g_add, Δ_g_const, Δ_g_add, laplace_scale, neg_mul, sub_eq_add_neg, add_zero]
  have htr : c / 2 * Q t x ≤ (2 * d - ΔG (g t) (f t) x) / 2 := by
    have hn : 0 ≤ d := Nat.cast_nonneg _
    linarith only [hΔ, hn]
  have hL := reaction_algebra (d := Module.finrank ℝ E) hq hA he (abs_le.mp hval).1 hv htr
    (show deriv (fun r => W r x) t - laplacian (LeviCivita (g t)) (g t) (W t) x ≤
      4 * 2 * Q t x by linarith only [hl])
  rw [htY.deriv, hδ, hy t ht']
  apply le_trans _ hL
  rw [hlZ]
  unfold d
  exact le_of_eq (by ring)

end DifferentialGeometry.PDE.RicciFlow
end
