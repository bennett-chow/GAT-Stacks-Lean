/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPair

/-! # Uniform overlap of the marked samples -/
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

/-- Combine finitely many logarithmic errors and linear potential corrections
into one modulus, simultaneous for all centers and all distance poles. -/
def nativeDiscMarkingOverlapContract : Prop :=
  ∀ {I X Z : Type*} [Fintype I] (S : I → I → X → Prop)
    (U : ℝ → X → I → Z → ℝ) (V : ℝ → X → I → ℝ),
    (∀ i j, ∃ (d K A B L : ℝ) (ε : ℝ → ℝ), 0 < d ∧ 3 < K ∧
      Tendsto ε (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), r < d → K * r ≤ Real.sqrt r →
        ∀ x, S i j x → ∃ v : ℝ, |v - V r x j| ≤ L * r ∧
          |v - V r x i| * (-Real.log r) ≤ A * ε r ∧
          ∀ z, (U r x j z - U r x i z) ^ 2 * (-Real.log r) ≤ B * ε r) →
    ∃ α : ℝ → ℝ, Tendsto α (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun r => α r * (-Real.log r)) (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ α r ∧ ∀ i j x, S i j x →
        |V r x i - V r x j| ≤ α r ∧ ∀ z, |U r x i z - U r x j z| ≤ Real.sqrt (α r)

private theorem overlap_scale (d K : ℝ) (hd : 0 < d) (hK : 3 < K) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), r < d ∧ K * r ≤ Real.sqrt r := by
  have hk : 0 < K := by linarith
  have hh : 0 < 1 / K ^ 2 := by positivity
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hh)] with r hr hr' hr''
  have hr₀ : 0 < r := hr
  have ht := (lt_div_iff₀ (sq_pos_of_pos hk)).mp (show r < 1 / K ^ 2 from hr'')
  refine ⟨hr', Real.le_sqrt_of_sq_le ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right ht.le hr₀.le]

private theorem overlap_point {u v w a b A B L e r t : ℝ}
    (ht : 0 < t) (h : |w - v| ≤ L * r) (hi : |w - u| * t ≤ A * e)
    (hj : (b - a) ^ 2 * t ≤ B * e) :
    |u - v| * t ≤ |A * e| + |B * e| + |L * (r * t)| ∧
    (a - b) ^ 2 * t ≤ |A * e| + |B * e| + |L * (r * t)| := by
  constructor
  · have hu := mul_le_mul_of_nonneg_right (abs_sub_le u w v) ht.le
    rw [abs_sub_comm u w, add_mul] at hu
    have hv := mul_le_mul_of_nonneg_right h ht.le
    rw [mul_assoc] at hv
    linarith [le_abs_self (A * e), le_abs_self (L * (r * t)), abs_nonneg (B * e)]
  · rw [sub_sq_comm]
    linarith [le_abs_self (B * e), abs_nonneg (A * e), abs_nonneg (L * (r * t))]

/-- Take a finite sum before dividing by the positive logarithm. The
correction contributes a term proportional to the radius times its log. -/
theorem native_disc_marking_overlap : nativeDiscMarkingOverlapContract := by
  intro I X Z _ S U V h
  choose d K A B L ε hd hk he herr using h
  let t := fun r => -Real.log r
  let g := fun i j r => |A i j * ε i j r| + |B i j * ε i j r| + |L i j * (r * t r)|
  let G := fun r => ∑ i, ∑ j, g i j r
  have h₀ : Tendsto (fun r => r * t r) (𝓝[>] 0) (𝓝 0) := by
    simpa only [t, mul_neg, zero_mul, neg_zero] using
      (Real.continuous_mul_log.continuousAt (x := 0)).tendsto.neg.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
  have hg (i j) : Tendsto (g i j) (𝓝[>] 0) (𝓝 0) := by
    simpa only [g, mul_zero, abs_zero, add_zero] using
      (((he i j).const_mul (A i j)).abs.add ((he i j).const_mul (B i j)).abs).add
        (h₀.const_mul (L i j)).abs
  have hG : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    simpa only [G, Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
      (fun i _ => tendsto_finsetSum Finset.univ (fun j _ => hg i j))
  have ht : Tendsto t (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  refine ⟨fun r => G r / t r, hG.div_atTop ht, hG.congr' ?_, ?_⟩
  · filter_upwards [ht.eventually (eventually_gt_atTop 0)] with r hr
    exact (div_mul_cancel₀ (G r) (ne_of_gt hr)).symm
  have hp (r) (i j : I) : 0 ≤ g i j r := by unfold g; positivity
  have hm (r) (i j : I) : g i j r ≤ G r :=
    (Finset.single_le_sum (fun j _ => hp r i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => hp r k l)
        (Finset.mem_univ i))
  have hd' := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (overlap_scale _ _ (hd i j) (hk i j)).and (herr i j)
  filter_upwards [ht.eventually (eventually_gt_atTop 0), hd'] with r hr hs
  refine ⟨div_nonneg (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => hp r i j) hr.le, ?_⟩
  intro i j x hx
  obtain ⟨⟨hd₁, hk₁⟩, h₁⟩ := hs i j
  obtain ⟨w, hw, hi, hj⟩ := h₁ hd₁ hk₁ x hx
  constructor
  · apply (le_div_iff₀ hr).mpr
    have hc := overlap_point (a := 0) (b := 0) (B := 0) hr hw hi (by simp)
    refine hc.1.trans (le_trans ?_ (hm r i j))
    unfold g
    simp only [zero_mul, abs_zero]
    gcongr
    exact abs_nonneg _
  · intro z
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact (le_div_iff₀ hr).mpr ((overlap_point hr hw hi (hj z)).2.trans (hm r i j))

end DifferentialGeometry.PDE.RicciFlow
end
