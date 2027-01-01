/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRowRicciAction

/-! # Hessian energy before row regularity -/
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

/-- Both gradient energies and the actual integral of the squared Hessian. -/
def nativeHeatHessianBound {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (ν : ℝ → Measure M)
    (u : ℝ → C^∞⟮I, M; ℝ⟯) (s b : ℝ) : Prop :=
  let g := S.family.metric
  let Q := fun t => normGradSqFun (g t) (u t)
  let H := fun t => frobeniusSqGradVector (g t) (fun y => gradFun (g t) (u t) y)
  let E := fun t => ∫ x, Q t x ∂ν t
  let A := fun t => ∫ x, H t x ∂ν t
  Integrable (Q s) (ν s) ∧ Integrable (Q b) (ν b) ∧
    E s ∈ Icc 0 1 ∧ E b ∈ Icc 0 1 ∧
    (∀ᵐ t ∂volume.restrict (Ioc s b), Integrable (H t) (ν t)) ∧ IntegrableOn A (Ioc s b) ∧
    0 ≤ (∫ t in Ioc s b, A t) ∧
    2 * (∫ t in Ioc s b, A t) ≤ E s - E b ∧ (∫ t in Ioc s b, A t) ≤ 1 / 2

/-- A single coherent row and heat witness across all interior windows. -/
def nativeRowHeatHessianContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
    ∀ (a T r : ℝ) (ν : ℝ → Measure M) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    nativeFixedPoleHeat a T ν P → a ≤ r → Ioo r T ⊆ D.regular →
    ∀ u, nativeInteriorHeat S r T u →
      (∀ t ∈ Ioo r T, ∀ x, normGradSqFun (S.family.metric t) (u t) x ≤ 1) →
      ∀ s b : ℝ, r < s → s < b → b < T →
        nativeForcingSlab S s b T → nativeForcingHeat S s b T P →
        nativeHeatHessianBound S ν u s b

open DifferentialGeometry.Analysis
open private heat_quantities laplace_scale from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier
open private rowW_cont from RicciFlow.Geometry.Flow.RicciFlow.NativeRowBochner

local notation "Sc" => C^∞⟮I, M; ℝ⟯
variable {D : RealTimeInterval}

omit [SigmaCompactSpace M] in
private lemma interior_hessian (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {r T : ℝ} (hr : Ioo r T ⊆ D.regular) (u : ℝ → Sc) (hu : nativeInteriorHeat S r T u) :
    let g := S.family.metric
    let Q : ℝ → Sc := fun t => ⟨_, normGradSqFun_contMDiff (g t) (u t).contMDiff⟩
    let H := fun t => frobeniusSqGradVector (g t) (fun y => gradFun (g t) (u t) y)
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Q p.1 p.2) (Ioo r T ×ˢ (univ : Set M)) ∧
    ContinuousOn (fun p : ℝ × M => H p.1 p.2) (Ioo r T ×ˢ (univ : Set M)) ∧
    ∀ t ∈ Ioo r T, ∀ x,
      HasDerivAt (fun v => Q v x) (ΔG (g t) (Q t) x - 2 * H t x) t := by
  intro g Q H
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let D' : RealTimeInterval :=
    { D with
      regular := Ioo r T
      regular_subset := hr.trans D.regular_subset
      regular_isOpen := isOpen_Ioo
      regular_mem_nhds := fun h => D.regular_mem_nhds (hr h) }
  let S' := S.timeRestrict D'
  have hS' : IsSolutionOn S' := isSolutionOn_timeRestrict hS (D' := D') Subset.rfl hr
  have hq : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => Q p.1 p.2) (Ioo r T ×ˢ (univ : Set M)) :=
    gradSq_joint S.family.metric isOpen_Ioo
      (fun α i j => hS'.smoothMetric.chartGramMatrix_contDiffOn
        (G := S'.family) Subset.rfl α i j) (fun t y => u t y) hu.1
  have hd := fun t ht x => (heat_quantities S' hS' u hu.1 hu.2 t ht x).1
  exact ⟨hq, rowW_cont S' hS' Q H hq hd, hd⟩

/-- Test with the negative gradient square. Only the open interval
after the source is used for Bochner and for continuity of the cost. -/
theorem native_row_heat_hessian (S : SolutionOn (I := I) (M := M) D) :
    nativeRowHeatHessianContract S := by
  intro hS a T r ν P hν ha hr u hu h1 s b hs hsb hb hg hp
  unfold nativeHeatHessianBound
  intro g Q H E₀ A
  let V : ℝ → Sc := fun t => ⟨_, normGradSqFun_contMDiff (g t) (u t).contMDiff⟩
  let Y := fun t => (-1 : ℝ) • V t
  let W := fun t x => 2 * H t x
  have hj : Icc s b ⊆ Ioo r T := fun _ h => ⟨hs.trans_le h.1, h.2.trans_lt hb⟩
  have hn (t x) : 0 ≤ Q t x := normGradSqFun_nonneg _ _ _
  have hz (t x) : 0 ≤ H t x :=
    Finset.sum_nonneg fun _ _ => metric_inner_self_nonneg (g t) x _
  have hE (t) (h : t ∈ Icc s b) : Integrable (Q t) (ν t) ∧ E₀ t ∈ Icc 0 1 := by
    let : IsProbabilityMeasure (ν t) := hν.1 t ⟨ha.trans (hj h).1.le, (hj h).2⟩
    have hi : Integrable (Q t) (ν t) := by
      refine (integrable_const (1 : ℝ)).mono' (V t).contMDiff.continuous.aestronglyMeasurable ?_
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_of_nonneg (hn t x)]
      exact h1 t (hj h) x
    refine ⟨hi, integral_nonneg (hn t), ?_⟩
    have hk := integral_mono hi (integrable_const (1 : ℝ)) (h1 t (hj h))
    rwa [integral_const, probReal_univ, one_smul] at hk
  obtain ⟨hq, hw, hd⟩ := interior_hessian S hS hr u hu
  have hy : nativeBoundedTrial s b T Y := by
    have h := (contMDiffOn_const (c := (-1 : ℝ))).mul hq
    refine ⟨h.continuousOn.mono (prod_mono_left hj),
      h.mono (prod_mono_left (Ioo_subset_Ioo hs.le le_rfl)), 1, ?_⟩
    intro t h x
    change |-1 * Q t x| ≤ 1
    rw [neg_one_mul, abs_neg, abs_of_nonneg (hn t x)]
    exact h1 t (hj h) x
  have hcost (t) (ht : t ∈ Ioc s b) (x) :
      W t x ≤ deriv (fun v => Y v x) t - ΔG (g t) (Y t) x := by
    change 2 * H t x ≤ deriv (fun v => -1 * V v x) t - ΔG (g t) ((-1 : ℝ) • V t) x
    have h : HasDerivAt (fun v => V v x) (ΔG (g t) (V t) x - 2 * H t x) t :=
      hd t (hj (Ioc_subset_Icc_self ht)) x
    rw [(h.const_mul (-1)).deriv, laplace_scale]
    linarith
  have he (t) : (∫ x, Y t x ∂ν t) = -1 * E₀ t := integral_const_mul _ _
  have he' : (∫ x, Y b x ∂ν b) - (∫ x, Y s x ∂ν s) = E₀ s - E₀ b := by
    rw [he, he]
    ring
  obtain ⟨hx, ht, hle⟩ := native_continuous_forcing S hS a T s b ν P hν (ha.trans hs.le)
    hsb hb hg hp (fun _ => Y) (fun _ => W) W (E₀ s - E₀ b) (fun _ => hy)
    (fun _ => continuousOn_const.mul (hw.mono (prod_mono_left hj)))
    (fun _ t _ x => ⟨mul_nonneg (by norm_num) (hz t x), le_rfl⟩)
    (fun _ => hcost) (fun _ _ _ => tendsto_const_nhds) (he' ▸ tendsto_const_nhds)
  have hA : (fun t => ∫ x, W t x ∂ν t) = fun t => 2 * A t :=
    funext fun _ => integral_const_mul _ _
  rw [hA] at ht hle
  rw [integral_const_mul] at hle
  obtain ⟨his, hEs⟩ := hE s (left_mem_Icc.mpr hsb.le)
  obtain ⟨hib, hEb⟩ := hE b (right_mem_Icc.mpr hsb.le)
  refine ⟨his, hib, hEs, hEb, ?_, ?_, integral_nonneg (fun t => integral_nonneg (hz t)),
    hle, by linarith only [hle, hEs.2, hEb.1]⟩
  · filter_upwards [hx] with t h
    simpa only [W, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using h.div_const 2
  · unfold IntegrableOn
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using ht.div_const 2

end DifferentialGeometry.PDE.RicciFlow
end
