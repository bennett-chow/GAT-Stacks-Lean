/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarBracketLaplacianCost
import RicciFlow.VolumeDichotomy.ClosedTangentScalarSelfsimilarityEnergy

/-! # Vanishing scalar-Laplacian error on the original closed rows

The almost-selfsimilar parameter bounds the actual scalar L1 error at every
time. The original presentation's unit Nash anchor supplies the entropy cap.
The test needs only genuine heat evolution and an eventual initial C1 bound.
No target all-poles bound, limiting Nash constant or Hessian budget is assumed.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Geometry RicciFlow.Bamler.Entropy RicciFlow.Bamler.Structure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {L : ℝ} {Q : MetricFlowPair.{u} (Iic (0 : ℝ))}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L Q)
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- On each fixed negative band, the literal original-row scalar error
times the absolute Laplacian of a heat test tends to zero. Its spatial and
temporal integrability are derived from the actual compact kernel. -/
theorem scalar_defect_laplacian_cost_tendsto_zero {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0))
    (hgood : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i 0 (P.pole i) (ε i) 1)
    {c d C : ℝ} (hcd : c < d) (hd : d < 0) (hC : 0 ≤ C)
    (u : ℕ → ℝ → N → ℝ)
    (hu : ∀ᶠ i in atTop, ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (Function.uncurry (u i)) (Icc c d ×ˢ univ))
    (hheat : ∀ᶠ i in atTop, ∀ t ∈ Ioo c d, ∀ x,
      HasDerivAt (fun r => u i r x) (sliceLaplacian (P.metric i) t (u i t) x) t)
    (hgrad : ∀ᶠ i in atTop, ∀ x, normGradSqFun (P.metric i c) (u i c) x ≤ C) :
    let K i := heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
      (P.ricciFlow i).locallySmooth
    let w i t x := perelmanDifferentialBracket (P.metric i t) (0-t)
      (kernelPotential (P.metric i) (K i) t 0 (P.pole i)) x
    let ν i t := conjugateKernelMeasure (P.metric i) (K i) 0 (P.pole i) t
    let A i t x := |P.unitNashAnchor i-w i t x| *
      |sliceLaplacian (P.metric i) t (u i t) x|
    (∀ᶠ i in atTop, (∀ t ∈ Icc c d, Integrable (A i t) (ν i t)) ∧
      IntegrableOn (fun t => ∫ x, A i t x ∂ν i t) (Icc c d)) ∧
      Tendsto (fun i => ∫ t in c..d, ∫ x, A i t x ∂ν i t) atTop (𝓝 0) := by
  intro K w ν A
  let B : ℝ := max (-L) 0
  have hB : 0 ≤ B := le_max_right _ _
  have hanchor : ∀ᶠ i in atTop, |P.unitNashAnchor i| ≤ B := by
    filter_upwards [P.entropy] with i hi
    have hlo : L ≤ P.unitNashAnchor i := by simpa only [unitNashAnchor,zero_sub] using hi
    rw [abs_of_nonpos (P.unitNashAnchor_nonpos i)]
    exact (neg_le_neg hlo).trans (le_max_left _ _)
  have hinv : Tendsto (fun i => (ε i)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hε,hgood.mono fun _ h => h.epsilon_pos⟩)
  have hband : ∀ᶠ i in atTop, Icc c d ⊆ Icc (splittingStart 0 (ε i) 1)
      (splittingEnd 0 (ε i) 1) := by
    filter_upwards [hinv.eventually (eventually_gt_atTop (-c)),
      hε.eventually (Iio_mem_nhds (neg_pos.mpr hd))] with i hlo hhi
    change ε i < -d at hhi
    simp only [splittingStart,splittingEnd,one_pow,mul_one,zero_sub]
    exact Icc_subset_Icc (by linarith only [hlo]) (by linarith only [hhi])
  have hdepth : Tendsto (fun i => (P.depth i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  have hbounds : ∀ᶠ i in atTop,
      (∀ t ∈ Icc c d, Integrable (A i t) (ν i t)) ∧
      IntegrableOn (fun t => ∫ x, A i t x ∂ν i t) (Icc c d) ∧
      (∫ t in c..d, ∫ x, A i t x ∂ν i t) ≤
        Real.sqrt (ε i*(d-c))*
          Real.sqrt ((Module.finrank ℝ E : ℝ)*C*(2*B+ε i)/2) := by
    filter_upwards [hgood,hband,hdepth.eventually (eventually_gt_atTop (-c)),
      hanchor,hu,hheat,hgrad] with i hi hb hdepth hWi hui hheati hgradi
    let q := -((P.depth i : ℝ)+1)
    have hq : q < 0 := by dsimp only [q]; linarith [Nat.cast_nonneg (α := ℝ) (P.depth i)]
    have hqc : q ≤ c := by dsimp only [q]; linarith only [hdepth]
    let S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) (closedPoleSlab (P.depth i) 0 le_rfl) :=
      {base.metric := P.metric i}
    have hS : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn hq (P.ricciFlow i)
    have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric i)
      ordConnected_Icc (P.ricciFlow i).locallySmooth q (left_mem_Icc.mpr hq.le) 0
      (right_mem_Icc.mpr hq.le) hq.le
    have hg := (P.ricciFlow i).locallySmooth q (left_mem_Icc.mpr hq.le) 0
      (right_mem_Icc.mpr hq.le) hq.le
    have hcarrier : Icc c d ⊆ (closedPoleSlab (P.depth i) 0 le_rfl).carrier :=
      fun t ht => ⟨hqc.trans ht.1,(ht.2.trans hd.le)⟩
    have herr (t : ℝ) (ht : t ∈ Icc c d) :
        (∫ x, |w i t x-P.unitNashAnchor i| ∂ν i t) ≤ ε i := by
      have he := hi.scalar_error t (hb ht)
      change selfsimilarScalarError (P.metric i) (K i) 0 1 (P.pole i) t ≤
        ENNReal.ofReal (ε i) at he
      rw [selfsimilarScalarError_eq_ofReal_integral hK (hqc.trans ht.1)
        (ht.2.trans_lt hd) le_rfl 1 (P.pole i)] at he
      apply (ENNReal.ofReal_le_ofReal_iff hi.epsilon_pos.le).mp
      simpa only [w,ν,unitNashAnchor,one_pow,zero_sub] using he
    have hc := closedTangent_scalar_defect_laplacian_cost_of_initial_gradient_bound
      S hS (fun _ ht => ht) hg hK hqc hcd hd le_rfl hcarrier (P.pole i)
      (P.unitNashAnchor i) (u i) hui hheati hC hgradi herr
    refine ⟨hc.1,hc.2.1,hc.2.2.trans ?_⟩
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply Real.sqrt_le_sqrt
    have hm := mul_le_mul_of_nonneg_left
      (show 2*|P.unitNashAnchor i|+ε i ≤ 2*B+ε i by linarith only [hWi])
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)) hC)
    exact div_le_div_of_nonneg_right hm (by norm_num)
  have hlim : Tendsto (fun i => Real.sqrt (ε i*(d-c))*
      Real.sqrt ((Module.finrank ℝ E : ℝ)*C*(2*B+ε i)/2)) atTop (𝓝 0) := by
    have h₁ := (hε.mul_const (d-c)).sqrt
    have h₂ : Tendsto (fun i => Real.sqrt ((Module.finrank ℝ E : ℝ)*C*(2*B+ε i)/2))
        atTop (𝓝 (Real.sqrt ((Module.finrank ℝ E : ℝ)*C*(2*B+0)/2))) :=
      ((tendsto_const_nhds.mul (tendsto_const_nhds.add hε)).div_const 2).sqrt
    simpa only [zero_mul,Real.sqrt_zero,zero_mul] using h₁.mul h₂
  refine ⟨hbounds.mono (fun _ h => ⟨h.1,h.2.1⟩),?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => intervalIntegral.integral_nonneg_of_forall hcd.le
      (fun _ => integral_nonneg (fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))))
    (hbounds.mono fun _ h => h.2.2)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
