/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatSquareOrder

/-! # Move the gradient energy forward on the actual row -/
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

local notation "Sc" => C^∞⟮I, M; ℝ⟯

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Compare the integrated gradient energies of a caloric path at both
proper times. Keep the same completed row and positive representative. -/
def nativeRowEnergyTransferContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ a T B K₀ d : ℝ, Ioo a T ⊆ D.regular →
    let g := S.family.metric
    let μ := fun r => riemannianVolumeMeasure I M (g r)
    ∀ (k : ∀ t, Lp ℝ 2 (μ t)) (ρ : ℝ → Sc), nativeFisherFamily S a T B K₀ d ρ →
    (∀ t ∈ Ioo a T, ⇑(ρ t) =ᵐ[μ t] k t) →
    ∀ s b c : ℝ, a < s → s < b → b < c → c < T →
    ∀ u, nativeInteriorHeat S s T u →
    let ν := fun t => nativeRowMeasure (μ t) (k t)
    let G := fun t => normGradSqFun (g t) (u t)
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc b c, ∀ x, G t x ≤ C) →
      Integrable (G c) (ν c) ∧ (∫ x, G c x ∂ν c) ≤ ∫ x, G b x ∂ν b

open private fisher_reweight from RicciFlow.Geometry.Flow.RicciFlow.NativeFisherAction

/-- The positive Hessian action is the earlier energy minus the later one. -/
theorem native_row_energy_transfer {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeRowEnergyTransferContract S := by
  intro hS a T B K₀ d hr g μ k ρ hf he s b c hs hb hc ht u hu ν G hG
  obtain ⟨C, hC, hbound⟩ := hG
  have hsT : Ioo s T ⊆ Ioo a T := Ioo_subset_Ioo_left hs.le
  have hreg := hsT.trans hr
  let D' : RealTimeInterval :=
    { D with
      regular := Ioo s T
      regular_subset := hreg.trans D.regular_subset
      regular_isOpen := isOpen_Ioo
      regular_mem_nhds := fun h => D.regular_mem_nhds (hreg h) }
  let S' := S.timeRestrict D'
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hS' : IsSolutionOn S' := isSolutionOn_timeRestrict hS (D' := D') Subset.rfl hreg
  have hj (r : ℝ) (h : r ∈ Icc 0 (c - b)) : c - r ∈ Icc b c :=
    ⟨le_sub_comm.mpr h.2, sub_le_self _ h.1⟩
  have hsl := (hf.2.2 b c (hs.trans hb) hc ht).1
  have hp (t : ℝ) (h : t ∈ Ioo a T) (x : M) := ((hf.2.1 t h).2 x).1.1
  have hbr := native_row_bochner S' ρ hS' (hf.1.mono (prod_mono hsT Subset.rfl))
    (fun t h => hp t (hsT h)) (fun t h x => ((hf.2.1 t (hsT h)).2 x).2)
    c (c - b) _ B (sub_pos.mpr hc)
    (fun r h => ⟨hb.trans_le (hj r h).1, (hj r h).2.trans_lt ht⟩) hsl u C hC
    hu.1 hu.2 (fun r h => hbound _ (hj r h))
  have hi : Integrable (fun x => ρ (c - 0) x * G (c - 0) x) (μ (c - 0)) :=
    hbr.1 0 (left_mem_Icc.mpr (sub_nonneg.mpr hc.le))
  rw [sub_zero] at hi
  have hb' : b ∈ Ioo a T := ⟨hs.trans hb, hc.trans ht⟩
  have hc' : c ∈ Ioo a T := ⟨(hs.trans hb).trans hc, ht⟩
  have wb := fisher_reweight (μ b) (k b) (he b hb') (hp b hb') (G b)
  have wc := fisher_reweight (μ c) (k c) (he c hc') (hp c hc') (G c)
  refine ⟨wc.1.mpr hi, ?_⟩
  unfold ν
  rw [wb.2, wc.2]
  have hdiff : 0 ≤ (∫ x, ρ (c - (c - b)) x * G (c - (c - b)) x ∂μ (c - (c - b))) -
      ∫ x, ρ (c - 0) x * G (c - 0) x ∂μ (c - 0) := by
    refine le_trans ?_ hbr.2.2.2.le
    apply mul_nonneg (by norm_num)
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := c - b))]
      with r h
    apply integral_nonneg
    intro x
    apply mul_nonneg (hp _ ⟨hb'.1.trans_le (hj r h).1, (hj r h).2.trans_lt ht⟩ x).le
    unfold frobeniusSqGradVector
    exact Finset.sum_nonneg fun _ _ => metric_inner_self_nonneg _ _ _
  rw [sub_sub_cancel, sub_zero] at hdiff
  exact sub_nonneg.mp hdiff

end DifferentialGeometry.PDE.RicciFlow
end
