/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeAdjointPositivity
import RicciFlow.Geometry.Flow.RicciFlow.NativeRowFisher
import RicciFlow.Geometry.Flow.RicciFlow.NativePairConservation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction

/-! # Fisher control on all proper source slabs -/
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

open DifferentialGeometry.Analysis.Laplacian.MetricExtension
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Analysis.Parabolic

/-- One positive conjugate solution throughout the open source interval.
Both the unweighted cutoff costs and the integrated Fisher estimate hold
on every closed interior window. -/
def nativeFisherFamily {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (a T B K₀ m : ℝ)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) : Prop :=
  let g := S.family.metric
  let μ := fun t => riemannianVolumeMeasure I M (g t)
  ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => k p.1 p.2)
    (Ioo a T ×ˢ univ) ∧
  (∀ t ∈ Ioo a T, (∫ x, k t x ∂μ t) = 1 ∧
    ∀ x, (0 < k t x ∧ k t x ≤ K₀ / (T - t) ^ m) ∧
      HasDerivAt (fun v => k v x)
        (-ΔG (g t) (k t) x + metricScalarAt (g t) x * k t x) t) ∧
  ∀ s c : ℝ, a < s → s < c → c < T →
    rowSlabBounds S k c (c - s) (K₀ / (T - c) ^ m) B ∧
    rowFisherEstimate S k c (c - s) B

/-- Localize the Fisher argument in time and derive the spatial cutoff
costs from the one-sided logarithmic Laplacian inequality. -/
def nativeFisherSlabsContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ a T B K₀ m : ℝ, 0 ≤ B → 0 < K₀ → 0 ≤ m → Ioo a T ⊆ D.regular →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure I M (g t)
    (∀ t ∈ Ioo a T, IsFiniteMeasure (μ t) ∧ ∀ x, -B ≤ metricScalarAt (g t) x) →
    (∀ s c : ℝ, a < s → s < c → c < T → slabLogLaplacian S s (c - s)) →
    ∀ f : ℝ → M → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => f p.1 p.2)
        (Ioo a T ×ˢ univ) →
      (∀ t ∈ Ioo a T, ContMDiff I 𝓘(ℝ) ∞ (f t) ∧ (∫ x, f t x ∂μ t) = 1 ∧
        ∀ x, (0 < f t x ∧ f t x ≤ K₀ / (T - t) ^ m) ∧
          HasDerivAt (fun s => f s x)
            (metricScalarAt (g t) x * f t x - laplacian (LeviCivita (g t)) (g t) (f t) x) t) →
      ∃ k : ℝ → C^∞⟮I, M; ℝ⟯, (∀ t ∈ Ioo a T, ⇑(k t) = f t) ∧
        nativeFisherFamily S a T B K₀ m k

open DifferentialGeometry.Analysis.ConvexLogCutoff
open private logCut logCut_support from RicciFlow.Geometry.Flow.RicciFlow.NativeExceptionalCutoff
open private lap_cost gradient_cost from RicciFlow.Geometry.Flow.RicciFlow.NativePairConservation

local notation "Sc" => C^∞⟮I, M; ℝ⟯
variable {D : RealTimeInterval}

private lemma fisher_slab_bounds (S : SolutionOn (I := I) (M := M) D)
    {s c B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (k : ℝ → Sc)
    (hl : slabLogLaplacian S s (c - s))
    (hr : ∀ t ∈ Icc s c,
      let g := S.family.metric t
      let μ := riemannianVolumeMeasure I M g
      IsFiniteMeasure μ ∧ (∫ x, k t x ∂μ) = 1 ∧
        ∀ x, k t x ≤ K ∧ -B ≤ metricScalarAt g x) :
    rowSlabBounds S k c (c - s) K B := by
  have htime (r : ℝ) (h : r ∈ Icc 0 (c - s)) : c - r ∈ Icc s c :=
    ⟨le_sub_comm.mpr h.2, sub_le_self _ h.1⟩
  obtain ⟨L, A, hL, ha, hf⟩ := hl
  let χ := logCut L
  have hs := logCut_support L ha
  have hb (j : ℕ) (x : M) : χ j x ∈ Icc 0 1 :=
    (cutoff_spec j).2.2.1 _ (neg_nonpos.mpr (zero_le_one.trans (hL x)))
  have ht : Tendsto (fun j : ℕ => 2 * A / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun j : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  refine ⟨hK, hB, fun r h => hr _ (htime r h), χ, hs, hb,
    fun x => tendsto_cutoff (-L x), _, ht, ?_⟩
  intro j r h
  have hh := htime r h
  have hcost := hf (c - r - s) ⟨sub_nonneg.mpr hh.1, sub_le_sub hh.2 le_rfl⟩
  rw [add_sub_cancel] at hcost
  obtain ⟨hi, hu⟩ := lap_cost (S.family.metric (c - r)) L j (hs j) A hcost
  exact (gradient_cost _ _ (hs j) (hb j) hi).2.trans hu

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma fisher_bundle (f : ℝ → M → ℝ) {a T : ℝ}
    (hf : ∀ t ∈ Ioo a T, ContMDiff I 𝓘(ℝ) ∞ (f t)) :
    ∃ k : ℝ → Sc, ∀ t ∈ Ioo a T, ⇑(k t) = f t := by
  have hh (t : ℝ) : ∃ w : Sc, t ∈ Ioo a T → ⇑w = f t := by
    by_cases h : t ∈ Ioo a T
    · exact ⟨⟨f t, hf t h⟩, fun _ => rfl⟩
    exact ⟨0, fun ht => (h ht).elim⟩
  choose k hk using hh
  exact ⟨k, hk⟩

/-- The only restriction of the flow replaces the set of regular times
by the open source interval. The metric, volume and density stay fixed. -/
theorem native_fisher_slabs (S : SolutionOn (I := I) (M := M) D) :
    nativeFisherSlabsContract S := by
  intro hS a T B K₀ m hB hK hm hr g μ hv hl f hf he
  obtain ⟨k, hk⟩ := fisher_bundle f (fun t ht => (he t ht).1)
  have hsm : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => k p.1 p.2)
      (Ioo a T ×ˢ univ) :=
    hf.congr (fun p h => congrFun (hk p.1 h.1) p.2)
  have hk' (t : ℝ) (ht : t ∈ Ioo a T) : (∫ x, k t x ∂μ t) = 1 ∧
      ∀ x, (0 < k t x ∧ k t x ≤ K₀ / (T - t) ^ m) ∧
        HasDerivAt (fun s => k s x)
          (-ΔG (g t) (k t) x + metricScalarAt (g t) x * k t x) t := by
    refine ⟨by rw [hk t ht]; exact (he t ht).2.1, ?_⟩
    intro x
    obtain ⟨hb, hd⟩ := (he t ht).2.2 x
    refine ⟨by rw [hk t ht]; exact hb, ?_⟩
    have heq : (fun s => k s x) =ᶠ[𝓝 t] (fun s => f s x) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using congrFun (hk s hs) x
    have he' : laplacian (LeviCivita (g t)) (g t) (f t) x = ΔG (g t) (k t) x := by
      rw [← hk t ht]
      exact laplacian_levi_eq _ (k t).contMDiff x
    rw [he', sub_eq_neg_add] at hd
    have hx := congrFun (hk t ht) x
    rw [hx]
    exact hd.congr_of_eventuallyEq heq
  refine ⟨k, hk, hsm, hk', ?_⟩
  intro s c hs hsc hc
  have hj : Icc s c ⊆ Ioo a T := fun _ h => ⟨hs.trans_le h.1, h.2.trans_lt hc⟩
  have hcost : rowSlabBounds S k c (c - s) (K₀ / (T - c) ^ m) B := by
    have hgap := sub_pos.mpr hc
    refine fisher_slab_bounds S hB (by positivity) k (hl s c hs hsc hc) ?_
    intro t ht
    have h := hj ht
    refine ⟨(hv t h).1, (hk' t h).1, fun x => ⟨((hk' t h).2 x).1.2.trans ?_,
      (hv t h).2 x⟩⟩
    exact div_le_div_of_nonneg_left hK.le (by positivity)
      (Real.rpow_le_rpow hgap.le (sub_le_sub_left ht.2 T) hm)
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let D' : RealTimeInterval :=
    { D with
      regular := Ioo a T
      regular_subset := hr.trans D.regular_subset
      regular_isOpen := isOpen_Ioo
      regular_mem_nhds := fun h => D.regular_mem_nhds (hr h) }
  let S' := S.timeRestrict D'
  have hS' : IsSolutionOn S' := isSolutionOn_timeRestrict hS (D' := D') Subset.rfl hr
  exact ⟨hcost, native_row_fisher S' k hS' hsm (fun t h x => ((hk' t h).2 x).1.1)
    (fun t h x => ((hk' t h).2 x).2) c (c - s) _ B (sub_pos.mpr hsc)
    (fun _ h => hj ⟨le_sub_comm.mpr h.2, sub_le_self _ h.1⟩) hcost⟩

end DifferentialGeometry.PDE.RicciFlow
end
