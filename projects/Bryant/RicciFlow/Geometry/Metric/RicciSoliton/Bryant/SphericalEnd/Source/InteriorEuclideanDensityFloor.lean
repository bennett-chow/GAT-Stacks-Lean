/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorEuclideanLaw
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ChartRegularDensity

/-! # A lower bound for the true Euclidean heat density on compact subsets of the regular part -/
noncomputable section
open Set Filter Function MeasureTheory Topology Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.SmoothKernel
open scoped ENNReal NNReal Manifold Topology
universe u
namespace BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
  {t : ℝ} {G : MetricFlow.{u} (Iic (0 : ℝ))} {ν : G.ConjugateHeatFlow}
  {E : InteriorTangentSequence B t (ofConjugateHeatFlowSupport ν)}
  {p : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}
  (A : E.ZoomAtlas p)
local notation "P" => ofConjugateHeatFlowSupport ν

/-- The Euclidean version of the density is positive and pointwise continuous throughout
the open image of the interior regular charts. -/
theorem ZoomAtlas.embeddedDensity_regular {s : (P).times} (hs : (s : ℝ) < 0)
    (j : (P).flow.Slice s → Euc 4) (hj : Isometry j) (y : Euc 4)
    (hy : y ∈ j '' A.interiorChartDomain s) :
    0 < embeddedDensity j y ∧ ContinuousAt (embeddedDensity j) y := by
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨i,z,rfl⟩ := mem_iUnion.mp hx
  let φ := (A.chart i.val).lim
  let st : φ.times := ⟨s,interior_subset i.2⟩
  let χ := j ∘ φ.slice st
  have heq (w : φ.Carrier) : embeddedDensity j (χ w) =
      pullFun φ id (nonterminalDensity ordConnected_Iic (P).conjugate) ((s : ℝ),w) := by
    have hsφ : (s : ℝ) ∈ φ.times := interior_subset i.2
    simp only [χ,Function.comp_apply,SmoothConvergence.pullFun,dite_eq_left hsφ,id_eq]
    exact embeddedDensity_apply hj.injective (φ.slice st w)
  refine ⟨(heq z).symm ▸ φ.pullFun_nonterminalDensity_pos (P) ordConnected_Iic i.2,?_⟩
  obtain ⟨hd,_⟩ := A.chart_pullEuclidean i.val st hs z j hj
  have ho : IsOpenEmbedding χ := isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨hd.contMDiff.continuous,hj.injective.comp (φ.injective_slice st),hd.isOpenMap⟩
  apply ho.continuousAt_iff.mp
  have hv := (φ.contMDiffAt_pullFun_nonterminalDensity ordConnected_Iic (P).conjugate
    (z := ((s : ℝ),z)) i.2).continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt
  apply hv.congr
  exact Eventually.of_forall fun w => (heq w).symm

/-- For a compact subset of the good Euclidean domain, small true conjugate mass
controls ordinary volume uniformly over its measurable subsets. -/
theorem ZoomAtlas.ae_euclidean_compact_density_floor
    (hc : (P).flow.IsHConcentrated (bamlerHn 4)) :
    ∀ᵐ s : ℝ, ∀ (hs : s ∈ (P).times), s < 0 →
      ∀ (j : (P).flow.Slice ⟨s,hs⟩ → Euc 4), Isometry j →
      ∀ K : Set (Euc 4), IsCompact K → K ⊆ j '' A.interiorChartDomain ⟨s,hs⟩ →
        ∃ c : ℝ, 0 < c ∧ ∀ D : Set (Euc 4), MeasurableSet D → D ⊆ K →
          ENNReal.ofReal c * volume D ≤
            (((P).conjugate.probability ⟨s,hs⟩).toMeasure.map j) D := by
  classical
  filter_upwards [A.ae_euclidean_law hc] with s hl
  intro hs hs₀ j hj K hK hsub
  let U := j '' A.interiorChartDomain ⟨s,hs⟩
  let v := embeddedDensity j
  obtain ⟨_,hm⟩ := hl hs hs₀ j hj
  have hh (y : Euc 4) (hy : y ∈ K) := A.embeddedDensity_regular hs₀ j hj y (hsub hy)
  obtain ⟨c,hc₀,hlow⟩ : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ K, c ≤ v y := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1,zero_lt_one,he ▸ by simp⟩
    obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn hne (f := v)
      (fun y hy => (hh y hy).2.continuousWithinAt)
    exact ⟨v x,(hh x hx).1,isMinOn_iff.mp hmin⟩
  refine ⟨c,hc₀,?_⟩
  intro D hD hDK
  rw [hm,withDensity_apply _ hD]
  rw [← Measure.restrict_apply_univ (μ := volume) (s := D),← lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hD] with y hy
  rw [indicator_of_mem (hsub (hDK hy))]
  exact ENNReal.ofReal_le_ofReal (hlow y (hDK hy))

end BryantBlueprint.PhysicalSourceSlabs.InteriorTangentSequence
