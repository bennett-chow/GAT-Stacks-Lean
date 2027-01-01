/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupDiscreteBound
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PotentialCoreBounds
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.GibbsWindowLimit

/-! # The first-stage cylindrical entropy floor tested on a window in physical coordinates -/
set_option autoImplicit false
noncomputable section
open Set Filter Function MeasureTheory Topology Bamler Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Entropy
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology ENNReal NNReal Manifold
universe u v
namespace BryantBlueprint.FirstBlowupSlab
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {t : ℕ → Ico 0 S.endTime} {pole : ∀ n, S.flow.Slice (t n)}
  {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] {a b : ℝ} {B : FirstBlowupSlab S t pole l a b}
  {F : MetricFlow.{u} (Ioc a b)} {ν : F.ConjugateHeatFlow}
  {q : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨b, B.greatest.1⟩} (D : B.RadiusAtlas ν q)

/-- For almost every earlier time on each physical slab, the original closed Nash
floor bounds the true window mass, true first moment, and true exponential partition
in any measurable marking that realizes the actual volumes on the regular charts. -/
theorem RadiusAtlas.ae_marked_window_entropy
    (hc : (ofConjugateHeatFlowSupport ν).flow.IsHConcentrated (bamlerHn 4))
    (hpt : (ofConjugateHeatFlowSupport ν).HasSingletonSlice b)
    {u v : ℝ} (hu : a + 1 < u) (huv : u ≤ v) (hv : v < b) (W₀ : ℝ)
    (hfloor : ∀ s ∈ Icc u v, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, W₀ - ε <
      pointedNashEntropy (B.metric n) (B.normalizedKernel n (B.kernel n)) s b (B.physicalPole n))
    {X : Type v} [MeasurableSpace X] (η : Measure X) :
    ∀ᵐ s : ℝ, ∀ (hs : s ∈ Ioc a b), s ∈ Icc u v →
      ∀ J : (ofConjugateHeatFlowSupport ν).flow.Slice ⟨s,hs⟩ ≃ᵐ X,
      (∀ (i : D.2.2.chartIndex) (ht : s ∈ interior (D.2.2.chart i).lim.times)
        (L : Set (D.2.2.chart i).lim.Carrier), IsCompact L →
        η (J '' ((D.2.2.chart i).lim.slice ⟨s,interior_subset ht⟩ '' L)) =
          riemannianVolumeMeasure (𝓡 (D.2.2.chart i).lim.dim) (D.2.2.chart i).lim.Carrier
            ((D.2.2.chart i).lim.metric s) L) →
      ∀ T : Set X, MeasurableSet T → ∀ h : X → ℝ, Measurable h →
      let Ω := ((ofConjugateHeatFlowSupport ν).conjugate.probability ⟨s,hs⟩).toMeasure.map J
      let m := Ω.real T
      0 < m → (∀ x ∈ T, 0 ≤ h x) → IntegrableOn h T Ω →
      IntegrableOn (fun x => Real.exp (-h x)) T η →
      ∀ Z > (0 : ℝ),
        perelmanDensityPrefactor 4 (b-s) * (∫ x in T, Real.exp (-h x) ∂η) ≤ Z →
        W₀ + 2 ≤ (∫ x in T, h x ∂Ω)/m + Real.log (Z/m) +
          Real.sqrt ((1-m)/m * (4+4*(b-s))) := by
  classical
  obtain ⟨ρ,hρ,Z₀,_,_,_,hnull,_,_,hwise⟩ :=
    D.2.2.setting.converges.exists_subsequence_timewise (D.2.2.setting.ordConnected none)
  filter_upwards [D.ae_potential_cores hc hpt hu huv hv,measure_eq_zero_iff_ae_notMem.mp hnull]
    with s hcore hz
  intro hs hband J hvol T hT h hm Ω m hmass hnon hint hexp Z hZ hpart
  let st : (ofConjugateHeatFlowSupport ν).times := ⟨s,hs⟩
  let μ := ((ofConjugateHeatFlowSupport ν).conjugate.probability st).toMeasure
  let C₀ := perelmanDensityPrefactor 4 (b-s)
  have hsb := hband.2.trans_lt hv
  have hwait := hu.trans_le hband.1
  have hc₀ : 0 < C₀ := prefactor_pos _ (sub_pos.mpr hsb)
  let : IsProbabilityMeasure Ω := (Measure.isProbabilityMeasure_map_iff
    (μ := μ) J.measurable.aemeasurable).mpr inferInstance
  let M := ∫ x in T, h x ∂Ω
  have hMn : 0 ≤ M := setIntegral_nonneg hT hnon
  apply gibbs_le_of_all_mesh_and_threshold hmass hZ
  intro r hr δ hδ
  let r₀ : ℝ≥0 := ⟨r,hr.1.le⟩
  have ht' := J.measurable hT
  have hμ (A : Set X) : Ω A = μ (J ⁻¹' A) := J.measurableEmbedding.map_apply _ A
  have hr' : (r₀ : ℝ≥0∞) < μ (J ⁻¹' T) := by
    rw [← hμ T,← ENNReal.ofReal_coe_nnreal,← ofReal_measureReal (μ := Ω)]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.1.le |>.mpr hr.2
  obtain ⟨K⟩ := hcore hs hband (J ⁻¹' T) ht' (h ∘ J) (hm.comp J.measurable) δ hδ r₀ hr'
  let V (i : ℕ) := J '' K.sliceCore i
  have hVm (i : ℕ) : MeasurableSet (V i) := J.measurableEmbedding.measurableSet_image.mpr
    ((K.compact i).image ((D.2.2.chart (K.index i)).lim.continuous_slice _)).measurableSet
  have hsub (i : ℕ) : V i ⊆ T := image_subset_iff.mpr (K.in_window i)
  have hmass' (i : ℕ) : Ω.real (V i) = μ.real (K.sliceCore i) := by
    change (Ω (J '' K.sliceCore i)).toReal = _
    rw [hμ,J.injective.preimage_image]
    rfl
  have hη (i : ℕ) : η (V i) = K.chartVolume i := hvol _ (K.interior_time i) _ (K.compact i)
  have hσ (i j : ℕ) (hij : i ≠ j) : Disjoint (V i) (V j) :=
    disjoint_image_of_injective J.injective (K.disjoint hij)
  have hdisj : (K.finite : Set ℕ).PairwiseDisjoint V := fun i _ j _ hij => hσ i j hij
  have hlower (i : ℕ) (x : X) (hx : x ∈ V i) : K.weight i ≤ h x := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact (K.oscillation i y hy).1
  have hupper (i : ℕ) (x : X) (hx : x ∈ V i) : h x ≤ K.weight i + δ := by
    obtain ⟨y,hy,rfl⟩ := hx
    exact (K.oscillation i y hy).2
  have hM := core_sum_le_window_moment Ω K.finite V hT h hint hnon K.weight (fun i _ => hVm i)
    hdisj (fun i _ => hsub i) (fun i _ => measure_ne_top Ω (V i))
    (fun i _ => hlower i)
  have hE := core_sum_le_window_partition η K.finite V hT h hexp K.weight δ (fun i _ => hVm i)
    hdisj (fun i _ => hsub i) (fun i _ => (hη i).trans_ne (K.volume_ne_top i)) (fun i _ => hupper i)
  have hE' : C₀ * (∑ i ∈ K.finite, (K.chartVolume i).toReal * Real.exp (-K.weight i)) ≤
      Real.exp δ * Z := by
    simp only [Measure.real,hη] at hE
    calc
      _ ≤ C₀ * (Real.exp δ * ∫ x in T, Real.exp (-h x) ∂η) :=
        mul_le_mul_of_nonneg_left hE hc₀.le
      _ = Real.exp δ * (C₀ * ∫ x in T, Real.exp (-h x) ∂η) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpart (Real.exp_pos _).le
  have hfloor' := K.entropy_floor_le hwait hsb (hfloor s hband) hρ (hwise s ⟨hs,hz⟩)
  simp only [hmass'] at hM
  let mp (i : ℕ) := μ.real (K.sliceCore i)
  have hp : 0 < ∑ i ∈ K.finite, mp i := hr.1.trans K.mass
  obtain ⟨i,hi,him⟩ := (Finset.sum_pos_iff_of_nonneg (fun i (_ : i ∈ K.finite) =>
    show 0 ≤ mp i from ENNReal.toReal_nonneg)).mp hp
  have hEz : 0 < C₀ * ∑ i ∈ K.finite, (K.chartVolume i).toReal * Real.exp (-K.weight i) :=
    mul_pos hc₀ (Finset.sum_pos' (fun i (_ : i ∈ K.finite) =>
    mul_nonneg (show 0 ≤ (K.chartVolume i).toReal from ENNReal.toReal_nonneg) (Real.exp_pos _).le)
    ⟨i,hi,mul_pos (K.volume_pos_of_mass_pos i him) (Real.exp_pos _)⟩)
  exact hfloor'.trans (core_gibbs_le_window hr.1 K.mass.le hMn hM hEz hE' (by linarith))

end BryantBlueprint.FirstBlowupSlab
