/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.BufferedPointRecenter
import RicciFlow.VolumeDichotomy.PhysicalCurvatureRows
import RicciFlow.VolumeDichotomy.RegularComparisonCore
import RicciFlow.VolumeDichotomy.RegularComparisonProbes
import RicciFlow.VolumeDichotomy.CurvatureBufferProbes
import RicciFlow.VolumeDichotomy.ClosedCanonicalRecenteredQuadratic

/-! # Full nonnegative curvature on regular charts of the physical diagonal -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Bamler
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
namespace CandidateCanonicalLimitWitness

/-- Nonnegative curvature on any smooth comparison chart of the same
physical closed sequence, even when its scalar limit vanishes. The only
mass input about the limit measure here is positivity on neighborhoods. -/
theorem nonnegative_regular_comparison_of_buffers_of_closed_regularity
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {o' : M} (hzero : BallVolumeRatioLimit g o' 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (h17 : BamlerUnitSplitStaticStatement E N)
    (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    {h t m : ℝ} (hh : 0 < h) (ht : t < h) (hm : 0 < m) (hsmall : h ≤ m / 2)
    (q : ℕ → ℝ) (hq : ∀ n, m ≤ q n) (hs : ∀ n, h ≤ q n / 2) (p : ℕ → M)
    (hf : Tendsto (fun n => f (p n)) atTop atTop)
    (hesc : Tendsto (fun n => q n / f (p n)) atTop (𝓝 0))
    (K U : ℕ → Set M)
    (hKU : ModelBufferDomains hn (h := h) q (fun n => hm.trans_le (hq n)) p K U)
    (j : ℕ → ℕ) (hret : ∀ᶠ n in atTop, W.retainsScalarBuffer (fun y s => κ y s)
      n (j n) (p n) (hm.trans_le (hq n)) (hs n) (K n) (U n) ∧
      W.retainsScalarCurvature n (j n) (closure (U n)) (hm.trans_le (hq n)) h)
    (hmom : ∃ V : ℝ, ∀ᶠ n in atTop,
      let u := localSignCenteredPotential hn (q n) (f (p n)) t
      let ν := transportedPoleMeasure hn (fun y s => κ y s) (q n) h (p n) t
      Integrable (fun x => (u x) ^ 2) ν ∧ (∫ x, (u x) ^ 2 ∂ν) ≤ V)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    {d : ℕ} {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanSpace ℝ (Fin d)) D]
    [IsManifold (𝓡 d) ∞ D] [T2Space D] [SigmaCompactSpace D]
    (gD : SmoothRiemannianMetric (𝓡 d) D) (x : D) (mass : Set D → ℝ)
    (hpos : ∀ A : Set D, A ∈ 𝓝 x → 0 < mass A)
    (c : RegularSliceComparison gD x
      (fun i => W.scalarPhysicalMetric (k i) (j (k i)) (hm.trans_le (hq (k i))) t)
      (fun i => W.scalarPhysicalMeasure (k i) (j (k i)) (p (k i))
        (hm.trans_le (hq (k i))) (hs (k i)) t) mass) :
    metricAlgebraicCurvatureTensorAt gD x ∈ algebraicCurvatureOperatorNonnegativeCone := by
  let l := k ∘ c.seq
  have hl : Tendsto l atTop atTop := hk.comp c.strict.tendsto_atTop
  let pos := fun n => hm.trans_le (hq n)
  let Φ := fun i => W.scalarPhysicalMap (l i) (j (l i)) (q (l i))
  let z := fun i => c.embed i ⟨x,c.contains⟩
  let y := fun i => (Φ i).symm (z i)
  let g' := fun i => W.scalarPhysicalMetric (l i) (j (l i)) (pos (l i)) t
  let G := fun i => localSignScaledMetric hn (q (l i)) (pos (l i)) t
  obtain ⟨C,a,R,_,ha,hR,hC⟩ := c.exists_kernel_core hpos
  obtain ⟨hlifts,hratio⟩ := W.recenter_on_buffered_diagonal _ hh ht hm q hq hs p hf K U hKU j
    (hret.mono fun _ hi => hi.1) hmom l hl z (fun i => c.embed i '' C) ha hR hC
  have hy : ∀ᶠ i in atTop, y i ∈ (Φ i).source ∧ Φ i (y i) = z i :=
    hlifts.mono fun i hi => ⟨(Φ i).map_target hi.1,(Φ i).right_inv hi.1⟩
  have hwin := hl.eventually (eventually_mem_bufferWindow ht)
  have hrows := hl.eventually hret
  let δ := fun i => 1 / ((l i:ℝ)+2)
  let B := fun i => (l i:ℝ)+1
  have hnat := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hl
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ,one_div,Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 hnat)
  have hb : Tendsto B atTop atTop := tendsto_atTop_add_const_right _ 1 hnat
  have hsclose : ∀ᶠ i in atTop,
      |metricScalarAt (g' i) (z i) - metricScalarAt (G i) (y i)| ≤ δ i := by
    filter_upwards [hlifts,hy,hrows,hwin] with i hi he hr hwi
    have hc := (hr.2 t (Ioo_subset_Icc_self ((bufferWindow_endpoints hh _).2 hwi)) (y i)
      (subset_closure hi.2)).2.1
    change |metricScalarAt (g' i) (Φ i (y i)) - metricScalarAt (G i) (y i)| < δ i at hc
    rw [he.2] at hc
    exact hc.le
  let S := metricScalarAt (gD.restrictOpen c.domain) ⟨x,c.contains⟩
  have hbound : ∀ᶠ i in atTop, metricScalarAt (G i) (y i) ≤ max 0 (S+2) := by
    have hs' : Tendsto (fun i => metricScalarAt (g' i) (z i)) atTop (𝓝 S) := c.scalar_tendsto
    filter_upwards [hsclose,hs'.eventually (gt_mem_nhds (lt_add_one S)),
      hδ.eventually (gt_mem_nhds zero_lt_one)] with i hi hi' hd
    apply le_trans _ (le_max_right _ _)
    linarith [(abs_le.mp hi).1]
  apply (metricAlgebraicCurvatureTensorAt_restrictOpen_mem_curvatureOperatorNonnegativeCone_iff
    gD c.domain ⟨x,c.contains⟩).mp
  rw [mem_algebraicCurvatureOperatorNonnegativeCone]
  intro n A V Z
  obtain ⟨V',Z',C₀,hbnd,hlim⟩ := c.exists_bounded_probes A V Z
  obtain ⟨v,w,hb',ht'⟩ := exists_buffered_curvature_probes G g' Φ y z hy B δ hb hδ
    (by
      filter_upwards [hlifts,hrows,hwin] with i hi hr hwi
      exact ⟨(hr.1.2 t hwi).1 (y i) hi.2,fun v hv =>
        ((hr.2 t (Ioo_subset_Icc_self ((bufferWindow_endpoints hh _).2 hwi)) (y i)
          (subset_closure hi.2)).2.2 v hv).le⟩) A V' Z' hbnd hlim
  exact W.recentered_curvature_limit_nonnegative_of_closed_regularity
    hdim hzero κ hcompare h17 hmin hexclude hvol
    (q ∘ l) (fun i => f (p (l i))) (fun _ => t) y hm (abs_nonneg t) (le_max_left 0 (S+2))
    (fun i => hq (l i)) (fun _ => le_rfl) (fun _ => ht.le.trans hsmall) (hf.comp hl) (hesc.comp hl)
    hratio A v w hbound hb' ht'

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
