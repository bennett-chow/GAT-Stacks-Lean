/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PhysicalBufferRows
import RicciFlow.VolumeDichotomy.PhysicalCurvatureRows
import RicciFlow.VolumeDichotomy.PhysicalMetricRows
import RicciFlow.VolumeDichotomy.BufferedBallCapture
import RicciFlow.VolumeDichotomy.RegularComparisonBall
import RicciFlow.VolumeDichotomy.SpatialComparisonComposition

/-! # Recovering spatial scalar noncollapse on the entire regular slice -/
noncomputable section
open TopologicalSpace
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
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


/-- Li–Wang scalar-ball noncollapse transfers from the actual scaled soliton
metrics to the whole smooth slice. Each ball may choose its own comparison
neighborhood and index. The constant is independent of both. -/
theorem noncollapse_of_regular_exhaustion
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o) (μ : M → ℝ → Measure M)
    {h t : ℝ} (hh : 0 < h) (ht : t < h) (q : ℕ → ℝ) (hq : ∀ n, 0 < q n)
    (hs : ∀ n, h ≤ q n / 2) (p : ℕ → M) (K U : ℕ → Set M)
    (hKU : ModelBufferDomains hn (h := h) q hq p K U)
    (j : ℕ → ℕ) (hret : ∀ᶠ n in atTop,
      W.retainsScalarBuffer μ n (j n) (p n) (hq n) (hs n) (K n) (U n) ∧
      W.retainsScalarCurvature n (j n) (closure (U n)) (hq n) h ∧
      W.retainsPhysicalMetric n (j n) (closure (U n)) (hq n) h)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) D]
    [IsManifold (𝓡 4) ∞ D] [T2Space D] [RegularSpace D] [SigmaCompactSpace D]
    (gD : SmoothRiemannianMetric (𝓡 4) D) (mass : Set D → ℝ)
    (hpos : ∀ x : D, ∀ C : Set D, C ∈ 𝓝 x → 0 < mass C)
    (hcompact : ∀ x r, IsCompact (riemannianClosedBallOf gD x r))
    (hex : ∀ x : D, ∀ C : Set D, IsCompact C →
      ∃ c : RegularSliceComparison gD x
        (fun i => W.scalarPhysicalMetric (k i) (j (k i)) (hq (k i)) t)
        (fun i => W.scalarPhysicalMeasure (k i) (j (k i)) (p (k i)) (hq (k i)) (hs (k i)) t) mass,
        C ⊆ c.domain)
    {η : ℝ} (hnc : ∀ s < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn s) η) :
    ScalarBallNoncollapse gD (η / 8^4) := by
  let g₀ := fun n => localSignScaledMetric hn (q n) (hq n) t
  let : MetrizableSpace M := Manifold.metrizableSpace 𝓘(ℝ, E) M
  let : T3Space M := inferInstance
  have hncs (n : ℕ) : ScalarBallNoncollapse (g₀ n) η := by
    exact (hnc _ ((div_lt_one (hq n)).mpr
      (ht.trans ((hs n).trans_lt (half_lt_self (hq n)))))).scaleMetric _ _
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simpa using W.source.dimension
  suffices hsuff : ScalarBallNoncollapse gD (η / 8 ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))) by
    simpa using hsuff
  apply scalarBallNoncollapse_of_comparison_charts gD g₀ hncs hdim
  intro x r hr hscalar
  let A := 3*r/4
  have hA : 0 < A := by dsimp [A]; positivity
  have hAr : A < r := by dsimp [A]; linarith
  let B := riemannianClosedBallOf gD x A
  obtain ⟨c,hdom⟩ := hex x _ (hcompact x r)
  let ε := (r⁻¹)^2
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨e,hmap,hmaps⟩ := c.exists_ball_maps hA hAr hε (hcompact x r) hdom
  obtain ⟨C,a,R,_,ha,hR,hcore⟩ := c.exists_kernel_core (hpos x)
  let l := k ∘ c.seq
  have hl : Tendsto l atTop atTop := hk.comp c.strict.tendsto_atTop
  let Φ := fun i => W.scalarPhysicalMap (l i) (j (l i)) (q (l i))
  let G := fun i => W.scalarPhysicalMetric (l i) (j (l i)) (hq (l i)) t
  let Y := fun i => (e i : D → N) '' B
  have hd : ∀ᶠ i in atTop, ∀ z ∈ c.embed i '' C, ∀ y ∈ Y i,
      riemannianEDistOf (G i) z y ≤ ENNReal.ofReal (R+3*A) := by
    filter_upwards [hcore,hmaps] with i hi hm
    rintro z hz _ ⟨x',hx',rfl⟩
    rw [ENNReal.ofReal_add hR.le (by positivity)]
    exact (riemannianEDistOf_triangle _ _ (c.embed i ⟨x,c.contains⟩) _).trans
      (add_le_add (hi.2.2 z hz) (hm x' hx').1)
  have hlift := W.eventually_lifts_bounded_set μ hh ht q hq hs p K U hKU j
    (hret.mono fun _ hi => hi.1) l hl (fun i => c.embed i '' C) Y ha
    (R := R+3*A) (by positivity) (hcore.mono fun _ hi => hi.2.1) hd
  have hz : Tendsto (fun i => 1 / ((l i : ℝ)+2)) atTop (𝓝 0) := by
    simpa only [one_div,comp_def] using tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right
      _ 2 ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hl))
  obtain ⟨i,hi,hc,hw,hrw,hsml⟩ := (hlift.and (hmaps.and
    ((hl.eventually (eventually_mem_bufferWindow ht)).and
      ((hl.eventually hret).and (hz.eventually (gt_mem_nhds hε)))))).exists
  have hslab := Ioo_subset_Icc_self ((bufferWindow_endpoints hh _).2 hw)
  have hY (y : D) (hy : y ∈ B) := hi (e i y) (mem_image_of_mem _ hy)
  have hsrc : B ⊆ ((e i).trans (Φ i).symm).source := by
    intro y hy
    exact ⟨(hmap i).1.ge (hdom (hy.trans (ENNReal.ofReal_le_ofReal hAr.le))),(hY y hy).1⟩
  refine ⟨l i,spatialScalarComparisonChart_of_common_closed_map gD (G i) (g₀ (l i))
    (e i) (Φ i) x r B rfl (hcompact _ _) hsrc (fun y hy => (hc y hy).2.2) ?_ ?_⟩
  · intro y hy v
    exact hrw.2.2.2 t hslab _ (subset_closure (hY y hy).2) v
  intro y hy
  have hclose := (hrw.2.1 t hslab _ (subset_closure (hY y hy).2)).2.1
  change |metricScalarAt (G i) ((Φ i) ((Φ i).symm (e i y))) - metricScalarAt (g₀ (l i))
    ((Φ i).symm (e i y))| < _ at hclose
  have hright : Φ i ((Φ i).symm (e i y)) = e i y := (Φ i).right_inv (hY y hy).1
  rw [hright] at hclose
  have hsy := hscalar y (hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr hAr))
  have hc' := (hc y hy).2.1
  change |metricScalarAt (G i) (e i y) - metricScalarAt gD y| < ε at hc'
  have he : ((r/4)⁻¹)^2 = 16*ε := by dsimp [ε]; field_simp; ring
  rw [he]
  change metricScalarAt gD y ≤ ε at hsy
  linarith [(abs_lt.mp hclose).1,(abs_lt.mp hc').2]
end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
