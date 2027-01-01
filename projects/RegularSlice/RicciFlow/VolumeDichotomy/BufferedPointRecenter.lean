/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.PhysicalBufferRows
import RicciFlow.VolumeDichotomy.RegularChartRecenter

/-! # Recentering positive-mass compact sets on the chosen physical diagonal -/
noncomputable section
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

/-- A physical kernel row is stochastic at every time in its actual slab. -/
theorem scalarPhysicalMeasure_probability (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (n i : ℕ) (p : M) {q h t : ℝ} (hq : 0 < q) (hs : h ≤ q / 2)
    (ht : t ∈ Icc (-((n : ℝ) + 1)) h) :
    IsProbabilityMeasure (W.scalarPhysicalMeasure n i p hq hs t) := by
  let : CompactSpace N := ⟨W.source.closed⟩
  let V := scalarDiagonalTail W.source n q
  have hK := V.scalarDiagonalKernel_spec i hq hs t ht h ⟨ht.1.trans ht.2,le_rfl⟩ ht.2
  exact hK.isProbabilityMeasure_conjugate
    le_rfl ht.2 le_rfl _

/-- Every retained chart point lifts through the original comparison map and
has asymptotic potential ratio one. Both conclusions use the very same
physical rows as the eventual closed limit, including further subsequences. -/
theorem recenter_on_buffered_diagonal
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o) (μ : M → ℝ → Measure M)
    {h t m : ℝ} (hh : 0 < h) (ht : t < h) (hm : 0 < m) (q : ℕ → ℝ)
    (hq : ∀ n, m ≤ q n) (hs : ∀ n, h ≤ q n / 2) (p : ℕ → M)
    (hf : Tendsto (fun n => f (p n)) atTop atTop) (K U : ℕ → Set M)
    (hKU : ModelBufferDomains hn (h := h) q (fun n => hm.trans_le (hq n)) p K U)
    (j : ℕ → ℕ) (hret : ∀ᶠ n in atTop,
      W.retainsScalarBuffer μ n (j n) (p n) (hm.trans_le (hq n)) (hs n) (K n) (U n))
    (hmom : ∃ V : ℝ, ∀ᶠ n in atTop,
      let u := localSignCenteredPotential hn (q n) (f (p n)) t
      let ν := transportedPoleMeasure hn μ (q n) h (p n) t
      Integrable (fun x => (u x) ^ 2) ν ∧ (∫ x, (u x) ^ 2 ∂ν) ≤ V)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (z : ℕ → N) (C : ℕ → Set N)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hC : ∀ᶠ i in atTop, let n := k i
      let ν := W.scalarPhysicalMeasure n (j n) (p n) (hm.trans_le (hq n)) (hs n) t
      let G := W.scalarPhysicalMetric n (j n) (hm.trans_le (hq n)) t
      MeasurableSet (C i) ∧ a ≤ ν.real (C i) ∧
        ∀ y ∈ C i, riemannianEDistOf G y (z i) ≤ ENNReal.ofReal R) :
    let Φ := fun i => W.scalarPhysicalMap (k i) (j (k i)) (q (k i))
    (∀ᶠ i in atTop, z i ∈ (Φ i).target ∧ (Φ i).symm (z i) ∈ U (k i)) ∧
      Tendsto (fun i => scalarCanonicalPotential hn (t / q (k i)) ((Φ i).symm (z i)) / f (p (k i)))
        atTop (𝓝 1) := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [W.source.dimension]; norm_num⟩
  let pos := fun n => hm.trans_le (hq n)
  let Φ := fun i => W.scalarPhysicalMap (k i) (j (k i)) (q (k i))
  let G := fun i => W.scalarPhysicalMetric (k i) (j (k i)) (pos (k i)) t
  let ν := fun i => W.scalarPhysicalMeasure (k i) (j (k i)) (p (k i)) (pos (k i)) (hs (k i)) t
  let ν' := fun i => if t ∈ bufferWindow h (k i) then ν i else (0 : Measure N)
  let (i : ℕ) : IsFiniteMeasure (ν' i) := by
    dsimp only [ν']
    split_ifs with hi
    · let := W.scalarPhysicalMeasure_probability (k i) (j (k i)) (p (k i)) (pos (k i))
        (hs (k i)) (Ioo_subset_Icc_self ((bufferWindow_endpoints hh _).2 hi))
      exact inferInstanceAs (IsFiniteMeasure (ν i))
    · infer_instance
  have hwin := hk.eventually (eventually_mem_bufferWindow ht)
  have hret' := hk.eventually hret
  have hlarge := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hk
  have hrad : ∀ᶠ i in atTop, R ≤ (k i:ℝ)+1 := (hlarge.eventually_ge_atTop R).mono
    fun i hi => by change R ≤ (k i : ℝ) at hi; linarith
  obtain ⟨V,hV⟩ := hmom
  apply regular_chart_inverse_potential_ratio hn (q ∘ k) (fun i => f (p (k i))) (fun _ => t)
    hm (fun i => hq (k i)) (fun i => ht.trans ((hs _).trans_lt (half_lt_self (pos _))))
    (L := |t|) (Eventually.of_forall fun _ => le_rfl) (hf.comp hk)
    G Φ ν' C (K ∘ k) (U ∘ k) z ha hR (V := 1+V)
  · filter_upwards [hwin,hret',hrad,hC] with i hi hr hhR hc
    obtain ⟨_,_,_,hku,_,hd⟩ := hKU (k i)
    exact ⟨hku,subset_closure.trans hr.1,fun x hx y hy =>
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hhR (by norm_num : (0:ℝ) ≤ 3))).trans_lt
        (hd t hi x hx y hy),(hr.2 t hi).1,hc.2.2⟩
  · have hlarge' := hlarge.eventually_ge_atTop (4/a)
    filter_upwards [hwin,hret',hC,hlarge'] with i hi hr hc hbig
    have hb : 2*(1/((k i:ℝ)+2)) ≤ a/2 := by
      change 4/a ≤ (k i : ℝ) at hbig
      have hx := (div_le_iff₀ ha).mp hbig
      have hd : 0 < (k i:ℝ)+2 := by positivity
      rw [mul_one_div,div_le_iff₀ hd]
      nlinarith
    simp only [ν',ite_eq_left hi]
    exact ⟨hc.1,(hr.2 t hi).2.1,hc.2.1,(hr.2 t hi).2.2.1.le.trans hb⟩
  · filter_upwards [hwin,hret',hk.eventually hV] with i hi hr hv
    simp only [ν',ite_eq_left hi]
    obtain ⟨hint,hmass⟩ := (hr.2 t hi).2.2.2
    exact ⟨hint,hmass.trans (add_le_add_right
      ((setIntegral_le_integral hv.1 (Eventually.of_forall (fun x => sq_nonneg _))).trans hv.2) 1)⟩

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
