/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.BufferedPointRecenter
import RicciFlow.VolumeDichotomy.RegularChartRecenter

/-! # An entire bounded set of closed representatives lifts into the physical comparison domain -/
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


/-- A bounded closed-flow set near a positive-mass core lifts as a whole.
The retained kernel error tends to zero and the physical distance buffer
tends to infinity on the same original outer subsequence. -/
theorem eventually_lifts_bounded_set
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o) (μ : M → ℝ → Measure M)
    {h t : ℝ} (hh : 0 < h) (ht : t < h) (q : ℕ → ℝ)
    (hq : ∀ n, 0 < q n) (hs : ∀ n, h ≤ q n / 2) (p : ℕ → M) (K U : ℕ → Set M)
    (hKU : ModelBufferDomains hn (h := h) q hq p K U)
    (j : ℕ → ℕ) (hret : ∀ᶠ n in atTop,
      W.retainsScalarBuffer μ n (j n) (p n) (hq n) (hs n) (K n) (U n))
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (C Y : ℕ → Set N)
    {a R : ℝ} (ha : 0 < a) (hR : 0 < R)
    (hmass : ∀ᶠ i in atTop, a ≤ (W.scalarPhysicalMeasure (k i) (j (k i))
      (p (k i)) (hq (k i)) (hs (k i)) t).real (C i))
    (hdist : ∀ᶠ i in atTop, ∀ z ∈ C i, ∀ y ∈ Y i,
      riemannianEDistOf (W.scalarPhysicalMetric (k i) (j (k i)) (hq (k i)) t) z y ≤
        ENNReal.ofReal R) :
    ∀ᶠ i in atTop, let Φ := W.scalarPhysicalMap (k i) (j (k i)) (q (k i))
      ∀ y ∈ Y i, y ∈ Φ.target ∧ Φ.symm y ∈ U (k i) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [W.source.dimension]; norm_num⟩
  have hcast := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hk
  have hwin := hk.eventually (eventually_mem_bufferWindow ht)
  filter_upwards [hwin,hk.eventually hret,hmass,hdist,hcast.eventually_ge_atTop (max R (2/a))]
    with i hi hr hmass' hdist' hbig
  let n := k i
  let Φ := W.scalarPhysicalMap n (j n) (q n)
  let G := W.scalarPhysicalMetric n (j n) (hq n) t
  let g₀ := localSignScaledMetric hn (q n) (hq n) t
  let ν := W.scalarPhysicalMeasure n (j n) (p n) (hq n) (hs n) t
  let : IsProbabilityMeasure ν := W.scalarPhysicalMeasure_probability n (j n) (p n) (hq n)
    (hs n) (Ioo_subset_Icc_self ((bufferWindow_endpoints hh n).2 hi))
  change max R (2/a) ≤ (n : ℝ) at hbig
  have hrad : R ≤ (n:ℝ)+1 := by linarith [(le_max_left ..).trans hbig]
  have hmax : 2/a ≤ (n:ℝ) := (le_max_right ..).trans hbig
  have hden : 0 < (n:ℝ)+2 := by positivity
  have hsmall : 2*(1/((n:ℝ)+2)) < a := by
    rw [mul_one_div,div_lt_iff₀ hden]
    nlinarith [(div_le_iff₀ ha).mp hmax]
  have hcore : ∃ z ∈ C i, z ∈ (Φ : M → N) '' K n := by
    by_contra! he
    have hc : C i ⊆ ((Φ : M → N) '' K n)ᶜ := fun y hy => he y hy
    have hm := measureReal_mono (μ := ν) hc
    exact (not_lt_of_ge (hmass'.trans hm)) ((hr.2 t hi).2.2.1.trans hsmall)
  obtain ⟨_,hz,x,hx,rfl⟩ := hcore
  obtain ⟨_,_,_,_,_,hbuf⟩ := hKU n
  have hsU : U n ⊆ Φ.source := subset_closure.trans hr.1
  have hbt (x) (hx : x ∈ K n) (y) (hy : y ∉ U n) :
      ENNReal.ofReal (3*R) < riemannianEDistOf g₀ x y :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hrad (by norm_num : (0:ℝ)≤3))).trans_lt
      (hbuf t hi x hx y hy)
  have hcap := approximation_ball_captured_by_kernel_buffer g₀ G Φ
    (scalarBlowupMetric_complete hn (hq n) (ht.trans ((hs n).trans_lt (half_lt_self (hq n)))))
    hR hsU hbt (hr.2 t hi).1 hx
  change ∀ y ∈ Y i, y ∈ Φ.target ∧ Φ.symm y ∈ U n
  intro y hy
  obtain ⟨x',hx',rfl⟩ := hcap (hdist' _ hz y hy)
  have heq : Φ.symm (Φ x') = x' := Φ.left_inv (hsU hx')
  exact ⟨Φ.map_source (hsU hx'),heq.symm ▸ hx'⟩

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
