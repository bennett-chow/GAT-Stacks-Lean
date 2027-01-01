import RicciFlow.VolumeDichotomy.ClosedMovingBallTransportInclusion
import RicciFlow.VolumeDichotomy.ClosedMovingBallTransportStrips

/-! # Actual ordinary - ball - to - P - star inclusion from finite dyadic Ricci control

The remaining geometric producer is the uniform local Ricci bound on the
actual closed approximators. The temporal schedule, common - base contraction,
geometric - series bound and final membership in the actual P - star ball are
supplied here. One supplied kernel is used on its one original ambient slab.
-/
noncomputable section
open Set Bundle MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Transport
open scoped Manifold ContDiff Topology NNReal BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Finite local Ricci bounds at the dyadic physical scales imply inclusion of
all ordinary moving balls in a single genuine P - star ball. The comparison
radius coefficient is independent of q and of the number of strips. -/
theorem closedMovingBall_mem_kernelParabolicBall_of_dyadic_ricci
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b q α K₀ L t : ℝ} (hq : 1 ≤ q) (hα : 0 < α) (hK₀ : 0 ≤ K₀)
    (hL : 2 ≤ L)
    (hmargin : 8 * localWorldlineUniformConstant (Module.finrank ℝ E) α K₀ 1 + 1 < L)
    (hslab : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (kernel : KernelFunction M) (hkernel : IsEvolvingHeatKernel S.base.metric a b kernel)
    (ha : a ≤ -L ^ 2 * q) (hb : 0 ≤ b) (p x : M)
    (hRic : ∀ i : ℕ, (2 : ℝ) ^ i ≤ q →
      ∀ w ∈ Icc (closedMovingBallStripTime (i + 1)) (closedMovingBallStripTime i), ∀ y : M,
        riemannianEDistOf (S.base.metric (closedMovingBallStripTime i)) p y <
          ENNReal.ofReal (α * closedMovingBallStripRadius i) →
        Real.sqrt (normSq0S (S.base.metric w) y 2 (S.ricciAt w y)) ≤
          K₀ / (closedMovingBallStripRadius i) ^ 2)
    (ht : t ∈ Icc (1 - q) 0)
    (hx : x ∈ riemannianBallOf (S.base.metric t) p (Real.sqrt q)) :
    let R : ℝ≥0 := ⟨L * Real.sqrt q, mul_nonneg (by linarith) (Real.sqrt_nonneg _)⟩
    (x, t) ∈ kernelParabolicBall hkernel (p, 0) R := by
  classical
  intro R
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hsq := Real.sq_sqrt hqpos.le
  have hR : (R : ℝ) ^ 2 = L ^ 2 * q := by
    change (L * Real.sqrt q) ^ 2 = _
    rw [mul_pow, hsq]
  let s := -(R : ℝ) ^ 2
  have hs : s = -L ^ 2 * q := by dsimp only [s]; rw [hR]; ring
  have has : a ≤ s := by rw [hs]; exact ha
  have hLsq : 2 ≤ L ^ 2 := by nlinarith
  obtain ⟨n, hn, htarget⟩ := closedMovingBall_exists_target_strip ht.2
  have hnq : (2 : ℝ) ^ n ≤ q := hn.trans (by linarith [ht.1])
  have hbounds (i : ℕ) : closedMovingBallChainTime n t i ∈ Icc s 0 := by
    rw [hs]
    by_cases hi : i ≤ n
    · have htime : closedMovingBallStripTime (i + 1) ≤ closedMovingBallStripTime i := by
        have hd := closedMovingBall_strip_duration i
        have hp := sq_nonneg (closedMovingBallStripRadius i)
        linarith
      simpa only [closedMovingBallChainTime, ite_eq_left hi] using
        closedMovingBall_strip_subset_common_base hnq hi hLsq ⟨htime, le_rfl⟩
    · simpa only [closedMovingBallChainTime, ite_eq_right hi] using
        closedMovingBall_strip_subset_common_base hnq le_rfl hLsq htarget
  have hts : s ≤ t := by
    simpa only [closedMovingBallChainTime_last] using (hbounds (n + 1)).1
  let τ : ℕ → Icc a b := fun i => ⟨closedMovingBallChainTime n t i,
    has.trans (hbounds i).1, (hbounds i).2.trans hb⟩
  have hτ i : s ≤ (τ i).1 := (hbounds i).1
  let l := fun i => closedMovingBallStripTime (i + 1)
  let u := closedMovingBallStripTime
  let r := closedMovingBallStripRadius
  have hlow i (hi : i < n + 1) : s ≤ l i := by
    have hm : l i ≤ u i := by
      have hd := closedMovingBall_strip_duration i
      have hp := sq_nonneg (r i)
      dsimp only [l, u, r] at hp ⊢
      linarith
    have hc := closedMovingBall_strip_subset_common_base hnq (Nat.le_of_lt_succ hi)
      hLsq (show l i ∈ Icc (l i) (u i) from ⟨le_rfl, hm⟩)
    simpa only [hs] using hc.1
  have hub i (_hi : i < n + 1) : u i ≤ b :=
    (closedMovingBall_strip_time_nonpos i).trans hb
  have hanchor i (hi : i < n + 1) : u i ∈ Icc (l i) (u i) := by
    have hd := closedMovingBall_strip_duration i
    have hp := sq_nonneg (r i)
    constructor
    · dsimp only [l, u, r] at hp ⊢
      linarith
    · exact le_rfl
  have hgap i (_hi : i < n + 1) : u i - l i ≤ 1 * (r i) ^ 2 := by
    simpa only [one_mul] using (closedMovingBall_strip_duration i).le
  have hends i (hi : i < n + 1) : (τ i).1 ∈ Icc (l i) (u i) ∧
      (τ (i + 1)).1 ∈ Icc (l i) (u i) :=
    closedMovingBall_chain_endpoints_in_strip htarget hi
  have hRic' i (hi : i < n + 1) := hRic i
    ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_of_lt_succ hi)).trans hnq)
  have hc := closedMovingBall_worldline_chain_of_local_ricci S hS hα hK₀
    (by norm_num : (0 : ℝ) < 1) hslab hreg hg kernel hkernel has p τ hτ l u u r (n + 1)
    (fun i _ => closedMovingBallStripRadius_pos i) hlow hub hanchor hgap hends hRic'
  have hC : 0 < localWorldlineUniformConstant (Module.finrank ℝ E) α K₀ 1 :=
    localWorldlineUniformConstant_pos _ hα (by norm_num)
  have hsum : (∑ i ∈ Finset.range (n + 1), r i) ≤ 4 * Real.sqrt q :=
    closedMovingBall_dyadic_radius_sum_le_sqrt n hnq
  have hcenter : conjugateKernelDistance S.base.metric kernel hkernel has
      (neg_nonpos.mpr (sq_nonneg (R : ℝ))) hb hts (ht.2.trans hb) p p ≤
      8 * localWorldlineUniformConstant (Module.finrank ℝ E) α K₀ 1 * Real.sqrt q := by
    have hm := mul_le_mul_of_nonneg_left hsum (by positivity :
      0 ≤ 2 * localWorldlineUniformConstant (Module.finrank ℝ E) α K₀ 1)
    simp only [τ, closedMovingBallChainTime_zero, closedMovingBallChainTime_last] at hc
    linarith only [hc, hm]
  have hdist : (riemannianEDistOf (S.base.metric t) p x).toReal < Real.sqrt q :=
    ENNReal.toReal_lt_of_lt_ofReal hx
  have hfinal : 8 * localWorldlineUniformConstant (Module.finrank ℝ E) α K₀ 1 *
      Real.sqrt q + Real.sqrt q < (R : ℝ) := by
    have hm := mul_lt_mul_of_pos_right hmargin (Real.sqrt_pos.mpr hqpos)
    change _ < L * Real.sqrt q
    nlinarith only [hm]
  exact closedMovingBall_mem_kernelParabolicBall_of_center_transport S hS R hreg hg
    kernel hkernel has hb ⟨hts, ht.2⟩ p x hcenter hdist hfinal

end RicciFlow.VolumeDichotomy
