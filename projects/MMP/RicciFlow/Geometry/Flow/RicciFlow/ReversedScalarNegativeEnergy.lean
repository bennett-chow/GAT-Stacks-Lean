/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ReversedScalarEvolution
import RicciFlow.Analysis.Sobolev.ScalarH1Lattice

/-! # Actual negative-part test and physical energy for reversed scalar flow -/
noncomputable section
open Bundle Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology InnerProductSpace NNReal ENNReal
namespace DifferentialGeometry.PDE.RicciFlow

private local instance {M : Type*} [TopologicalSpace M] : MeasurableSpace M := borel M
private local instance {M : Type*} [TopologicalSpace M] : BorelSpace M := ⟨rfl⟩

private lemma scalar_neg_l2
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (q : SmoothRiemannianMetric I M) (a : TensorH1Compl q 0 0) :
    scalarH1ToL2 q (scalarH1NegPart q a) = Lp.negPart (scalarH1ToL2 q a) :=
  Lp.ext ((scalarH1NegPart_scalar q a).trans (Filter.EventuallyEq.symm (Lp.coeFn_negPart_eq_max _)))

private lemma scalar_neg_memLp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (q : SmoothRiemannianMetric I M) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {U : Ω → TensorH1Compl q 0 0} (hU : MemLp U 2 μ) :
    MemLp (fun t => scalarH1NegPart q (U t)) 2 μ := by
  let : MeasurableSpace (TensorH1Compl q 0 0) := borel _
  let : BorelSpace (TensorH1Compl q 0 0) := ⟨rfl⟩
  have hm : Measurable (scalarH1NegPart q) := by
    apply ((scalarH1ToL2 q).continuous.measurableEmbedding
      (scalarH1ToL2_injective q)).measurable_comp_iff.mp
    have he : (scalarH1ToL2 q) ∘ (scalarH1NegPart q) =
        Lp.negPart ∘ (scalarH1ToL2 q) := funext (scalar_neg_l2 q)
    rw [he]
    exact (Lp.continuous_negPart.comp (scalarH1ToL2 q).continuous).measurable
  have hms : AEStronglyMeasurable (fun t => scalarH1NegPart q (U t)) μ :=
    (hm.comp_aemeasurable hU.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  exact hU.norm.mono' hms (ae_of_all _ fun t => (scalarH1Parts_norm_le q (U t)).2)

private lemma negative_product (a : ℝ) : a * max (-a) 0 = -(max (-a) 0 * max (-a) 0) := by
  rcases le_total 0 a with h | h
  · rw [max_eq_right (neg_nonpos.mpr h)]
    ring
  · rw [max_eq_left (neg_nonneg.mpr h)]
    ring

private lemma scalar_negative_mass_cross
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (t : K) (f : Lp ℝ 2 (riemannianVolumeMeasure I M q)) :
    scalarL2MetricFamilyMass q g hb t f (Lp.negPart f) =
      -scalarL2MetricFamilyMass q g hb t (Lp.negPart f) (Lp.negPart f) := by
  have hμ : riemannianVolumeMeasure I M (g t) ≪ riemannianVolumeMeasure I M q := by
    apply Measure.absolutelyContinuous_of_le_smul
    exact volumeMeasure_le q (g t) (zero_lt_one.trans_le (hb t t.property).1)
      (fun x v => ((hb t t.property).2 x (mem_univ x) v).2)
  rw [(scalarL2MetricFamilyMass_pair q g hb t f (Lp.negPart f)).2,
    (scalarL2MetricFamilyMass_pair q g hb t (Lp.negPart f) (Lp.negPart f)).2, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hμ.ae_eq (Lp.coeFn_negPart_eq_max f)] with x hx
  rw [hx]
  exact negative_product (f x)

private lemma scalar_mass_nonneg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (t : K) (f : Lp ℝ 2 (riemannianVolumeMeasure I M q)) :
    0 ≤ scalarL2MetricFamilyMass q g hb t f f := by
  rw [(scalarL2MetricFamilyMass_pair q g hb t f f).2]
  exact integral_nonneg (fun x => mul_self_nonneg (f x))

private lemma negative_zero {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (u : Lp ℝ 2 μ) (hu : ∀ᵐ x ∂μ, 0 ≤ u x) : Lp.negPart u = 0 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_negPart_eq_max u, hu, Lp.coeFn_zero ℝ 2 μ] with x hn hx hz
  rw [hn, hz]
  exact max_eq_right (neg_nonpos.mpr hx)

/-- Actual negative-part test, physical energy and original zero initial value. -/
theorem exists_native_reversed_scalar_negative_energy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T C KS : ℝ} (hT : 0 < T) (hKS : 0 ≤ KS)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (hb : ∀ t ∈ Icc (0 : ℝ) T,
      MetricUniformEquivalentOn (univ : Set M) (S.family.metric c)
        (S.family.metric (c - t)) C)
    (hSc : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : M,
      |metricScalarAt (S.family.metric (c - t)) x| ≤ KS)
    (u : Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c)))
    (hu : ∀ᵐ x ∂riemannianVolumeMeasure I M (S.family.metric c), 0 ≤ u x) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (c - t)
    let ν := timeMeasure T
    let pt := projIcc 0 T hT.le
    let m := scalarMetricFamilyMass q g hb
    let e := scalarMetricFamilyEnergy q g hb
    let j := scalarH1ToL2 q
    let J := scalarL2MetricFamilyMass q g hb
    ∃ U : timeL2 (TensorH1Compl q 0 0) T,
      ∃ p : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
        ∃ v : C(Icc (0 : ℝ) T, Lp ℝ 2 (riemannianVolumeMeasure I M q)),
          p.toFun =ᵐ[ν] (fun t => m (pt t) (U t)) ∧
          p.deriv =ᵐ[ν] (fun t => -e (pt t) (U t)) ∧
          p.initial = (innerSL ℝ u).comp j ∧
          (fun t => v (pt t)) =ᵐ[ν] (fun t => j (U t)) ∧
          (∀ t z, J t (v t) (j z) = p.toFun t z) ∧
          v ⟨0, le_rfl, hT.le⟩ = u ∧
          Integrable (fun t => e (pt t) (U t) (U t)) ν ∧
          (∀ t : Icc (0 : ℝ) T,
            J t (v t) (v t) + 2 * (∫ r in (0 : ℝ)..(t : ℝ), e (pt r) (U r) (U r)) ≤
              ‖u‖ ^ 2 * Real.exp (KS * (t : ℝ))) ∧
          ∃ N : timeL2 (TensorH1Compl q 0 0) T,
            N =ᵐ[ν] (fun t => scalarH1NegPart q (U t)) ∧ ‖N‖ ≤ ‖U‖ ∧
            (∀ᵐ t ∂ν, j (N t) = Lp.negPart (v (pt t))) ∧
            let EN := fun t : Icc (0 : ℝ) T => J t (Lp.negPart (v t)) (Lp.negPart (v t))
            Continuous EN ∧ EN ⟨0, le_rfl, hT.le⟩ = 0 ∧ (∀ t, 0 ≤ EN t) ∧
            (fun t => EN (pt t)) =ᵐ[ν] (fun t => m (pt t) (N t) (N t)) ∧
            (∀ᵐ t ∂ν, m (pt t) (U t) (N t) = -m (pt t) (N t) (N t)) := by
  intro q g ν pt m e j J
  obtain ⟨P, Q, _A, _hA, hw⟩ := exists_native_reversed_scalar_evolution S hS hT hKS hreg hb hSc
  obtain ⟨_hQ, p, hp, hd, hp0, hva, hvp, hv0, hId, hbound⟩ := hw u
  let U := Q u
  let v := P u
  have hNmem := scalar_neg_memLp q (Lp.memLp U)
  let N : timeL2 (TensorH1Compl q 0 0) T := hNmem.toLp (fun t => scalarH1NegPart q (U t))
  have hN : N =ᵐ[ν] (fun t => scalarH1NegPart q (U t)) := MemLp.coeFn_toLp _
  have hNnorm : ‖N‖ ≤ ‖U‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hN] with t ht
    rw [ht]
    exact (scalarH1Parts_norm_le q (U t)).2
  have hNj : ∀ᵐ t ∂ν, j (N t) = Lp.negPart (v (pt t)) := by
    filter_upwards [hN, hva] with t hn hv
    rw [hn, scalar_neg_l2, hv]
  obtain ⟨_R, _hRval, hsame, _hRc, _hFTC, _hderiv, L, hL, _hbd, hLip⟩ :=
    reversed_scalarL2_mass_variation S hS hT hKS hreg hb hSc
  have hJ : Continuous J := by
    have hl : LipschitzWith ⟨L, zero_le_one.trans hL⟩ J := by
      apply LipschitzWith.of_dist_le_mul
      intro s t
      simpa only [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs,
        NNReal.coe_mk] using! hLip t s
    exact hl.continuous
  let EN := fun t : Icc (0 : ℝ) T => J t (Lp.negPart (v t)) (Lp.negPart (v t))
  have hc : Continuous EN :=
    (hJ.clm_apply (Lp.continuous_negPart.comp v.continuous)).clm_apply
      (Lp.continuous_negPart.comp v.continuous)
  have hE0 : EN ⟨0, le_rfl, hT.le⟩ = 0 := by
    dsimp only [EN]
    rw [hv0, negative_zero u hu, map_zero]
  have hEa : (fun t => EN (pt t)) =ᵐ[ν] (fun t => m (pt t) (N t) (N t)) := by
    filter_upwards [hNj] with t ht
    dsimp only [EN]
    rw [← ht, hsame]
  have hcross : ∀ᵐ t ∂ν, m (pt t) (U t) (N t) = -m (pt t) (N t) (N t) := by
    filter_upwards [hN] with t ht
    rw [← hsame, ← hsame, ht, scalar_neg_l2]
    exact scalar_negative_mass_cross q g hb (pt t) (j (U t))
  exact ⟨U, p, v, hp, hd, hp0, hva, hvp, hv0, hId, hbound, N, hN, hNnorm, hNj,
    hc, hE0, fun t => scalar_mass_nonneg q g hb t (Lp.negPart (v t)), hEa, hcross⟩

end DifferentialGeometry.PDE.RicciFlow
