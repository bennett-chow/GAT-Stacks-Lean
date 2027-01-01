/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Entropy.InitialCutoffEstimate
import RicciFlow.Analysis.Parabolic.WeakPolePairing
import RicciFlow.Analysis.Parabolic.WeakNegativePairing

/-! # One-cutoff entropy assembly from explicit actual-density regularity -/
set_option autoImplicit false
noncomputable section
open Filter Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology
namespace RicciFlow.Pseudolocality.Entropy
open RicciFlow.Analysis.Entropy RicciFlow.Analysis.Sobolev RicciFlow.Analysis.Parabolic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Analytic assembly of the original upper estimate, with explicit regularity
of the actual canonical density. Deriving that regularity from the source
metric/kernel interfaces is a separate obligation. All conclusions use the
same cutoff, actual metric, canonical Perelman density and square-root test. -/
theorem one_cutoff_entropy_upper_of_density_regularity
    {D : RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M}
    (hg : MetricFamilySmoothOn D g) {T s c β G : ℝ} (hT : 0 < T) (hs : s ∈ Ioo 0 T)
    (hG : 0 ≤ G) (hcarrier : Icc 0 T ⊆ D.carrier) (hregular : Ioo 0 T ⊆ D.regular)
    {h u : ℝ → M → ℝ} (p : M)
    (hh : ContinuousOn (Function.uncurry h) (Icc 0 T ×ˢ univ))
    (hus : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ico 0 T ×ˢ univ))
    (hu0 : ∀ t ∈ Ico 0 T, ∀ x, 0 < u t x)
    (hui : ∀ t ∈ Ico 0 T, Integrable (u t)
      (riemannianVolumeMeasure (I := I) (M := M) (g t)))
    (hum : ∀ t ∈ Ico 0 T, (∫ x, u t x
      ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) ≤ 1)
    (hvs : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => slicePerelmanV (g q.1) (u q.1) (T - q.1) q.2) (Ico 0 T ×ˢ univ))
    (hv0 : ∀ t ∈ Ico 0 T, ∀ x, slicePerelmanV (g t) (u t) (T - t) x ≤ 0)
    (hrange : ∀ t ∈ Icc 0 T, ∀ x, h t x ∈ Icc (0 : ℝ) 1)
    {K : Set M} (hK : IsCompact K) (hz : ∀ t ∈ Icc 0 T, ∀ x ∉ K, h t x = 0)
    (hweak : ∀ ζ : ℝ → M → ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry ζ) →
      HasCompactSupport (Function.uncurry ζ) →
      tsupport (Function.uncurry ζ) ⊆ Ioo 0 T ×ˢ univ →
      (∀ t x, 0 ≤ ζ t x) →
      (∫ t, ∫ x, h t x * (heatAdjoint g ζ t x - c * ζ t x)
        ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) ≤ 0)
    (huadj : ∀ t ∈ Ioo 0 T, ∀ x, heatAdjoint g u t x = 0)
    (hvadj : ∀ t ∈ Ioo 0 T, ∀ x,
      heatAdjoint g (fun r => slicePerelmanV (g r) (u r) (T - r)) t x ≤ 0)
    (hpole : ∀ φ : M → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun t => ∫ x, u t x * φ x
        ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) (𝓝[Ico 0 T] T) (𝓝 (φ p)))
    (hpoleOne : h T p = 1)
    (hη : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      ((fun x => Real.sqrt (h 0 x)) ∘ (extChartAt I α).symm))
    (hgrad : ∀ᵐ x ∂riemannianVolumeMeasure (I := I) (M := M) (g 0),
      4 * (g 0).inner x (gradientFun (g 0) (fun y => Real.sqrt (h 0 y)) x)
        (gradientFun (g 0) (fun y => Real.sqrt (h 0 y)) x) ≤ G)
    {A : Set M} (hA : MeasurableSet A) (hAone : ∀ x ∈ A, h s x = 1)
    (hgap : (∫ x in A, slicePerelmanV (g s) (u s) (T - s) x
      ∂riemannianVolumeMeasure (I := I) (M := M) (g s)) ≤ -β) :
    let μ := riemannianVolumeMeasure (I := I) (M := M) (g 0)
    let ψ := fun x => Real.sqrt (u 0 x) * Real.sqrt (h 0 x)
    (∀ α : M, LocallyLipschitzOn (extChartAt I α).target (ψ ∘ (extChartAt I α).symm)) ∧
    HasCompactSupport ψ ∧ tsupport ψ ⊆ tsupport (h 0) ∧
    Real.exp (-c * T) ≤ (∫ x, ψ x ^ 2 ∂μ) ∧ (∫ x, ψ x ^ 2 ∂μ) ≤ 1 ∧
    localW (g 0) ψ T ≤ -β * Real.exp (-c * s) + T * G + 1 - Real.exp (-c * T) := by
  let μ := fun t => riemannianVolumeMeasure (I := I) (M := M) (g t)
  let η := fun x => Real.sqrt (h 0 x)
  let ψ := fun x => Real.sqrt (u 0 x) * η x
  let v := fun t => slicePerelmanV (g t) (u t) (T - t)
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hzero' : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have huSmooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u 0) :=
    hus.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
      (fun x => ⟨hzero', mem_univ x⟩)
  have hcompact : HasCompactSupport (h 0) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (fun x hx => by by_contra hn; exact hx (hz 0 hzero x hn)) hK.isClosed)
  have hηc : HasCompactSupport η := hcompact.comp_left (g := Real.sqrt) Real.sqrt_zero
  have hηs : tsupport η ⊆ tsupport (h 0) := tsupport_comp_subset Real.sqrt_zero (h 0)
  have hηrange (x : M) : η x ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hrange 0 hzero x).2⟩
  obtain ⟨hψ, hψc, hψs, hψsq⟩ := positive_density_test_properties huSmooth (hu0 0 hzero') hη hηc
  have hmassUpper := (positive_density_test_mass (g 0) huSmooth (hu0 0 hzero') (hui 0 hzero')
    hη hηc hηrange).2.2.trans (hum 0 hzero')
  have hmassEq : (∫ x, ψ x ^ 2 ∂μ 0) = ∫ x, h 0 x * u 0 x ∂μ 0 := by
    apply integral_congr_ae
    filter_upwards [] with x
    rw [hψsq x, Real.sq_sqrt (hrange 0 hzero x).1, mul_comm]
  have hret := (integral_mul_ge_exp_of_weak_heat_subsolution_pole hg hT hcarrier hregular p hh
    hus.continuousOn (hus.mono (Set.prod_mono Ioo_subset_Ico_self Subset.rfl)) hrange
    (fun t ht x => (hu0 t ht x).le) hui hum hK hz hweak
    (fun t ht x => by rw [huadj t ht x]) hpole).2
  rw [hpoleOne, mul_one, sub_zero] at hret
  have hi : Icc 0 s ⊆ Icc 0 T := Icc_subset_Icc_right hs.2.le
  have hj : Ioo 0 s ⊆ Ioo 0 T := Ioo_subset_Ioo_right hs.2.le
  have hic : Icc 0 s ⊆ Ico 0 T := fun t ht => ⟨ht.1, ht.2.trans_lt hs.2⟩
  have hneg := integral_mul_le_neg_exp_of_weak_heat_subsolution (v := v) hg hs.1
    (hi.trans hcarrier) (hj.trans hregular)
    (hh.mono (Set.prod_mono hi Subset.rfl))
    (hvs.continuousOn.mono (Set.prod_mono hic Subset.rfl))
    (hvs.mono (Set.prod_mono (Ioo_subset_Icc_self.trans hic) Subset.rfl))
    (fun t ht x => (hrange t (hi ht) x).1) (fun t ht => hv0 t (hic ht))
    hK (fun t ht => hz t (hi ht))
    (fun ζ hs hc hsupport hn => hweak ζ hs hc
      (hsupport.trans (Set.prod_mono hj Subset.rfl)) hn)
    (fun t ht => hvadj t (hj ht)) hA hAone hgap
  simp only [sub_zero] at hneg
  have hupper := localW_sqrt_density_mul_cutoff_le (g 0) huSmooth (hu0 0 hzero')
    (hui 0 hzero') (hum 0 hzero') hη hηc hηrange hT hG hgrad
  have hpairEq : (∫ x, slicePerelmanV (g 0) (u 0) T x * η x ^ 2 ∂μ 0) =
      ∫ x, h 0 x * v 0 x ∂μ 0 := by
    apply integral_congr_ae
    filter_upwards [] with x
    dsimp only [η, v]
    rw [Real.sq_sqrt (hrange 0 hzero x).1, sub_zero, mul_comm]
  refine ⟨hψ, hψc, hψs.trans hηs, ?_, hmassUpper, ?_⟩
  · rwa [hmassEq]
  · dsimp only at hupper
    rw [hpairEq] at hupper
    have hmassLower : Real.exp (-c * T) ≤ ∫ x, ψ x ^ 2 ∂μ 0 := by rwa [hmassEq]
    dsimp only [μ, ψ, η, v] at hupper hmassLower hneg
    simp only [sub_zero] at hupper hneg
    linarith only [hupper, hneg, hmassLower]

end RicciFlow.Pseudolocality.Entropy
