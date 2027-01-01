/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeScalarMassPairing
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardDissipation

/-! # One-sided scalar curvature control of physical heat energy -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The common signed balance with one-sided growth constant B.
Clocks are elapsed times in the respective directions. -/
def nativeSquareBound (T B : ℝ) (Y G R : ℝ → ℝ) : Prop :=
  ContinuousOn Y (Icc 0 T) ∧ Integrable G (timeMeasure T) ∧ Integrable R (timeMeasure T) ∧
    (∀ t, 0 ≤ Y t ∧ 0 ≤ G t ∧ -B * Y t ≤ R t) ∧
    (∀ a ∈ Icc (0 : ℝ) T, ∀ b ∈ Icc (0 : ℝ) T,
      Y b - Y a = ∫ r in a..b, -2 * G r - R r) ∧
    ∀ t ∈ Icc (0 : ℝ) T, Y t + 2 * (∫ r in (0 : ℝ)..t, G r) ≤ Y 0 * Real.exp (B * t)

/-- Actual endpoint integrals and the minimal spatial gradient on one clock.
The spatial H¹ witness is transported at that very time. -/
def nativeMovingSquare (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {T C : ℝ} (hT : 0 < T)
    (hb : ∀ t ∈ Icc (0 : ℝ) T, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (V : timeL2 (TensorH1Compl q 0 0) T)
    (u : Icc (0 : ℝ) T → Lp ℝ 2 (riemannianVolumeMeasure I M q)) (B : ℝ) : Prop :=
  let pt := projIcc 0 T hT.le
  let μ := fun t => riemannianVolumeMeasure I M (g (pt t))
  let e := scalarMetricFamilyEnergy q g hb
  let Y := fun t => ∫ x, u (pt t) x ^ 2 ∂μ t
  let G := fun t => e (pt t) (V t) (V t)
  let R := fun t => ∫ x, metricScalarAt (g (pt t)) x * u (pt t) x ^ 2 ∂μ t
  nativeSquareBound T B Y G R ∧
    (∀ t, Integrable (fun x => u (pt t) x ^ 2) (μ t) ∧
      Integrable (fun x => metricScalarAt (g (pt t)) x * u (pt t) x ^ 2) (μ t)) ∧
    ∀ᵐ t ∂timeMeasure T,
      let h := g (pt t)
      let a := scalarH1MetricEquiv q h (hb _ (pt t).property) (V t)
      let Z := scalarGlobalGradient h a
      (scalarH1ToL2 h a =ᵐ[μ t] u (pt t)) ∧
        Integrable (fun x => h.inner x (Z x) (Z x)) (μ t) ∧
        G t = ∫ x, h.inner x (Z x) (Z x) ∂μ t

/-- Signed reverse energy on the chosen family with any admissible lower bound. -/
def nativeReverseSquareContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (c T : ℝ) (hT : 0 < T), Icc (c - T) c ⊆ D.regular →
    ∀ (F : NativeSlabEvolution (c := c) S hT) (B : ℝ), 0 ≤ B →
      (∀ t ∈ Icc (c - T) c, ∀ x, -B ≤ metricScalarAt (S.family.metric t) x) →
      ∀ f : Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c)),
        F.scalarL2 f ⟨0, le_rfl, hT.le⟩ = f ∧
        nativeMovingSquare (S.family.metric c) (fun t => S.family.metric (c - t)) hT
          (fun r hr => F.metricBound (c - r) ⟨sub_le_sub_left hr.2 c, sub_le_self c hr.1⟩)
          (F.scalarH1 f) (F.scalarL2 f) B

private lemma signed_bound {T B : ℝ} (hT : 0 < T) (hb : 0 ≤ B) (Y G R Q : ℝ → ℝ)
    (hy : ContinuousOn Y (Icc 0 T)) (hg : Integrable G (timeMeasure T))
    (hq : Integrable Q (timeMeasure T))
    (he : Q =ᵐ[timeMeasure T] fun r => -2 * G r - R r)
    (hn : ∀ t, 0 ≤ Y t ∧ 0 ≤ G t ∧ -B * Y t ≤ R t)
    (hf : ∀ a ∈ Icc (0 : ℝ) T, ∀ b ∈ Icc (0 : ℝ) T, Y b - Y a = ∫ r in a..b, Q r) :
    nativeSquareBound T B Y G R := by
  have hr : Integrable R (timeMeasure T) := by
    apply ((hg.const_mul (-2 : ℝ)).sub hq).congr
    filter_upwards [he] with t ht
    exact sub_eq_iff_eq_add.mpr (by rw [ht]; ring)
  refine ⟨hy, hg, hr, hn, ?_, ?_⟩
  · intro a ha b hb'
    rw [hf a ha b hb']
    have hi := uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb')
    exact intervalIntegral.integral_congr_ae_restrict (ae_mono (Measure.restrict_mono hi le_rfl) he)
  apply energy_and_dissipation_le_exp hT hb Y G Q hy hg hq (ae_of_all _ fun t => (hn t).2.1)
    _ (hf 0 ⟨le_rfl, hT.le⟩)
  filter_upwards [he] with t ht
  rw [ht]
  linarith [(hn t).2.2]

variable {D : RealTimeInterval}

private lemma curvature_product (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T) (hreg : Icc (c - T) c ⊆ D.regular)
    (F : NativeSlabEvolution (c := c) S hT) (t : ℝ) (ht : t ∈ Icc (c - T) c)
    (u : Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c))) :
    Integrable (fun x => metricScalarAt (S.family.metric t) x * u x ^ 2)
      (riemannianVolumeMeasure I M (S.family.metric t)) := by
  have hm (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) : c - r ∈ Icc (c - T) c :=
    ⟨sub_le_sub_left hr.2 c, sub_le_self c hr.1⟩
  obtain ⟨_, h, _⟩ := reversed_scalarL2_mass_variation S hS hT
    (zero_le_one.trans F.curvatureConstant_ge_one) (fun r hr => hreg (hm r hr))
    (fun r hr => F.metricBound _ (hm r hr)) (fun r hr => F.scalarBound _ (hm r hr))
  have hr : c - t ∈ Icc (0 : ℝ) T := ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
  simpa only [sub_sub_cancel, sq] using (h ⟨c - t, hr⟩ u u).1

private lemma moving_square (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T) (hreg : Icc (c - T) c ⊆ D.regular)
    (F : NativeSlabEvolution (c := c) S hT) {B : ℝ} (hB : 0 ≤ B)
    (hl : ∀ t ∈ Icc (c - T) c, ∀ x, -B ≤ metricScalarAt (S.family.metric t) x)
    (τ : ℝ → ℝ) (ht : MapsTo τ (Icc (0 : ℝ) T) (Icc (c - T) c))
    (V : timeL2 (TensorH1Compl (S.family.metric c) 0 0) T)
    (u : Icc (0 : ℝ) T → Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c)))
    (Q : ℝ → ℝ) :
    let q := S.family.metric c
    let g := fun t => S.family.metric (τ t)
    let hb := fun t (h : t ∈ Icc (0 : ℝ) T) => F.metricBound _ (ht h)
    let pt := projIcc 0 T hT.le
    let μ := fun t => riemannianVolumeMeasure I M (g (pt t))
    let e := scalarMetricFamilyEnergy q g hb
    let Y := fun t => ∫ x, u (pt t) x ^ 2 ∂μ t
    let G := fun t => e (pt t) (V t) (V t)
    let R := fun t => ∫ x, metricScalarAt (g (pt t)) x * u (pt t) x ^ 2 ∂μ t
    (fun t => u (pt t)) =ᵐ[timeMeasure T] (fun t => scalarH1ToL2 q (V t)) →
    ContinuousOn Y (Icc 0 T) → Integrable G (timeMeasure T) → Integrable Q (timeMeasure T) →
    Q =ᵐ[timeMeasure T] (fun r => -2 * G r - R r) →
    (∀ a ∈ Icc (0 : ℝ) T, ∀ b ∈ Icc (0 : ℝ) T, Y b - Y a = ∫ r in a..b, Q r) →
    nativeMovingSquare q g hT hb V u B := by
  intro q g hb pt μ e Y G R hv hy hg hq he hf
  have hi (t : ℝ) : Integrable (fun x => u (pt t) x ^ 2) (μ t) := by
    simpa only [sq] using (scalarL2MetricFamilyMass_pair q g hb (pt t) (u (pt t)) (u (pt t))).1
  have hr (t : ℝ) : Integrable (fun x => metricScalarAt (g (pt t)) x * u (pt t) x ^ 2)
      (μ t) := curvature_product S hS hT hreg F _ (ht (pt t).property) _
  refine ⟨signed_bound hT hB Y G R Q hy hg hq he ?_ hf, fun t => ⟨hi t, hr t⟩, ?_⟩
  · intro t
    refine ⟨integral_nonneg (fun _ => sq_nonneg _),
      (scalarMetricFamilyForms_norm q g hb (pt t) (V t)).2.1, ?_⟩
    unfold Y R
    rw [← integral_const_mul]
    exact integral_mono ((hi t).const_mul _) (hr t) fun x =>
      mul_le_mul_of_nonneg_right (hl _ (ht (pt t).property) x) (sq_nonneg _)
  filter_upwards [hv] with t ht'
  let a := scalarH1MetricEquiv q (g (pt t)) (hb _ (pt t).property) (V t)
  refine ⟨?_, scalarMinimalEnergy_eq_integral_globalGradient (g (pt t)) a a⟩
  rw [ht']
  exact (scalarH1MetricEquiv_ae q (g (pt t)) (hb _ (pt t).property) (V t)).2

open private native_scalar_initial from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCoherentRowFamily in
open private native_energy_integrable from
  RicciFlow.Geometry.Flow.RicciFlow.ReversedScalarContinuousEnergy in
/-- Take the diagonal of the signed pairing for the selected path.
No comparison with a separate smooth conjugate solution is needed. -/
theorem native_reverse_square (S : SolutionOn (I := I) (M := M) D) :
    nativeReverseSquareContract S := by
  intro hS c T hT hreg F B hB hl f
  let q := S.family.metric c
  let g := fun t => S.family.metric (c - t)
  have ht : MapsTo (fun t => c - t) (Icc (0 : ℝ) T) (Icc (c - T) c) :=
    fun _ h => ⟨sub_le_sub_left h.2 c, sub_le_self c h.1⟩
  let hb := fun t (h : t ∈ Icc (0 : ℝ) T) => F.metricBound _ (ht h)
  let pt := projIcc 0 T hT.le
  let μ := fun t => riemannianVolumeMeasure I M (g (pt t))
  let V := F.scalarH1 f
  let j := scalarH1ToL2 q
  let e := scalarMetricFamilyEnergy q g hb
  let G := fun t => e (pt t) (V t) (V t)
  let Q := fun t => -G t - G t -
    ∫ x, metricScalarAt (g (pt t)) x * (j (V t) x * j (V t) x) ∂μ t
  obtain ⟨_, hq, _, hy, _, _, hf, _⟩ := native_scalar_mass_pairing S hS hT hreg F f f
  obtain ⟨_, _, _, _, hv, _⟩ := F.scalarWeak f
  have hg := (native_energy_integrable S hS hT (fun _ hr => hreg (ht hr)) hb V).1
  refine ⟨native_scalar_initial S hT F f, moving_square S hS hT hreg F hB hl (fun t => c - t)
    ht V (F.scalarL2 f) Q hv ?_ hg hq ?_ ?_⟩
  · simpa only [sq] using hy
  · filter_upwards [hv] with t he
    rw [he]
    simp only [Q, G, V, j, g, e, pt, μ, sq]
    ring
  simpa only [sq] using hf

end DifferentialGeometry.PDE.RicciFlow
end
