/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.MovingExcessTimeSecant
import RicciFlow.Analysis.Sobolev.ScalarFiniteL2Source
import RicciFlow.Analysis.MeasureTheory.IntegrableEnergyTransport

/-! # Energy transport for the same native H1 excess tests -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Forms
open DifferentialGeometry.Geometry.Riemannian.Forms.Minimal DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
private lemma quadratic_profile_integrable {X : Type*} [NormedAddCommGroup X]
    {lo hi : ℝ} (hlt : lo < hi) (F : Icc lo hi × X → ℝ) (hc : Continuous F)
    {B : ℝ} (hb : ∀ t x, ‖F (t, x)‖ ≤ B * ‖x‖ ^ 2)
    (u : Lp X 2 (volume : Measure ℝ)) :
    Integrable (fun t => F (projIcc lo hi hlt.le t, u t)) volume := by
  have hm := hc.comp_aestronglyMeasurable
    ((continuous_projIcc (h := hlt.le)).aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable u))
  have hi : Integrable (fun t => B * ‖u t‖ ^ 2) volume :=
    ((Lp.memLp u).integrable_norm_pow (by norm_num)).const_mul B
  exact hi.mono' hm (Eventually.of_forall (fun t => hb _ _))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩


private lemma scalar_mass_h1 (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (t : K) (a b : TensorH1Compl q 0 0) :
    scalarL2MetricFamilyMass q g hb t (scalarH1ToL2 q a) (scalarH1ToL2 q b) =
      scalarMetricFamilyMass q g hb t a b := by
  rw [(scalarL2MetricFamilyMass_pair q g hb t _ _).2]
  change _ = ⟪scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) a),
    scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) b)⟫_ℝ
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(scalarH1MetricEquiv_ae q (g t) (hb t t.property) a).2,
    (scalarH1MetricEquiv_ae q (g t) (hb t t.property) b).2] with x ha hb
  simp only [Real.inner_apply, ha, hb]

private lemma scalar_pos_l2 (q : SmoothRiemannianMetric I M) (a : TensorH1Compl q 0 0) :
    scalarH1ToL2 q (scalarH1PosPart q a) = Lp.posPart (scalarH1ToL2 q a) :=
  Lp.ext ((scalarH1PosPart_scalar q a).trans (Lp.coeFn_posPart _).symm)

private lemma same_energy_continuous (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {D : RealTimeInterval} {K : Set ℝ} {C : ℝ}
    (hg : MetricFamilySmoothOn D g) (hKD : K ⊆ D.regular)
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (L : K × TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
    (hLc : Continuous (fun p => scalarH1ToL2 q (L p))) :
    Continuous (fun p : K × (TensorH1Compl q 1 0 × TensorH1Compl q 0 0) =>
      let b := scalarH1PosPart q (L (p.1, p.2.1) - p.2.2)
      scalarMetricFamilyMass q g hb p.1 b b) := by
  let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
  let β (p : K × X) := Lp.posPart (scalarH1ToL2 q (L (p.1, p.2.1)) -
    scalarH1ToL2 q p.2.2)
  have hfirst : Continuous (fun p : K × X => (p.1, p.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hsecond : Continuous (fun p : K × X => scalarH1ToL2 q p.2.2) :=
    (scalarH1ToL2 q).continuous.comp (continuous_snd.comp continuous_snd)
  have hβc : Continuous β := Lp.continuous_posPart.comp ((hLc.comp hfirst).sub hsecond)
  have hpack : Continuous (fun p : K × X => (p.1, (β p, β p))) :=
    continuous_fst.prodMk (hβc.prodMk hβc)
  have hh := (scalarL2MetricFamilyMass_continuous q g hb hg hKD).comp hpack
  apply hh.congr
  intro p
  dsimp only [Function.comp_def, β]
  rw [← map_sub, ← scalar_pos_l2, scalar_mass_h1]

private lemma same_energy_bound (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C A : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (L : K × TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
    (hB : ∀ t a k, ‖scalarH1PosPart q (L (t, a) - k)‖ ^ 2 ≤
      A * (‖a‖ ^ 2 + ‖k‖ ^ 2))
    (t : K) (x : TensorH1Compl q 1 0 × TensorH1Compl q 0 0) :
    let b := scalarH1PosPart q (L (t, x.1) - x.2)
    |scalarMetricFamilyMass q g hb t b b| ≤
      (Real.sqrt (C ^ Module.finrank ℝ E) * C * A * 2) * ‖x‖ ^ 2 := by
  intro b
  have hQ : 0 ≤ Real.sqrt (C ^ Module.finrank ℝ E) * C :=
    mul_nonneg (Real.sqrt_nonneg _) hC
  have hx : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
    have h₁ : ‖x.1‖ ^ 2 ≤ ‖x‖ ^ 2 := by gcongr; exact norm_fst_le x
    have h₂ : ‖x.2‖ ^ 2 ≤ ‖x‖ ^ 2 := by gcongr; exact norm_snd_le x
    linarith only [h₁, h₂]
  calc
    _ ≤ Real.sqrt (C ^ Module.finrank ℝ E) * C * ‖b‖ * ‖b‖ :=
      (scalarMetricFamilyForms_bound q g hb t b b).1
    _ = (Real.sqrt (C ^ Module.finrank ℝ E) * C) * ‖b‖ ^ 2 := by ring
    _ ≤ (Real.sqrt (C ^ Module.finrank ℝ E) * C) *
        (A * (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2)) := mul_le_mul_of_nonneg_left (hB t x.1 x.2) hQ
    _ ≤ (Real.sqrt (C ^ Module.finrank ℝ E) * C) * (A * (2 * ‖x‖ ^ 2)) := by gcongr
    _ = _ := by ring

variable {D : RealTimeInterval}

private lemma same_energy_transport_data (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {lo hi C A : ℝ}
    (hlt : lo < hi) (hg : MetricFamilySmoothOn D g) (hKD : Icc lo hi ⊆ D.regular)
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (L : Icc lo hi × TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
    (hLc : Continuous (fun p => scalarH1ToL2 q (L p))) (hA : 0 ≤ A)
    (hbound : ∀ t a k, ‖scalarH1PosPart q (L (t, a) - k)‖ ^ 2 ≤
      A * (‖a‖ ^ 2 + ‖k‖ ^ 2)) :
    let K := Icc lo hi
    let X := TensorH1Compl q 1 0 × TensorH1Compl q 0 0
        let energy : K × X → ℝ := fun p =>
          let b := scalarH1PosPart q (L (p.1, p.2.1) - p.2.2)
          scalarMetricFamilyMass q g hb p.1 b b
        Continuous energy ∧ ∃ Bₑ : ℝ, 0 ≤ Bₑ ∧
          (∀ (t : K) (x : X), |energy (t, x)| ≤ Bₑ * ‖x‖ ^ 2) ∧
          ∀ u : Lp X 2 (volume : Measure ℝ),
            let e : ℝ → ℝ := fun t => energy (projIcc lo hi hlt.le t, u t)
            Integrable e volume ∧ ∀ (η : ℝ → ℝ), ContDiff ℝ 1 η → HasCompactSupport η →
              Integrable (fun t => deriv η t * e t) volume ∧
              (∀ h : ℝ, Integrable (fun t => η t * ((e (t + h) - e t) / h)) volume) ∧
              Tendsto (fun h : ℝ => ∫ t, η t * ((e (t + h) - e t) / h))
                (𝓝[≠] 0) (𝓝 (-(∫ t, deriv η t * e t))) := by
  intro K X F
  have hc : Continuous F := same_energy_continuous q g hg hKD hb L hLc
  have hC : 0 ≤ C := zero_le_one.trans (hb lo (left_mem_Icc.mpr hlt.le)).1
  let Bₑ := Real.sqrt (C ^ Module.finrank ℝ E) * C * A * 2
  have hBₑ : 0 ≤ Bₑ :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC) hA) (by norm_num)
  have hB (t : K) (x : X) : |F (t, x)| ≤ Bₑ * ‖x‖ ^ 2 :=
    same_energy_bound q g hC hA hb L hbound t x
  refine ⟨hc, Bₑ, hBₑ, hB, ?_⟩
  intro u e
  have hi : Integrable e volume := quadratic_profile_integrable hlt F hc
    (fun t x => by simpa only [Real.norm_eq_abs] using hB t x) u
  exact ⟨hi, fun η hη hηc => integrable_energy_time_transport e hi η hη hηc⟩

/-- The same constructed moving H1 tests have continuous energy and its weak time transport. -/
theorem exists_moving_vector_excess_energy_transport
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (q : SmoothRiemannianMetric I M) {lo hi C B KR KS : ℝ}
    (hlt : lo < hi) (hKD : Icc lo hi ⊆ D.regular)
    (hb : ∀ t ∈ Icc lo hi,
      MetricUniformEquivalentOn (univ : Set M) q (S.family.metric t) C)
    (hA : ∀ t ∈ Icc lo hi, VectorConnectionBound q (S.family.metric t) B)
    (hKR : 0 ≤ KR) (hKS : 0 ≤ KS)
    (hR : ∀ t ∈ Icc lo hi, ∀ (x : M) (v : TangentSpace I x),
      |ricciTensor (S.family.metric t) x v v| ≤ KR * (S.family.metric t).inner x v v)
    (hSc : ∀ t ∈ Icc lo hi, ∀ x : M, |metricScalarAt (S.family.metric t) x| ≤ KS) :
    let g := S.family.metric
    let K := Icc lo hi
    ∃ A : ℝ, 1 ≤ A ∧
      ∃ (N : ∀ t : K, TensorL2 1 0 (g t) → Lp ℝ 2 (riemannianVolumeMeasure I M (g t)))
        (L : K × TensorH1Compl q 1 0 → TensorH1Compl q 0 0)
        (Z : K × (TensorH1Compl q 1 0 × TensorH1Compl q 0 0) → TensorH1Compl q 1 0),
        (∀ t, LipschitzWith 1 (N t) ∧ ∀ S : SmoothCcTensor (g t) 1 0,
          N t (S : TensorL2 1 0 (g t)) =ᵐ[riemannianVolumeMeasure I M (g t)]
            (fun x => Real.sqrt ((g t).inner x (reconstructVectorField (g t) S x)
              (reconstructVectorField (g t) S x)))) ∧
        Continuous (fun p => scalarH1ToL2 q (L p)) ∧
        @Measurable _ _ (borel _) (borel _) L ∧
        @Measurable _ _ (borel _) (borel _) Z ∧
        (∀ (t : K) (a : TensorH1Compl q 1 0),
          scalarH1ToL2 (g t) (scalarH1MetricEquiv q (g t) (hb t t.property) (L (t, a))) =
            N t (TensorH1ComplToTensorL2 (g t) 1 0
              (vectorH1MetricEquiv q (g t) (hb t t.property) (hA t t.property) a))) ∧
        (∀ (t : K) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
          let b := scalarH1PosPart q (L (t, a) - k)
          ‖b‖ ^ 2 + ‖Z (t, (a, k))‖ ^ 2 ≤ A * (‖a‖ ^ 2 + ‖k‖ ^ 2)) ∧
        (∀ (t : K) (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
          (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
          let b := scalarH1PosPart q (L (t, a) - k)
          L (t, Z (t, (a, k))) = b ∧
          vectorMetricFamilyMass q g hb hA t a (Z (t, (a, k))) -
            scalarMetricFamilyMass q g hb t k b = scalarMetricFamilyMass q g hb t b b ∧
          scalarMetricFamilyEnergy q g hb t b b ≤
            vectorMetricFamilyEnergy q g hb hA t a (Z (t, (a, k))) -
              scalarMetricFamilyEnergy q g hb t k b ∧
          ∀ (a' : TensorH1Compl q 1 0) (k' : TensorH1Compl q 0 0),
            let b' := scalarH1PosPart q (L (t, a') - k')
            2 * (vectorMetricFamilyMass q g hb hA t (a' - a) (Z (t, (a, k))) -
              scalarMetricFamilyMass q g hb t (k' - k) b) ≤
                scalarMetricFamilyMass q g hb t b' b' - scalarMetricFamilyMass q g hb t b b) ∧
        (∀ (a : TensorH1Compl q 1 0) (k : TensorH1Compl q 0 0),
          (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
          let β : K → TensorH1Compl q 0 0 := fun r =>
            scalarH1PosPart q (L (r, a) - k)
          let v : ∀ r : K, TensorL2 1 0 (g r) := fun r =>
            TensorH1ComplToTensorL2 (g r) 1 0
              (vectorH1MetricEquiv q (g r) (hb r r.property) (hA r r.property) a)
          let w : ∀ r : K, TensorL2 1 0 (g r) := fun r =>
            TensorH1ComplToTensorL2 (g r) 1 0
              (vectorH1MetricEquiv q (g r) (hb r r.property) (hA r r.property)
                (Z (r, (a, k))))
          let Q : K → ℝ := fun r =>
            -2 * vectorL2RicciForm (g r) (hR r r.property) (v r) (w r) -
              vectorL2ScalarForm (g r) (hSc r r.property) (w r) (w r)
          (∀ (s t : K),
            IntervalIntegrable (fun r => Q (projIcc lo hi hlt.le r)) volume (s : ℝ) (t : ℝ) ∧
            scalarMetricFamilyMass q g hb t (β t) (β t) -
              scalarMetricFamilyMass q g hb s (β s) (β s) =
                ∫ r in (s : ℝ)..(t : ℝ), Q (projIcc lo hi hlt.le r)) ∧
          ∀ r : K,
            let κ := scalarH1ToL2 (g r) (scalarH1MetricEquiv q (g r) (hb r r.property) k)
            let b := scalarH1ToL2 (g r)
              (scalarH1MetricEquiv q (g r) (hb r r.property) (β r))
            Integrable (fun x => metricScalarAt (g r) x * (κ x * b x))
              (riemannianVolumeMeasure I M (g r)) ∧
            Q r = -2 * vectorL2RicciForm (g r) (hR r r.property) (v r) (w r) -
              vectorL2ScalarForm (g r) (hSc r r.property) (v r) (w r) +
              ∫ x, metricScalarAt (g r) x * (κ x * b x)
                ∂riemannianVolumeMeasure I M (g r)) ∧
        (∀ (s t : K) (a a' : TensorH1Compl q 1 0) (k k' : TensorH1Compl q 0 0),
          (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k x) →
          (∀ᵐ x ∂riemannianVolumeMeasure I M q, 0 ≤ scalarH1ToL2 q k' x) →
          let b := scalarH1PosPart q (L (s, a) - k)
          let b' := scalarH1PosPart q (L (t, a') - k')
          let b₀ := scalarH1PosPart q (L (t, a) - k)
          let z := Z (s, (a, k))
          let z' := Z (t, (a', k'))
          let mv := vectorMetricFamilyMass q g hb hA
          let ms := scalarMetricFamilyMass q g hb
          2 * (mv s a (z' - z) - ms s k (b' - b)) ≤
            (ms t b' b' - ms s b b) + (ms t b₀ b₀ - ms s b b) +
              2 * ((mv s a z' - mv t a z') - (ms s k b' - ms t k b'))) ∧
        let energy : K × (TensorH1Compl q 1 0 × TensorH1Compl q 0 0) → ℝ := fun p =>
          let b := scalarH1PosPart q (L (p.1, p.2.1) - p.2.2)
          scalarMetricFamilyMass q g hb p.1 b b
        Continuous energy ∧ ∃ Bₑ : ℝ, 0 ≤ Bₑ ∧
          (∀ (t : K) (x : TensorH1Compl q 1 0 × TensorH1Compl q 0 0),
            |energy (t, x)| ≤ Bₑ * ‖x‖ ^ 2) ∧
          ∀ u : Lp (TensorH1Compl q 1 0 × TensorH1Compl q 0 0) 2 (volume : Measure ℝ),
            let e : ℝ → ℝ := fun t => energy (projIcc lo hi hlt.le t, u t)
            Integrable e volume ∧ ∀ (η : ℝ → ℝ), ContDiff ℝ 1 η → HasCompactSupport η →
              Integrable (fun t => deriv η t * e t) volume ∧
              (∀ h : ℝ, Integrable (fun t => η t * ((e (t + h) - e t) / h)) volume) ∧
              Tendsto (fun h : ℝ => ∫ t, η t * ((e (t + h) - e t) / h))
                (𝓝[≠] 0) (𝓝 (-(∫ t, deriv η t * e t))) := by
  intro g K
  obtain ⟨A, hA1, N, L, Z, hN, hLc, hLm, hZm, hL, hbound, htest, hFTC, hsec⟩ :=
    exists_moving_vector_excess_time_secant (E := E) (I := I) (M := M) S hS q
      hlt hKD hb hA hKR hKS hR hSc
  have hExtra := same_energy_transport_data (E := E) (I := I) (M := M) q g hlt
    hS.smoothMetric hKD hb L hLc (zero_le_one.trans hA1)
    (fun t a k => (le_add_of_nonneg_right (sq_nonneg ‖Z (t, (a, k))‖)).trans (hbound t a k))
  exact ⟨A, hA1, N, L, Z, hN, hLc, hLm, hZm, hL, hbound, htest, hFTC, hsec, hExtra⟩

end DifferentialGeometry.PDE.RicciFlow
