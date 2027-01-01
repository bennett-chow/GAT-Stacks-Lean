/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeHeatDuality
import RicciFlow.Analysis.Sobolev.ScalarWeakEvolutionLocalDual

/-! # Positive native forward heat endpoint operator -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M] {D : RealTimeInterval}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The endpoint operator pairs with the actual backward evolution using the
original source physical volume and the original terminal physical volume. -/
def nativeForwardEndpointPairing
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    (F : NativeSlabEvolution (c := c) S hT)
    (P : Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c)) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c))) : Prop :=
  ∀ f h : Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c)),
    Integrable (fun x => P f x * h x) (riemannianVolumeMeasure I M (S.family.metric c)) ∧
    Integrable (fun x => f x * F.scalarL2 h ⟨T, hT.le, le_rfl⟩ x)
      (riemannianVolumeMeasure I M (S.family.metric (c - T))) ∧
    (∫ x, P f x * h x ∂riemannianVolumeMeasure I M (S.family.metric c)) =
      ∫ x, f x * F.scalarL2 h ⟨T, hT.le, le_rfl⟩ x
        ∂riemannianVolumeMeasure I M (S.family.metric (c - T))

/-- The positive, order-preserving bounded forward endpoint operator is uniquely
characterized by actual adjoint pairing and realized by the full native heat trajectory. -/
def nativePositiveForwardOperatorContract
    (S : SolutionOn (I := I) (M := M) D) {c T : ℝ} (hT : 0 < T)
    (F : NativeSlabEvolution (c := c) S hT) : Prop :=
  let g₀ := S.family.metric c
  let g := fun t => S.family.metric (c - T + t)
  let hb := fun t (ht : t ∈ Icc (0 : ℝ) T) =>
    F.metricBound (c - T + t)
      ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩
  let L := Lp ℝ 2 (riemannianVolumeMeasure I M g₀)
  let X := TensorH1Compl g₀ 0 0
  let ν := timeMeasure T
  let pt : ℝ → Icc (0 : ℝ) T := projIcc 0 T hT.le
  let j := scalarH1ToL2 g₀
  let J := scalarL2MetricFamilyMass g₀ g hb
  let e := scalarMetricFamilyEnergy g₀ g hb
  ∃ P : L →L[ℝ] L,
    nativeForwardEndpointPairing S hT F P ∧
    (∀ f : L, (∀ᵐ x ∂riemannianVolumeMeasure I M g₀, 0 ≤ f x) →
      ∀ᵐ x ∂riemannianVolumeMeasure I M g₀, 0 ≤ P f x) ∧
    (∀ f h : L, (∀ᵐ x ∂riemannianVolumeMeasure I M g₀, f x ≤ h x) →
      ∀ᵐ x ∂riemannianVolumeMeasure I M g₀, P f x ≤ P h x) ∧
    (∀ Q : L →L[ℝ] L, nativeForwardEndpointPairing S hT F Q → Q = P) ∧
    ∃ A : ℝ, 1 ≤ A ∧ ∀ f₀ : L,
    ∃ (V : timeL2 X T) (u : Icc (0 : ℝ) T → L) (p : timeH1 (X →L[ℝ] ℝ) T),
      (‖V‖ ^ 2 ≤ A * ‖f₀‖ ^ 2 ∧
      (∀ b : L, Continuous (fun t => ⟪u t, b⟫_ℝ)) ∧
      u ⟨0, le_rfl, hT.le⟩ = f₀ ∧
      (fun t => u (pt t)) =ᵐ[ν] (fun t => j (V t)) ∧
      Tendsto u (𝓝 ⟨0, le_rfl, hT.le⟩) (𝓝 f₀) ∧
      Tendsto (fun t => u (pt t)) (𝓝[Icc (0 : ℝ) T] 0) (𝓝 f₀) ∧
      p.initial = (J ⟨0, le_rfl, hT.le⟩ f₀).comp j ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ b : X,
        Integrable (fun x => u (pt t) x * j b x)
          (riemannianVolumeMeasure I M (g (pt t))) ∧
        p.toFun t b = ∫ x, u (pt t) x * j b x
          ∂riemannianVolumeMeasure I M (g (pt t))) ∧
      (∀ᵐ t ∂ν, ∀ b : X,
        Integrable (fun x => metricScalarAt (g (pt t)) x * j (V t) x * j b x)
          (riemannianVolumeMeasure I M (g (pt t))) ∧
        p.deriv t b = -e (pt t) (V t) b -
          ∫ x, metricScalarAt (g (pt t)) x * j (V t) x * j b x
            ∂riemannianVolumeMeasure I M (g (pt t)))) ∧
      u ⟨T, hT.le, le_rfl⟩ = P f₀

private lemma real_l2_pair {Y : Type*} [MeasurableSpace Y] {μ : Measure Y}
    (f h : Lp ℝ 2 μ) : ⟪f, h⟫_ℝ = ∫ x, f x * h x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  exact ae_of_all _ fun x => mul_comm _ _

private lemma nonnegative_of_positive_pairings {Y : Type*} [MeasurableSpace Y]
    {μ : Measure Y} (f : Lp ℝ 2 μ)
    (hf : ∀ h : Lp ℝ 2 μ, (∀ᵐ x ∂μ, 0 ≤ h x) → 0 ≤ ⟪f, h⟫_ℝ) :
    ∀ᵐ x ∂μ, 0 ≤ f x := by
  let n := Lp.negPart f
  have hn : ∀ᵐ x ∂μ, 0 ≤ n x := by
    filter_upwards [Lp.coeFn_negPart_eq_max f] with x hx
    rw [hx]
    exact le_max_right _ _
  have hp := hf n hn
  have he : ⟪f, n⟫_ℝ = -‖n‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, real_l2_pair, real_l2_pair, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_negPart_eq_max f] with x hx
    change f x * n x = -(n x * n x)
    rw [hx]
    by_cases h : 0 ≤ f x
    · rw [max_eq_right (neg_nonpos.mpr h)]
      ring
    · rw [max_eq_left (neg_nonneg.mpr (le_of_not_ge h))]
      ring
  have hz : n = 0 := by
    apply norm_eq_zero.mp
    rw [he] at hp
    nlinarith [norm_nonneg n, sq_nonneg ‖n‖]
  filter_upwards [Lp.coeFn_negPart_eq_max f, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)]
    with x hx hzero
  change n x = max (-f x) 0 at hx
  rw [hz, hzero] at hx
  have hh := le_max_left (-f x) 0
  rw [← hx] at hh
  change -f x ≤ 0 at hh
  linarith

open private scalar_evolution_positive from
  RicciFlow.Geometry.Flow.RicciFlow.NativePositiveVectorScalarPair in
private lemma selected_backward_positive
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (F : NativeSlabEvolution (c := c) S hT)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M (S.family.metric c)))
    (hf : ∀ᵐ x ∂riemannianVolumeMeasure I M (S.family.metric c), 0 ≤ f x) :
    ∀ t, ∀ᵐ x ∂riemannianVolumeMeasure I M (S.family.metric c), 0 ≤ F.scalarL2 f t x := by
  obtain ⟨p, hm, hd, hi, _ha, ht⟩ := F.scalarWeak f
  exact scalar_evolution_positive S hS hT (zero_le_one.trans F.curvatureConstant_ge_one)
    (fun t ht => hKD ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    (fun t ht => F.metricBound (c - t) ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    (fun t ht => F.scalarBound (c - t) ⟨sub_le_sub_left ht.2 c, sub_le_self c ht.1⟩)
    f hf (F.scalarH1 f) p (F.scalarL2 f) hm hd hi ht

/-- The actual forward heat endpoint is a unique positive bounded operator,
with original physical adjoint pairing and the full native heat realization. -/
theorem exists_native_positive_forward_operator
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {c T : ℝ} (hT : 0 < T) (hKD : Icc (c - T) c ⊆ D.regular)
    (F : NativeSlabEvolution (c := c) S hT) :
    nativePositiveForwardOperatorContract S hT F := by
  classical
  unfold nativePositiveForwardOperatorContract
  intro g₀ g hb L X ν pt j J e
  let t₀ : Icc (0 : ℝ) T := ⟨0, le_rfl, hT.le⟩
  let tT : Icc (0 : ℝ) T := ⟨T, hT.le, le_rfl⟩
  let B : L →L[ℝ] L := (ContinuousMap.evalCLM ℝ tT).comp F.scalarL2
  let R : (L →L[ℝ] ℝ) →L[ℝ] L :=
    (InnerProductSpace.toDual ℝ L).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let P : L →L[ℝ] L := (ContinuousLinearMap.adjoint B).comp (R.comp (J t₀))
  have hinner (f h : L) : ⟪P f, h⟫_ℝ = J t₀ f (B h) := by
    change ⟪ContinuousLinearMap.adjoint B (R (J t₀ f)), h⟫_ℝ = _
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact InnerProductSpace.toDual_symm_apply
  have hpair : nativeForwardEndpointPairing S hT F P := by
    intro f h
    have hi := (scalarL2MetricFamilyMass_pair g₀ g hb t₀ f (B h)).1
    refine ⟨(Lp.memLp (P f)).integrable_mul (Lp.memLp h), ?_, ?_⟩
    · simpa only [g, t₀, add_zero, B, ContinuousLinearMap.comp_apply,
        ContinuousMap.evalCLM_apply, tT] using hi
    · rw [← real_l2_pair, hinner, (scalarL2MetricFamilyMass_pair g₀ g hb t₀ f (B h)).2]
      simp only [g, t₀, add_zero, B, ContinuousLinearMap.comp_apply,
        ContinuousMap.evalCLM_apply, tT]
  have hac : riemannianVolumeMeasure I M (S.family.metric (c - T)) ≪
      riemannianVolumeMeasure I M g₀ := by
    have hbound := F.metricBound (c - T) ⟨le_rfl, sub_le_self c hT.le⟩
    exact Measure.absolutelyContinuous_of_le_smul (volumeMeasure_le g₀
      (S.family.metric (c - T)) (zero_lt_one.trans_le hbound.1)
      (fun x v => (hbound.2 x (mem_univ x) v).2))
  have hpos (f : L) (hf : ∀ᵐ x ∂riemannianVolumeMeasure I M g₀, 0 ≤ f x) :
      ∀ᵐ x ∂riemannianVolumeMeasure I M g₀, 0 ≤ P f x := by
    apply nonnegative_of_positive_pairings
    intro h hh
    rw [real_l2_pair, (hpair f h).2.2]
    apply integral_nonneg_of_ae
    filter_upwards [hac.ae_le hf, hac.ae_le (selected_backward_positive S hS hT hKD F h hh tT)]
      with x hfx hhx
    exact mul_nonneg hfx hhx
  have horder (f h : L)
      (hfh : ∀ᵐ x ∂riemannianVolumeMeasure I M g₀, f x ≤ h x) :
      ∀ᵐ x ∂riemannianVolumeMeasure I M g₀, P f x ≤ P h x := by
    have hh : ∀ᵐ x ∂riemannianVolumeMeasure I M g₀, 0 ≤ (h - f) x := by
      filter_upwards [hfh, Lp.coeFn_sub h f] with x hx he
      rw [he]
      exact sub_nonneg.mpr hx
    have hp := hpos (h - f) hh
    rw [map_sub] at hp
    filter_upwards [hp, Lp.coeFn_sub (P h) (P f)] with x hx he
    rw [he] at hx
    exact sub_nonneg.mp hx
  have huniq (Q : L →L[ℝ] L) (hQ : nativeForwardEndpointPairing S hT F Q) : Q = P := by
    apply ContinuousLinearMap.ext
    intro f
    apply ext_inner_right ℝ
    intro h
    rw [real_l2_pair, real_l2_pair, (hQ f h).2.2, (hpair f h).2.2]
  refine ⟨P, hpair, hpos, horder, huniq, ?_⟩
  obtain ⟨A, hA, hf⟩ := native_heat_duality S hS hT hKD F
  refine ⟨A, hA, ?_⟩
  intro f₀
  obtain ⟨V, u, p, hfull, hdual⟩ := hf f₀
  refine ⟨V, u, p, hfull, ?_⟩
  apply ext_inner_right ℝ
  intro h
  rw [real_l2_pair, real_l2_pair, (hdual h).2, (hpair f₀ h).2.2]

end DifferentialGeometry.PDE.RicciFlow
end
