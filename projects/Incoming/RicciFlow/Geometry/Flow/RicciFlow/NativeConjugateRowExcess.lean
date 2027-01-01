/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeConjugateRowMassTrace
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.CompactEquivalence

/-! # Actual full-row excess tests and dissipative dual flux -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped Manifold ContDiff Topology InnerProductSpace
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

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


omit [I.Boundaryless] in
private lemma volume_ac (q h : SmoothRiemannianMetric I M) {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q h C) :
    riemannianVolumeMeasure I M h ≪ riemannianVolumeMeasure I M q :=
  Measure.absolutelyContinuous_of_le_smul (volumeMeasure_le q h
    (zero_lt_one.trans_le hb.1) (fun x v => (hb.2 x (mem_univ x) v).2))

private lemma mass_pair (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (t : K) (a b : TensorH1Compl q 0 0) :
    Integrable (fun x => scalarH1ToL2 q a x * scalarH1ToL2 q b x)
      (riemannianVolumeMeasure I M (g t)) ∧
    scalarMetricFamilyMass q g hb t a b =
      ∫ x, scalarH1ToL2 q a x * scalarH1ToL2 q b x
        ∂riemannianVolumeMeasure I M (g t) := by
  rw [← scalar_mass_h1 q g hb t a b]
  exact scalarL2MetricFamilyMass_pair q g hb t _ _

private lemma excess_product (a k : ℝ) :
    a * max (a - k) 0 - k * max (a - k) 0 = max (a - k) 0 * max (a - k) 0 := by
  by_cases h : 0 ≤ a - k
  · rw [max_eq_left h]; ring
  · rw [max_eq_right (le_of_not_ge h)]; ring

private lemma barrier_energy_transfer (q₀ g₀ : SmoothRiemannianMetric I M)
    (φ : C^∞⟮I, M; ℝ⟯) (hpos : ∀ x, 0 < φ x)
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) [SigmaCompactSpace U] {C : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set U) (q₀.restrictOpen U) (g₀.restrictOpen U) C)
    (a b : TensorH1Compl (q₀.restrictOpen U) 0 0)
    (hbs : scalarH1ToL2 (q₀.restrictOpen U) b =ᵐ[riemannianVolumeMeasure I U (q₀.restrictOpen U)]
      (fun x : U => max (scalarH1ToL2 (q₀.restrictOpen U) a x - φ (x : M)) 0)) :
    let q := q₀.restrictOpen U
    let g := g₀.restrictOpen U
    let ψ : C^∞⟮I, U; ℝ⟯ := ⟨fun x : U => φ (x : M), φ.contMDiff.comp contMDiff_subtype_val⟩
    let P := scalarH1MetricEquiv q g hb
    scalarMinimalEnergy g (P a) (P b) +
      (∫ x, ΔG g ψ x * scalarH1ToL2 q b x ∂riemannianVolumeMeasure I U g) =
        scalarMinimalEnergy g (P b) (P b) := by
  intro q g ψ P
  obtain ⟨L, hL, hG⟩ := exists_precompact_full_barrier_green g₀ φ hpos hK U hUK
  obtain ⟨b', hb', _⟩ := hG (P a)
  have heq : b' = P b := by
    apply scalarH1ToL2_injective g
    apply Lp.ext
    filter_upwards [hb'.1, (scalarH1MetricEquiv_ae q g hb a).2,
      (scalarH1MetricEquiv_ae q g hb b).2, (volume_ac q g hb).ae_eq hbs] with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₃, h₄]
    rfl
  have hLe : L (P b) = -(∫ x, ΔG g ψ x * scalarH1ToL2 q b x
      ∂riemannianVolumeMeasure I U g) := by
    rw [(hL (P b)).2.2.2]
    congr 1
    apply integral_congr_ae
    filter_upwards [(scalarH1MetricEquiv_ae q g hb b).2] with x hx
    rw [hx]
    exact mul_comm _ _
  have hE := hb'.2.2
  rw [heq, hLe, sub_neg_eq_add] at hE
  exact hE

theorem exists_native_open_conjugate_row_excess {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k p.1 p.2) (D.regular ×ˢ (univ : Set M)))
    (hpos : ∀ t ∈ D.regular, ∀ x, 0 < k t x)
    (hheat : ∀ t ∈ D.regular, ∀ x,
      HasDerivAt (fun s => k s x)
        (-ΔG (S.family.metric t) (k t) x + metricScalarAt (S.family.metric t) x * k t x) t)
    {K : Set M} (hK : IsCompact K) (U : TopologicalSpace.Opens M)
    (hUK : (U : Set M) ⊆ K) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := (S.family.metric c).restrictOpen U
    let g := fun t => (S.family.metric (c - t)).restrictOpen U
    let κ : ℝ → C^∞⟮I, U; ℝ⟯ := fun t =>
      ⟨fun x : U => k (c - t) (x : M), (k (c - t)).contMDiff.comp contMDiff_subtype_val⟩
    ∃ (C : ℝ) (hb : ∀ t ∈ Icc 0 T,
      MetricUniformEquivalentOn (univ : Set U) q (g t) C),
    ∃ r : timeH1 (TensorH1Compl q 0 0 →L[ℝ] ℝ) T,
      (∀ t ∈ Icc 0 T, ∀ v : TensorH1Compl q 0 0,
        Integrable (fun x : U => κ t x * scalarH1ToL2 q v x)
          (riemannianVolumeMeasure I U (g t)) ∧
        r.toFun t v = ∫ x : U, κ t x * scalarH1ToL2 q v x
          ∂riemannianVolumeMeasure I U (g t)) ∧
      (∀ᵐ t ∂timeMeasure T, ∀ v : TensorH1Compl q 0 0,
        Integrable (fun x : U => ΔG (g t) (κ t) x * scalarH1ToL2 q v x)
          (riemannianVolumeMeasure I U (g t)) ∧
        r.deriv t v = ∫ x : U, ΔG (g t) (κ t) x * scalarH1ToL2 q v x
          ∂riemannianVolumeMeasure I U (g t)) ∧
      (∀ v : TensorH1Compl q 0 0,
        r.initial v = ∫ x : U, k c (x : M) * scalarH1ToL2 q v x
          ∂riemannianVolumeMeasure I U q ) ∧
      ∃ A : ℝ, 0 ≤ A ∧ ∃ F : Icc 0 T × TensorH1Compl q 0 0 → TensorH1Compl q 0 0,
        @Measurable _ _ (borel _) (borel _) F ∧
        Continuous (fun p => scalarH1ToL2 q (F p)) ∧
        (∀ (t : Icc 0 T) (v : TensorH1Compl q 0 0),
          (scalarH1ToL2 q (F (t, v)) =ᵐ[riemannianVolumeMeasure I U q]
            (fun x => max (scalarH1ToL2 q v x - κ t x) 0)) ∧
          ((fun x => (scalarGlobalGradient q (F (t, v)) x : E))
            =ᵐ[riemannianVolumeMeasure I U q]
            (fun x => if κ t x < scalarH1ToL2 q v x
              then (scalarGlobalGradient q v x - gradFun q (κ t) x : E) else 0)) ∧
          ‖F (t, v)‖ ^ 2 ≤ A * ‖v‖ ^ 2 ∧
          ∀ w : TensorH1Compl q 0 0,
            (scalarH1ToL2 q w =ᵐ[riemannianVolumeMeasure I U q]
              (fun x => max (scalarH1ToL2 q v x - κ t x) 0)) → w = F (t, v)) ∧
        (∀ (μ : Measure ℝ) (τ : ℝ → Icc 0 T), Measurable τ →
          ∀ W : ℝ → TensorH1Compl q 0 0, MemLp W 2 μ →
            MemLp (fun t => F (τ t, W t)) 2 μ) ∧
        (∀ (t : Icc 0 T) (a : TensorH1Compl q 0 0),
          scalarMetricFamilyMass q g hb t a (F (t, a)) - r.toFun t (F (t, a)) =
            scalarMetricFamilyMass q g hb t (F (t, a)) (F (t, a))) ∧
        (∀ᵐ t ∂timeMeasure T, ∀ ht : t ∈ Icc 0 T, ∀ a : TensorH1Compl q 0 0,
          -scalarMetricFamilyEnergy q g hb ⟨t, ht⟩ a (F (⟨t, ht⟩, a)) -
            r.deriv t (F (⟨t, ht⟩, a)) =
              -scalarMetricFamilyEnergy q g hb ⟨t, ht⟩
                (F (⟨t, ht⟩, a)) (F (⟨t, ht⟩, a))) := by
  classical
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _σ q g κ
  let J := (fun t : ℝ => c - t) '' Icc 0 T
  have hJ : IsCompact J := isCompact_Icc.image (continuous_const.sub continuous_id)
  have hJD : J ⊆ D.carrier := by
    rintro s ⟨t, ht, rfl⟩
    exact D.regular_subset (hreg t ht)
  obtain ⟨C, _, hC⟩ := exists_metric_uniform_equivalent_on_compact_of_metricFamilySmoothOn
    S.family.metric hS.smoothMetric hJ hJD hK (S.family.metric c)
  have hb (t : ℝ) (ht : t ∈ Icc 0 T) :
      MetricUniformEquivalentOn (univ : Set U) q (g t) C := by
    have hc := hC (c - t) ⟨t, ht, rfl⟩
    exact ⟨hc.1, fun x _ v => hc.2 (x : M) (hUK x.property) v⟩
  obtain ⟨r, hr, hd, h0⟩ :=
    exists_native_open_conjugate_row_mass_trace S hS k hk hheat hK U hUK hT hreg
  let Jrev : Set ℝ := {t | c - t ∈ D.regular}
  have hJrev : IsOpen Jrev := D.regular_isOpen.preimage (continuous_const.sub continuous_id)
  have hrev : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞
      (fun p : ℝ × M => (c - p.1, p.2)) :=
    (contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd
  have hrow : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => k (c - p.1) p.2) (Jrev ×ˢ (univ : Set M)) :=
    hk.comp hrev.contMDiffOn (fun p hp => ⟨hp.1, mem_univ _⟩)
  obtain ⟨A, hA, F, hFm, hFc, hF, htime⟩ :=
    exists_precompact_positive_barrier_time_tests (S.family.metric c) hJrev
      (fun p : ℝ × M => k (c - p.1) p.2) hrow (fun t ht x => hpos (c - t) ht x)
      hK U hUK hreg
  refine ⟨C, hb, r, hr, hd, h0, A, hA, F, hFm, hFc, hF, htime, ?_, ?_⟩
  · intro t a
    let b := F (t, a)
    have hbs := (volume_ac q (g t) (hb t t.property)).ae_eq (hF t a).1
    rw [(mass_pair q g hb t a b).2, (hr t t.property b).2,
      (mass_pair q g hb t b b).2,
      ← integral_sub (mass_pair q g hb t a b).1 (hr t t.property b).1]
    apply integral_congr_ae
    filter_upwards [hbs] with x hx
    change scalarH1ToL2 q a x * scalarH1ToL2 q b x - κ t x * scalarH1ToL2 q b x =
      scalarH1ToL2 q b x * scalarH1ToL2 q b x
    change scalarH1ToL2 q b x = max (scalarH1ToL2 q a x - κ t x) 0 at hx
    rw [hx]
    exact excess_product _ _
  · filter_upwards [hd] with t ht
    intro htt a
    let b := F (⟨t, htt⟩, a)
    have he := barrier_energy_transfer (S.family.metric c) (S.family.metric (c - t))
      (k (c - t)) (fun x => hpos (c - t) (hreg t htt) x) hK U hUK (hb t htt)
      a b (hF ⟨t, htt⟩ a).1
    change scalarMetricFamilyEnergy q g hb ⟨t, htt⟩ a b +
      (∫ x, ΔG (g t) (κ t) x * scalarH1ToL2 q b x ∂riemannianVolumeMeasure I U (g t)) =
        scalarMetricFamilyEnergy q g hb ⟨t, htt⟩ b b at he
    rw [(ht b).2]
    linarith only [he]

end DifferentialGeometry.PDE.RicciFlow
