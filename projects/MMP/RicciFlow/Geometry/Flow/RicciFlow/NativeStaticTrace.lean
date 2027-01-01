/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRowForcing
import RicciFlow.Geometry.Flow.RicciFlow.NativeActionLimit

/-! # Spatial terminal trace at every proper source time -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A single source metric and arbitrarily many proper comparison metrics.
Even the bound for the auxiliary potential may depend on the index. -/
def nativeStaticTraceContract {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (r : ℝ) : Prop :=
  let g := S.family.metric r
  let μ := riemannianVolumeMeasure I M g
  IsFiniteMeasure μ → (∃ d : ℝ, 0 < d ∧ slabLogLaplacian S r d) →
    ∀ (A : ℝ) (f : ℕ → M → ℝ) (τ : M → ℝ), 0 ≤ A →
      (∀ j, Continuous (f j) ∧ (∀ x, 0 ≤ f j x) ∧
        ∃ (V : C^∞⟮I, M; ℝ⟯) (L : ℝ), 0 ≤ L ∧ ∀ x, 0 ≤ V x ∧ V x ≤ L ∧
          2 * f j x ≤ 2 * A + ΔG g V x) →
      (∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (τ x))) →
        (∀ j, Integrable (f j) μ ∧ (∫ x, f j x ∂μ) ≤ A * μ.real univ) ∧
        Integrable τ μ ∧ (∀ᵐ x ∂μ, 0 ≤ τ x) ∧ (∫ x, τ x ∂μ) ≤ A * μ.real univ ∧
        ∀ (ν : Measure M) (K : ℝ), 0 ≤ K → ν ≤ ENNReal.ofReal K • μ →
          Integrable τ ν ∧ 0 ≤ (∫ x, τ x ∂ν) ∧ (∫ x, τ x ∂ν) ≤ K * (A * μ.real univ)

open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.ConvexLogCutoff
open DifferentialGeometry.Integral.DivergenceTheorem
open private mass_limit from RicciFlow.Geometry.Flow.RicciFlow.NativeActionLimit
open private cut_transfer from RicciFlow.Geometry.Flow.RicciFlow.NativeBoundedComparison
open private lap_cost from RicciFlow.Geometry.Flow.RicciFlow.NativePairConservation
open private logCut logCut_support from RicciFlow.Geometry.Flow.RicciFlow.NativeExceptionalCutoff

local notation "Sc" => C^∞⟮I, M; ℝ⟯

private lemma limiting_trace {U : Type*} [MeasurableSpace U] (μ : Measure U)
    (f : ℕ → U → ℝ) (τ : U → ℝ) (w : ℕ → ℝ) {A : ℝ} (ha : 0 ≤ A)
    (hw : Tendsto w atTop (𝓝 A))
    (ht : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (τ x)))
    (hf : ∀ j, Integrable (f j) μ ∧ (∀ᵐ x ∂μ, 0 ≤ f j x) ∧ (∫ x, f j x ∂μ) ≤ w j) :
    Integrable τ μ ∧ (∀ᵐ x ∂μ, 0 ≤ τ x) ∧ (∫ x, τ x ∂μ) ≤ A := by
  have he := (ENNReal.tendsto_ofReal hw).liminf_eq
  have h := mass_limit μ f τ w hf ht (he.trans_lt ENNReal.ofReal_lt_top)
  rwa [he, ENNReal.toReal_ofReal ha] at h

private lemma compact_trace (g : SmoothRiemannianMetric I M)
    (hμ : IsFiniteMeasure (riemannianVolumeMeasure I M g))
    (f : M → ℝ) (hf : Continuous f) (χ V : Sc)
    (hs : HasCompactSupport χ) (hp : ∀ x, χ x ∈ Icc 0 1)
    {A L : ℝ} (ha : 0 ≤ A)
    (hv : ∀ x, 0 ≤ V x ∧ V x ≤ L ∧ 2 * f x ≤ 2 * A + ΔG g V x) :
    let μ := riemannianVolumeMeasure I M g
    Integrable (fun x => χ x * f x) μ ∧
    (∫ x, χ x * f x ∂μ) ≤ A * μ.real univ + L / 2 * ∫ x, |ΔG g χ x| ∂μ := by
  intro μ
  have hi : Integrable (fun x => χ x * f x) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (χ.contMDiff.continuous.mul hf) hs.mul_right
  have hd : Integrable (fun x => χ x * ΔG g V x) μ :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      (χ.contMDiff.continuous.mul (Δ_g_contMDiff g V).continuous) hs.mul_right
  have hg := cut_transfer g V χ hs (fun x => (hv x).1) (fun x => (hv x).2.1)
  have hj : (∫ x, 2 * (χ x * f x) ∂μ) ≤ ∫ x, 2 * A + χ x * ΔG g V x ∂μ := by
    apply integral_mono (hi.const_mul 2) ((integrable_const _).add hd)
    intro x
    change 2 * (χ x * f x) ≤ 2 * A + χ x * ΔG g V x
    linarith only [mul_le_mul_of_nonneg_left (hv x).2.2 (hp x).1,
      mul_le_of_le_one_left ha (hp x).2]
  rw [integral_const_mul, integral_add (integrable_const _) hd, integral_const, smul_eq_mul] at hj
  exact ⟨hi, by linarith only [hg, hj]⟩

private lemma single_trace (g : SmoothRiemannianMetric I M)
    (hμ : IsFiniteMeasure (riemannianVolumeMeasure I M g))
    (l : Sc) (K : ℝ) (hl : ∀ x, 1 ≤ l x) (hp : ∀ z : ℝ, IsCompact {x | l x ≤ z})
    (hc : ∃ u : M → ℝ, Integrable u (riemannianVolumeMeasure I M g) ∧
      (∫ x, u x ∂riemannianVolumeMeasure I M g) ≤ K ∧ ∀ x, 0 ≤ u x ∧ -u x ≤ ΔG g (-l) x)
    {A : ℝ} (ha : 0 ≤ A) (f : M → ℝ) (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (V : Sc) (L : ℝ) (hL : 0 ≤ L)
    (hv : ∀ x, 0 ≤ V x ∧ V x ≤ L ∧ 2 * f x ≤ 2 * A + ΔG g V x) :
    let μ := riemannianVolumeMeasure I M g
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ A * μ.real univ := by
  intro μ
  let χ := logCut l
  have hs := logCut_support l hp
  have hχ (j : ℕ) (x : M) : χ j x ∈ Icc 0 1 :=
    (cutoff_spec j).2.2.1 _ (neg_nonpos.mpr (zero_le_one.trans (hl x)))
  let cost := fun j : ℕ => 2 * K / ((j : ℝ) + 1)
  have hlim : Tendsto cost atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun j : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  let w := fun j => A * μ.real univ + L / 2 * cost j
  have hw : Tendsto w atTop (𝓝 (A * μ.real univ)) := by
    simpa only [mul_zero, add_zero] using
      ((hlim.const_mul (L / 2)).const_add (A * μ.real univ))
  have ht (x : M) : Tendsto (fun j => χ j x * f x) atTop (𝓝 (f x)) := by
    simpa only [one_mul] using! (tendsto_cutoff (-l x)).mul_const (f x)
  have h := limiting_trace μ (fun j x => χ j x * f x) f w
    (mul_nonneg ha measureReal_nonneg) hw (ae_of_all _ ht) (fun j => by
      have hj := compact_trace g hμ f hf (χ j) V (hs j) (hχ j) ha hv
      exact ⟨hj.1, ae_of_all _ fun x => mul_nonneg (hχ j x).1 (hn x),
        hj.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (lap_cost g l j (hs j) K hc).2 (div_nonneg hL zero_le_two)))⟩)
  exact ⟨h.1, h.2.2⟩

/-- Exhaust in the physical source metric first. The limiting trace is integrable
even before passing to a bounded density. -/
theorem native_static_trace {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (r : ℝ) : nativeStaticTraceContract S r := by
  unfold nativeStaticTraceContract
  rintro g μ hμ ⟨d, hd, l, K, hl, hp, hc⟩ A f τ ha hf ht
  have h0 := hc 0 ⟨le_rfl, hd.le⟩
  rw [add_zero] at h0
  have hi (j) : Integrable (f j) μ ∧ (∫ x, f j x ∂μ) ≤ A * μ.real univ := by
    obtain ⟨h, hn, V, L, hL, hv⟩ := hf j
    exact single_trace g hμ l K hl hp h0 ha (f j) h hn V L hL hv
  obtain ⟨hiτ, hn, hb⟩ := limiting_trace μ f τ (fun _ => A * μ.real univ)
    (mul_nonneg ha measureReal_nonneg) tendsto_const_nhds ht
    (fun j => ⟨(hi j).1, ae_of_all _ (hf j).2.1, (hi j).2⟩)
  refine ⟨hi, hiτ, hn, hb, ?_⟩
  intro ν B hB hm
  have hs := Measure.ae_smul_measure hn (ENNReal.ofReal B)
  have hu := hiτ.smul_measure (c := ENNReal.ofReal B) ENNReal.ofReal_ne_top
  refine ⟨hu.mono_measure hm, integral_nonneg_of_ae (hs.filter_mono (ae_mono hm)),
    (integral_mono_measure hm hs hu).trans ?_⟩
  rw [integral_smul_measure, ENNReal.toReal_ofReal hB, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hb hB

end DifferentialGeometry.PDE.RicciFlow
end
