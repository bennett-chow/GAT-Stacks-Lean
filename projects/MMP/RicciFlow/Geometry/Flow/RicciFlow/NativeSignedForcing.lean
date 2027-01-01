/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLongitudinalGeometry

/-! # Two signs of the row forcing estimate -/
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

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem

/-- The row derivative tested against a bounded smooth path with
continuous bounded heat residual, integrated on an arbitrary proper interval. -/
def nativeSignedForcingContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S →
    ∀ (a T s b : ℝ) (ν : ℝ → Measure M) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    nativeFixedPoleHeat a T ν P → a ≤ s → s < b → b < T →
    nativeForcingSlab S s b T → nativeForcingHeat S s b T P →
    ∀ (Y : ℝ → C^∞⟮I, M; ℝ⟯) (F : ℝ → M → ℝ) (C : ℝ), nativeBoundedTrial s b T Y →
      ContinuousOn (fun p : ℝ × M => F p.1 p.2) (Icc s b ×ˢ (univ : Set M)) →
      (∀ t ∈ Icc s b, ∀ x, |F t x| ≤ C) →
      (∀ t ∈ Ioc s b, ∀ x,
        F t x = deriv (fun r => Y r x) t - ΔG (S.family.metric t) (Y t) x) →
      IntegrableOn (fun t => ∫ x, F t x ∂ν t) (Ioc s b) ∧
      (∫ t in Ioc s b, ∫ x, F t x ∂ν t) = (∫ x, Y b x ∂ν b) - ∫ x, Y s x ∂ν s

open private laplace_scale from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatBarrier
open private heat_slice_dt from RicciFlow.Geometry.Flow.RicciFlow.NativeSlabComparison
local notation "Sc" => C^∞⟮I, M; ℝ⟯

private lemma signed_shift {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a T s b : ℝ} {ν : ℝ → Measure M} {P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ}
    (hν : nativeFixedPoleHeat a T ν P) (ha : a ≤ s) (hs : s < b) (hb : b < T)
    (hg : nativeForcingSlab S s b T) (hp : nativeForcingHeat S s b T P)
    (Y : ℝ → Sc) (F : ℝ → M → ℝ) (C σ : ℝ) (hy : nativeBoundedTrial s b T Y)
    (hf : ContinuousOn (fun p : ℝ × M => F p.1 p.2) (Icc s b ×ˢ (univ : Set M)))
    (hc : ∀ t ∈ Icc s b, ∀ x, |F t x| ≤ C)
    (he : ∀ t ∈ Ioc s b, ∀ x,
      F t x = deriv (fun r => Y r x) t - ΔG (S.family.metric t) (Y t) x) :
    let A := fun t => ∫ x, F t x ∂ν t
    let Z := fun t => ∫ x, Y t x ∂ν t
    let R := |σ| * C
    IntegrableOn (fun t => σ * A t + R) (Ioc s b) ∧
      (∫ t in Ioc s b, σ * A t + R) ≤ σ * Z b + R * b - (σ * Z s + R * s) := by
  intro A Z R
  let V : ℝ → Sc := fun t => σ • Y t + ContMDiffMap.const (R * t)
  let W := fun t x => σ * F t x + R
  obtain ⟨B, hB⟩ := hy.2.2
  have hv : nativeBoundedTrial s b T V := by
    refine ⟨(continuousOn_const.mul hy.1).add (continuous_const.mul continuous_fst).continuousOn,
      (contMDiffOn_const.mul hy.2.1).add (contMDiff_const.mul contMDiff_fst).contMDiffOn,
      |σ| * B + |R| * max |s| |b|, ?_⟩
    intro t ht x
    change |σ * Y t x + R * t| ≤ _
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hB t ht x) (abs_nonneg _)
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le s).trans ht.1),
      ht.2.trans ((le_abs_self b).trans (le_max_right _ _))⟩
  have hw (t) (ht : t ∈ Icc s b) (x) : W t x ∈ Icc 0 (W t x) := by
    have h : |σ * F t x| ≤ R := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hc t ht x) (abs_nonneg _)
    exact ⟨neg_le_iff_add_nonneg.mp (abs_le.mp h).1, le_rfl⟩
  have hres (t) (ht : t ∈ Ioc s b) (x) :
      W t x ≤ deriv (fun r => V r x) t - ΔG (S.family.metric t) (V t) x := by
    have hd := heat_slice_dt isOpen_Ioo hy.2.1 (show t ∈ Ioo s T from ⟨ht.1, ht.2.trans_lt hb⟩) x
    change σ * F t x + R ≤ deriv (fun r => σ * Y r x + R * r) t - _
    have hder : HasDerivAt (fun r => σ * Y r x + R * r)
        (σ * deriv (fun r => Y r x) t + R * 1) t :=
      (hd.const_mul σ).add ((hasDerivAt_id' t).const_mul R)
    rw [he t ht, hder.deriv]
    unfold V
    rw [Δ_g_add, laplace_scale, Δ_g_const]
    exact le_of_eq (by ring)
  obtain ⟨_, hi, hle⟩ := native_continuous_forcing S hS a T s b ν P hν ha hs hb hg hp
    (fun _ => V) (fun _ => W) W _ (fun _ => hv)
    (fun _ => (continuousOn_const.mul hf).add continuousOn_const) (fun _ => hw)
    (fun _ => hres) (fun _ _ _ => tendsto_const_nhds) tendsto_const_nhds
  have hm (t) (ht : t ∈ Icc s b) : IsProbabilityMeasure (ν t) :=
    hν.1 t ⟨ha.trans ht.1, ht.2.trans_lt hb⟩
  have hv' (t) (ht : t ∈ Icc s b) :
      (∫ x, V t x ∂ν t) = σ * Z t + R * t := by
    let : IsProbabilityMeasure (ν t) := hm t ht
    have hyi : Integrable (Y t) (ν t) :=
      (integrable_const B).mono' (Y t).contMDiff.continuous.aestronglyMeasurable
        (ae_of_all _ (fun x => hB t ht x))
    change (∫ x, σ * Y t x + R * t ∂ν t) = _
    rw [integral_add (hyi.const_mul σ) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  have hwe : (fun t => ∫ x, W t x ∂ν t) =ᵐ[volume.restrict (Ioc s b)] fun t => σ * A t + R := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' := Ioc_subset_Icc_self ht
    let : IsProbabilityMeasure (ν t) := hm t ht'
    have hft : Continuous (F t) :=
      hf.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ⟨ht', mem_univ x⟩)
    have hfi : Integrable (F t) (ν t) :=
      (integrable_const C).mono' hft.aestronglyMeasurable (ae_of_all _ (fun x => hc t ht' x))
    unfold W
    rw [integral_add (hfi.const_mul σ) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  rw [integral_congr_ae hwe, hv' b (right_mem_Icc.mpr hs.le),
    hv' s (left_mem_Icc.mpr hs.le)] at hle
  exact ⟨(show Integrable _ _ from hi).congr hwe, hle⟩

/-- Cancel the time-linear correction against its integral using
probability mass at every clock. Both signs use exactly the same row. -/
theorem native_signed_forcing {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeSignedForcingContract S := by
  intro hS a T s b ν P hν ha hs hb hg hp Y F C hy hf hc he
  let A := fun t => ∫ x, F t x ∂ν t
  have h := fun σ => signed_shift S hS hν ha hs hb hg hp Y F C σ hy hf hc he
  have hi : Integrable A (volume.restrict (Ioc s b)) := by
    have hC : IntegrableOn (fun _ : ℝ => |(1 : ℝ)| * C) (Ioc s b) :=
      integrableOn_const measure_Ioc_lt_top.ne
    have hi' := (show Integrable _ _ from (h 1).1).sub (show Integrable _ _ from hC)
    simpa only [Pi.sub_def, one_mul, add_sub_cancel_right] using hi'
  have hle (σ : ℝ) :
      σ * (∫ t in Ioc s b, A t) ≤ σ * ((∫ x, Y b x ∂ν b) - ∫ x, Y s x ∂ν s) := by
    have hn := (h σ).2
    have hC : IntegrableOn (fun _ : ℝ => |σ| * C) (Ioc s b) :=
      integrableOn_const measure_Ioc_lt_top.ne
    rw [integral_add (hi.const_mul σ) hC, integral_const_mul,
      setIntegral_const, Real.volume_real_Ioc_of_le hs.le, smul_eq_mul] at hn
    linarith only [hn]
  refine ⟨hi, le_antisymm ?_ ?_⟩
  · simpa only [one_mul] using hle 1
  · simpa only [neg_one_mul, neg_le_neg_iff] using hle (-1)

end DifferentialGeometry.PDE.RicciFlow
end
