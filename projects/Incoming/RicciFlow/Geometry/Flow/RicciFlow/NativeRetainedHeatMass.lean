/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeFisherAction
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiagonalRicciAction
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardHeatMass

/-! # Retention of physical heat mass by a frozen multiplier -/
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

/-- A lower bound for the physical heat integral with a bounded
multiplier. Only a continuous trace is needed at the first clock. -/
def nativeRetainedHeatMassContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ s r T A C : ℝ, s < r → r < T → 1 ≤ A → 0 ≤ C →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure I M (g t)
    Ico s T ⊆ D.regular → IsFiniteMeasure (μ s) → IsFiniteMeasure (μ r) →
    slabLogLaplacian S s (r - s) →
    ∀ W : ℝ → C^∞⟮I, M; ℝ⟯,
      ContinuousOn (fun p : ℝ × M => W p.1 p.2) (Icc s r ×ˢ univ) →
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => W p.1 p.2)
        (Ioo s T ×ˢ univ) →
      (∀ t ∈ Icc s r, ∀ x, W t x ∈ Icc 1 A ∧
        ∀ χ : C^∞⟮I, M; ℝ⟯, χ x ∈ Icc 0 1 →
          -(2 * A * (normGradSqFun (g t) χ x + |ΔG (g t) χ x|)) ≤
            χ x ^ 2 * (deriv (fun v => W v x) t + (C - S.scalar t x) * W t x) +
              ΔG (g t) ((χ * χ) * W t) x) →
      ∀ (U : ℝ → M → ℝ) (u : ℝ → C^∞⟮I, M; ℝ⟯) (N : ℝ), 0 ≤ N →
        ContinuousOn (fun p : ℝ × M => U p.1 p.2) (Icc s r ×ˢ univ) →
        nativeInteriorHeat S s T u → (∀ t ∈ Ioc s r, ∀ x, U t x = u t x) →
        (∀ t ∈ Icc s r, ∀ x, U t x ∈ Icc 0 N) →
        (∫ x, U s x ∂μ s) ≤ Real.exp (C * (r - s)) * A * ∫ x, U r x ∂μ r

open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.ConvexLogCutoff
open DifferentialGeometry.Integral.DivergenceTheorem
open private cutRate heat_slice_dt from RicciFlow.Geometry.Flow.RicciFlow.NativeSlabComparison
open private compact_exchange rate_finite from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiagonalRicciAction
open private energy_ftc from RicciFlow.Geometry.Flow.RicciFlow.NativeScalarAction
open private logCut logCut_support from RicciFlow.Geometry.Flow.RicciFlow.NativeExceptionalCutoff
open private lap_cost gradient_cost cut_limit from
  RicciFlow.Geometry.Flow.RicciFlow.NativePairConservation
open private slice_cont from RicciFlow.Geometry.Flow.RicciFlow.NativeHessianAction

local notation "Sc" => C^∞⟮I, M; ℝ⟯
variable {D : RealTimeInterval}

private lemma retention_point {w u w' l R C A N q m e : ℝ}
    (hu : u ∈ Icc 0 N) (ha : 0 ≤ A) (he : 0 ≤ e)
    (h : -(2 * A * e) ≤ q ^ 2 * (w' + (C - R) * w) + m) :
    -(2 * A * N * e) ≤ q * q * (w' * u + w * l - (-C + R) * (w * u)) +
      (u * m - (q * q * w) * l) := by
  have hu₀ := hu.1
  linear_combination u * h + 2 * A * e * hu.2

private lemma retention_slice (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {s t T A N C K : ℝ} (ha : 0 ≤ A) (hn : 0 ≤ N)
    (ht : t ∈ Ioo s T) (hr : Ioo s T ⊆ D.regular) (W u : ℝ → Sc)
    (hw : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => W p.1 p.2) (Ioo s T ×ˢ univ))
    (hu : nativeInteriorHeat S s T u) (hb : ∀ x, u t x ∈ Icc 0 N)
    (L : Sc) (j : ℕ) :
    let χ := logCut L j
    let g := S.family.metric t
    let μ := riemannianVolumeMeasure I M g
    HasCompactSupport χ → (∀ x, χ x ∈ Icc 0 1) →
    (∃ f : M → ℝ, Integrable f μ ∧ (∫ x, f x ∂μ) ≤ K ∧
      ∀ x, 0 ≤ f x ∧ -f x ≤ ΔG g (-L) x) →
    (∀ x, -(2 * A * (normGradSqFun g χ x + |ΔG g χ x|)) ≤
      χ x ^ 2 * (deriv (fun v => W v x) t + (C - S.scalar t x) * W t x) +
        ΔG g ((χ * χ) * W t) x) →
    -(8 * A * N * |K| / ((j : ℝ) + 1)) ≤
      ∫ x, cutRate g (fun v => W v * u v) (χ * χ) (-C) t x ∂μ := by
  intro χ g μ hs hχ hf hW
  let η : Sc := χ * χ
  let V := fun v => W v * u v
  have hη : HasCompactSupport η := hs.mul_right
  have hi : Integrable (cutRate g V η (-C) t) μ := by
    have h₀ := rate_finite S hS isOpen_Ioo hr V (hw.mul hu.1) η hη ht
    have h₁ : Integrable (fun x => η x * V t x) μ :=
      Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
        (η.contMDiff.continuous.mul (V t).contMDiff.continuous) hη.mul_right
    refine (h₀.add (h₁.const_mul C)).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, cutRate]
    ring
  obtain ⟨h₁, h₂, he⟩ := compact_exchange g (u t) (η * W t) hη.mul_right
  obtain ⟨hl, hl'⟩ := lap_cost g L j hs K hf
  obtain ⟨hd, hd'⟩ := gradient_cost g χ hs hχ hl
  have h := integral_mono ((hd.add hl).const_mul (2 * A * N)).neg
    (hi.add (h₁.sub h₂)) (fun x => by
      have hx := retention_point (hb x) ha
        (add_nonneg (normGradSqFun_nonneg g χ x) (abs_nonneg _)) (hW x)
        (l := ΔG g (u t) x)
      have hv := ((heat_slice_dt isOpen_Ioo hw ht x).mul (hu.2 t ht x)).deriv
      rw [← hv] at hx
      exact hx)
  rw [integral_add' hi (h₁.sub h₂), integral_sub' h₁ h₂, he, sub_self, add_zero,
    integral_neg', integral_const_mul, integral_add' hd hl] at h
  refine le_trans (neg_le_neg ?_) h
  have hv := hl'.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)) (by positivity))
  refine (mul_le_mul_of_nonneg_left (add_le_add (hd'.trans hv) hv)
    (by positivity : 0 ≤ 2 * A * N)).trans_eq ?_
  ring

omit [I.Boundaryless] in
private lemma retention_trace (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {s r T C l : ℝ} (hs : s < r) (hr : r < T) (hc : 0 ≤ C) (hl : 0 ≤ l)
    (hreg : Ico s T ⊆ D.regular) (U : ℝ → M → ℝ) (V : ℝ → Sc)
    (hu : ContinuousOn (fun p : ℝ × M => U p.1 p.2) (Icc s r ×ˢ univ))
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => V p.1 p.2) (Ioo s T ×ˢ univ))
    (he : ∀ t ∈ Ioc s r, ∀ x, U t x = V t x)
    (χ : Sc) (hχ : HasCompactSupport χ) :
    let μ := fun t => riemannianVolumeMeasure I M (S.family.metric t)
    (∀ t ∈ Ioc s r, -l ≤ ∫ x, cutRate (S.family.metric t) V χ (-C) t x ∂μ t) →
    (r - s) * (Real.exp (C * (r - s)) * -l) ≤
      Real.exp (C * (r - s)) * (∫ x, χ x * U r x ∂μ r) - ∫ x, χ x * U s x ∂μ s := by
  intro μ h
  let F := fun t => ∫ x, χ x * U t x ∂μ t
  have hj : Icc s r ⊆ D.regular := fun _ ht => hreg ⟨ht.1, ht.2.trans_lt hr⟩
  have hF : ContinuousOn F (Icc s r) :=
    continuousOn_integral_riemannianVolumeMeasure_of_compact_support S.family.metric
      (fun α i j => (hS.smoothMetric.chartGramMatrix_contDiffOn
        (G := S.family) hj α i j).continuousOn) (fun t x => χ x * U t x)
      ((χ.contMDiff.continuous.comp continuous_snd).continuousOn.mul hu)
      (K := tsupport χ) hχ (fun _ _ x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul])
  have hf : Tendsto F (𝓝[>] s) (𝓝 (F s)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hs]
    exact (hF s ⟨le_rfl, hs.le⟩).mono Ioo_subset_Icc_self
  have ht : Tendsto (fun a => r - a) (𝓝[>] s) (𝓝 (r - s)) :=
    tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
  apply le_of_tendsto_of_tendsto (ht.mul_const (Real.exp (C * (r - s)) * -l))
    (((ht.const_mul C).rexp.mul_const (F r)).sub hf)
  filter_upwards [Ioo_mem_nhdsGT hs] with a ha
  have hh (v : ℝ) (h' : v ∈ Icc 0 (r - a)) : a + v ∈ Ioc s r :=
    ⟨ha.1.trans_le (le_add_of_nonneg_right h'.1), by linarith [h'.2]⟩
  obtain ⟨hi, heq⟩ := energy_ftc S hS isOpen_Ioo (Ioo_subset_Ico_self.trans hreg)
    V hv (-C) (a := a) (sub_pos.mpr ha.2)
    (fun v h' => ⟨(hh v h').1, (hh v h').2.trans_lt hr⟩) χ hχ
  have hle := integral_mono_ae (integrable_const (Real.exp (C * (r - s)) * -l)) hi (by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := r - a))]
      with v h'
    rw [neg_neg]
    have hm := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (h'.2.trans (sub_le_sub_left ha.1.le r)) hc)
    exact (mul_le_mul_of_nonpos_right hm (neg_nonpos.mpr hl)).trans
      (mul_le_mul_of_nonneg_left (h _ (hh v h')) (Real.exp_pos _).le))
  rw [heq, integral_const, timeMeasure_real_univ (sub_pos.mpr ha.2).le, smul_eq_mul] at hle
  simp only [neg_neg, add_sub_cancel, add_zero] at hle
  have hev (t : ℝ) (ht' : t ∈ Ioc s r) : F t = ∫ x, χ x * V t x ∂μ t :=
    integral_congr_ae (Eventually.of_forall fun x => congrArg (χ x * ·) (he t ht' x))
  rw [hev r ⟨hs, le_rfl⟩, hev a ⟨ha.1, ha.2.le⟩]
  exact hle

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma retention_endpoint (μ : Measure M) [IsFiniteMeasure μ] (w u : M → ℝ)
    {A N : ℝ} (hw : Continuous w) (hu : Continuous u)
    (hb : ∀ x, w x ∈ Icc 1 A) (hn : ∀ x, u x ∈ Icc 0 N)
    (χ : ℕ → Sc) (hχ : ∀ j x, χ j x ∈ Icc 0 1)
    (ht : ∀ x, Tendsto (fun j => χ j x) atTop (𝓝 1)) :
    let v := fun x => w x * u x
    (∫ x, u x ∂μ) ≤ (∫ x, v x ∂μ) ∧ (∫ x, v x ∂μ) ≤ A * (∫ x, u x ∂μ) ∧
    Tendsto (fun j => ∫ x, (χ j * χ j) x * v x ∂μ) atTop (𝓝 (∫ x, v x ∂μ)) := by
  intro v
  have hv (x : M) : |v x| ≤ A * N := by
    rw [abs_of_nonneg (mul_nonneg (zero_le_one.trans (hb x).1) (hn x).1)]
    exact mul_le_mul (hb x).2 (hn x).2 (hn x).1 (zero_le_one.trans ((hb x).1.trans (hb x).2))
  obtain ⟨hi, he⟩ := cut_limit μ v (hw.mul hu) (A * N) hv (fun j => χ j * χ j)
    (fun j x => ⟨mul_nonneg (hχ j x).1 (hχ j x).1,
      (mul_le_of_le_one_left (hχ j x).1 (hχ j x).2).trans (hχ j x).2⟩)
    (fun x => by
      have h := (ht x).mul (ht x)
      rw [one_mul] at h
      exact h)
  have hi' : Integrable u μ := (integrable_const N).mono' hu.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hn x).1]; exact (hn x).2)
  refine ⟨integral_mono hi' hi (fun x => le_mul_of_one_le_left (hn x).1 (hb x).1), ?_, he⟩
  rw [← integral_const_mul]
  exact integral_mono hi (hi'.const_mul A) (fun x =>
    mul_le_mul_of_nonneg_right (hb x).2 (hn x).1)

/-- Remove the cutoff after taking the continuous trace of its
localized integral. The bound for the test disappears in this order. -/
theorem native_retained_heat_mass (S : SolutionOn (I := I) (M := M) D) :
    nativeRetainedHeatMassContract S := by
  intro hS s r T A C hs hr ha hc g μ hreg hμ hν hl W hw hd hW U u N hn hu ht he hb
  obtain ⟨L, K, hL, hk, hf⟩ := hl
  let χ := logCut L
  have hχ := logCut_support L hk
  have hx (j : ℕ) (x : M) : χ j x ∈ Icc 0 1 :=
    (cutoff_spec j).2.2.1 _ (neg_nonpos.mpr (zero_le_one.trans (hL x)))
  have hv (x : M) : Tendsto (fun j => χ j x) atTop (𝓝 1) := tendsto_cutoff (-L x)
  have hA := zero_le_one.trans ha
  have h₁ := retention_endpoint (μ s) (W s) (U s) (W s).contMDiff.continuous
    (slice_cont hu ⟨le_rfl, hs.le⟩) (fun x => (hW s ⟨le_rfl, hs.le⟩ x).1)
      (hb s ⟨le_rfl, hs.le⟩) χ hx hv
  have h₂ := retention_endpoint (μ r) (W r) (U r) (W r).contMDiff.continuous
    (slice_cont hu ⟨hs.le, le_rfl⟩) (fun x => (hW r ⟨hs.le, le_rfl⟩ x).1)
      (hb r ⟨hs.le, le_rfl⟩) χ hx hv
  let E₀ := Real.exp (C * (r - s))
  have hlim : Tendsto (fun j : ℕ => 8 * A * N * |K| / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun j : ℕ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)
  have hz := (hlim.neg.const_mul E₀).const_mul (r - s)
  rw [neg_zero, mul_zero, mul_zero] at hz
  rw [mul_assoc]
  refine h₁.1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h₂.2.1 (Real.exp_pos _).le))
  apply sub_nonneg.mp
  refine le_of_tendsto_of_tendsto' hz ((h₂.2.2.const_mul E₀).sub h₁.2.2) ?_
  intro j
  refine retention_trace S hS hs hr hc (by positivity) hreg (fun t x => W t x * U t x)
    (fun t => W t * u t) (hw.mul hu) (hd.mul ht.1)
    (fun t h x => congrArg (W t x * ·) (he t h x)) (χ j * χ j) (hχ j).mul_right ?_
  intro t h
  have hh := hf (t - s) ⟨sub_nonneg.mpr h.1.le, sub_le_sub h.2 le_rfl⟩
  rw [add_sub_cancel] at hh
  refine retention_slice S hS hA hn ⟨h.1, h.2.trans_lt hr⟩ (Ioo_subset_Ico_self.trans hreg)
    W u hd ht (fun x => ?_) L j (hχ j) (hx j) hh (fun x =>
      (hW t (Ioc_subset_Icc_self h) x).2 (χ j) (hx j x))
  rw [← he t h x]
  exact hb t (Ioc_subset_Icc_self h) x

end DifferentialGeometry.PDE.RicciFlow
end
