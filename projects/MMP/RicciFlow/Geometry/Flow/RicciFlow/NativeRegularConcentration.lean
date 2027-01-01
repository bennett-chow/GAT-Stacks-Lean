/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeBumpRate

/-! # Concentration at a fixed regular pole -/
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

/-- Only the support of this particular trial needs to be regular.
Both the constant and the starting clock can depend on it. -/
def nativeBumpGeometry {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (T : ℝ) (O : Set M) : Prop :=
  ∀ h : C^∞⟮I, M; ℝ⟯, HasCompactSupport h → tsupport h ⊆ O →
    ∃ C a : ℝ, 0 ≤ C ∧ a < T ∧ ∀ r ∈ Ioo a T, ∀ x, -C ≤ ΔG (S.family.metric r) h x

/-- The rows have lag q. Continuity is required only at the one fixed pole. -/
def nativeRegularConcentrationContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  ∀ (T R B : ℝ) (O : Set M) (p : M) (ν : ℝ → Measure M) (f : M → ℝ),
    0 < R → 0 ≤ B → IsOpen O → p ∈ O → nativeBumpGeometry S T O →
    (∀ q ∈ Ioo 0 R, nativeBumpBound S (T - q) T p (ν q)) →
    ContinuousAt f p →
    (∀ q ∈ Ioo 0 R, AEStronglyMeasurable f (ν q) ∧ ∀ᵐ x ∂ν q, |f x| ≤ B) →
    Tendsto (fun q => ∫ x, f x ∂ν q) (𝓝[>] 0) (𝓝 (f p))

omit [SigmaCompactSpace M] in
/-- Put a single smooth cutoff inside the continuity neighborhood.
Only after fixing it do we shrink the lag to control its exterior mass. -/
theorem native_regular_concentration {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) :
    nativeRegularConcentrationContract S := by
  intro T R B O p ν f hR hB hO hp hg hb hf hm
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := half_pos hε
  obtain ⟨U, hu, ho, hy⟩ := mem_nhds_iff.mp
    (inter_mem (hO.mem_nhds hp) (hf (Metric.ball_mem_nhds (f p) he)))
  obtain ⟨χ, hχ, hs, ht, hh, heq⟩ :=
    DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact (I := I)
      isCompact_singleton ho (singleton_subset_iff.mpr hy)
  have h1 : χ p = 1 :=
    ((eventually_nhdsSet_iff_forall.mp heq) p (mem_singleton p)).self_of_nhds
  let h : C^∞⟮I, M; ℝ⟯ := ⟨χ, hχ⟩
  obtain ⟨C, a, hC, ha, hd⟩ := hg h hs (ht.trans (hu.trans inter_subset_left))
  let L := B + |f p|
  have hl : 0 ≤ L := add_nonneg hB (abs_nonneg _)
  have hz : Tendsto (fun q => L * (C * q)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hi' : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [mul_zero] using ((hi'.const_mul C).const_mul L)
  filter_upwards [Ioo_mem_nhdsGT hR, Ioo_mem_nhdsGT (sub_pos.mpr ha),
    hz.eventually (gt_mem_nhds he)] with q hq hqa hqe
  obtain ⟨hprob, hrate⟩ := hb q hq
  have hr : 1 - C * q ≤ ∫ x, χ x ∂ν q := by
    have hp' : h p = 1 := h1
    have h' := hrate h hs hh C hC
      (fun t ht' => hd t ⟨(lt_sub_comm.mp hqa.2).trans ht'.1, ht'.2⟩)
    rw [sub_sub_cancel, hp'] at h'
    exact h'
  obtain ⟨hfm, hfb⟩ := hm q hq
  have hi : Integrable f (ν q) := (integrable_const B).mono' hfm
    (by simpa only [Real.norm_eq_abs] using hfb)
  have hj : Integrable χ (ν q) :=
    (integrable_const (1 : ℝ)).mono' hχ.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hh x).1]
        exact (hh x).2)
  have hk : Integrable (fun x => L * (1 - χ x)) (ν q) :=
    ((integrable_const (1 : ℝ)).sub hj).const_mul L
  have H : (∀ᵐ x ∂ν q, ‖f x - f p‖ ≤ ε / 2 + L * (1 - χ x)) := by
    filter_upwards [hfb] with x hx
    by_cases hx' : x ∈ U
    · have hfx : dist (f x) (f p) < ε / 2 := (hu hx').2
      rw [dist_eq_norm] at hfx
      exact hfx.le.trans (le_add_of_nonneg_right (mul_nonneg hl (sub_nonneg.mpr (hh x).2)))
    have hx0 := image_eq_zero_of_notMem_tsupport (mt (@ht x) hx')
    rw [hx0, sub_zero, mul_one, Real.norm_eq_abs]
    exact (abs_sub _ _).trans ((add_le_add_left hx _).trans (le_add_of_nonneg_left he.le))
  have hbound := norm_integral_le_of_norm_le (g := fun x => ε / 2 + L * (1 - χ x))
    ((integrable_const (ε / 2)).add hk) H
  rw [integral_sub hi (integrable_const _), integral_add (integrable_const _) hk,
    integral_const_mul, integral_sub (integrable_const _) hj] at hbound
  simp only [integral_const, probReal_univ, one_smul] at hbound
  rw [dist_eq_norm]
  exact hbound.trans_lt ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (show 1 - (∫ x, χ x ∂ν q) ≤ C * q by linarith) hl)).trans_lt
      (by linarith only [hqe]))

end DifferentialGeometry.PDE.RicciFlow
end
