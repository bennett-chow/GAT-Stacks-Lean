/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeConjugateSlab
import Mathlib.Geometry.Manifold.SmoothApprox

/-! # Coherence for continuous heat from smooth testing -/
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

/-- Apply fixed-pole coherence to any continuous heat with bounded continuous trace.
Only the evolutions on smooth data need to agree with the specified operator. -/
def nativeSmoothRowTestingContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (a s c T : ℝ) (ν : ℝ → Measure M) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    a ≤ s → s < c → c < T → nativeFixedPoleHeat a T ν P →
    (∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P) →
    ∀ (f : M →ᵇ ℝ) (V : ℝ → M → ℝ), nativeContinuousHeat S s T V → V s = f →
      (∫ x, V c x ∂ν c) = ∫ x, f x ∂ν s

private lemma testing_approx (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (f : M →ᵇ ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (g : M →ᵇ ℝ) (h : C^∞⟮I, M; ℝ⟯), (∀ x, g x = h x) ∧ ∀ x, |g x - f x| ≤ δ := by
  obtain ⟨h, he, _⟩ := Continuous.exists_contMDiff_approx I ⊤ f.continuous
    (continuous_const (y := δ)) (fun _ => hδ)
  have he' (x : M) : |h x - f x| ≤ δ := by simpa only [Real.dist_eq] using (he x).le
  have hb (x : M) : ‖h x‖ ≤ δ + ‖f‖ := by
    have ht := norm_sub_norm_le (h x) (f x)
    rw [Real.norm_eq_abs (h x - f x)] at ht
    exact (sub_le_iff_le_add.mp (ht.trans (he' x))).trans
      (add_le_add_right (f.norm_coe_le_norm x) δ)
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup h h.contMDiff.continuous _ hb,
    h, fun _ => rfl, he'⟩

private lemma testing_avg {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [IsProbabilityMeasure ν] {f g : X → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    {δ : ℝ} (hd : ∀ x, |f x - g x| ≤ δ) : |(∫ x, f x ∂ν) - ∫ x, g x ∂ν| ≤ δ := by
  rw [← integral_sub hf hg, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := δ) (ae_of_all _ fun x => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    exact hd x
  simp

variable {D : RealTimeInterval} {s c T : ℝ}

private lemma testing_close (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hc : s < c) (hT : c < T) {P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ}
    (hg : ∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P)
    (g : M →ᵇ ℝ) (h : C^∞⟮I, M; ℝ⟯) (he : ∀ x, g x = h x)
    {V : ℝ → M → ℝ} (hv : nativeContinuousHeat S s T V)
    {δ : ℝ} (hd : ∀ x, |g x - V s x| ≤ δ) : ∀ x, |P s c g x - V c x| ≤ δ := by
  obtain ⟨b, hb, hbt⟩ := exists_between hT
  obtain ⟨u, hu, huC, h0, hp, L, hL⟩ :=
    (hg b ⟨hc.trans hb, hbt⟩).2 s ⟨le_rfl, hc.trans hb⟩ g h he
  have hi : Ioo s b ⊆ Ioo s T := Ioo_subset_Ioo_right hbt.le
  have hj : Ico s b ⊆ Ico s T := Ico_subset_Ico_right hbt.le
  have hv' : nativeContinuousHeat S s b V := by
    obtain ⟨v, h, e⟩ := hv.2.1
    exact ⟨hv.1.mono (prod_mono_left hj), ⟨v, ⟨h.1.mono (prod_mono_left hi),
      fun t ht => h.2 t (hi ht)⟩, fun t ht => e t (hi ht)⟩, fun d hd => hv.2.2 d (hi hd)⟩
  have hu' : nativeContinuousHeat S s b (fun r x => u r x) :=
    ⟨huC.mono (prod_mono_left Ico_subset_Icc_self), ⟨u, ⟨hu.1.mono (prod_mono_left hi),
      fun t ht => hu.2 t (hi ht)⟩, fun _ _ _ => rfl⟩,
      fun d ht => ⟨L, fun t hr => hL t ⟨hr.1, hr.2.trans ht.2.le⟩⟩⟩
  have ht := native_continuous_heat_trace S hS s b fun d hd =>
    ⟨hj.trans (hg d (hi hd)).1.1, (hg d (hi hd)).1.2⟩
  let Y := fun r x => u r x + (-1) * V r x
  have hy : nativeContinuousHeat S s b Y := ((ht.2 _ hu').2.2 V hv').1 (-1)
  have h0' (x : M) : -δ ≤ Y s x ∧ Y s x ≤ δ := by
    simpa only [Y, h0, ← he, neg_one_mul, ← sub_eq_add_neg] using abs_le.mp (hd x)
  intro x
  rw [← hp c ⟨hc, hb.le⟩, abs_le]
  have lm := ((ht.2 _ (ht.1 (-δ))).2.2 _ hy).2 (fun y => (h0' y).1) c ⟨hc.le, hb⟩ x
  have um := ((ht.2 _ hy).2.2 _ (ht.1 δ)).2 (fun y => (h0' y).2) c ⟨hc.le, hb⟩ x
  simpa only [Y, neg_one_mul, ← sub_eq_add_neg] using And.intro lm um

/-- Smooth approximation controls the two probability integrals by the same error.
The actual heat path is fixed before any approximation is chosen. -/
theorem native_smooth_row_testing (S : SolutionOn (I := I) (M := M) D) :
    nativeSmoothRowTestingContract S := by
  intro hS a s c T ν P ha hc hT hν hg f V hv he
  have hs : s ∈ Ico a T := ⟨ha, hc.trans hT⟩
  have ht : c ∈ Ioo s T := ⟨hc, hT⟩
  have hμs := hν.1 s hs
  have hμc := hν.1 c ⟨ha.trans hc.le, hT⟩
  have hi : Integrable (V c) (ν c) := by
    obtain ⟨u, _, hu⟩ := hv.2.1
    obtain ⟨C, hC⟩ := hv.2.2 c ht
    have hcont : Continuous (V c) := by
      rw [funext (hu c ht)]
      exact (u c).contMDiff.continuous
    exact Integrable.of_bound hcont.aestronglyMeasurable C
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC c ⟨hc, le_rfl⟩ x)
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  refine le_antisymm ?_ (abs_nonneg _)
  by_contra! hpos
  let δ := |(∫ x, V c x ∂ν c) - ∫ x, f x ∂ν s| / 3
  obtain ⟨g, h, e, hd⟩ := testing_approx I f (show 0 < δ from div_pos hpos (by norm_num))
  have hb := testing_close S hS hc hT hg g h e hv (by rwa [he] : ∀ x, |g x - V s x| ≤ δ)
  have hf := testing_avg (g.integrable (ν s)) (f.integrable (ν s)) hd
  have hv' := testing_avg ((P s c g).integrable (ν c)) hi hb
  rw [hν.2 s hs c ht g, abs_sub_comm] at hv'
  have hle := (abs_sub_le _ _ _).trans (add_le_add hv' hf)
  unfold δ at hle
  linarith only [hle, hpos]

end DifferentialGeometry.PDE.RicciFlow
end
