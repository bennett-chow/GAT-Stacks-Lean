/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarH1Lattice
import RicciFlow.Analysis.Sobolev.ScalarH1WeakCompactness
import RicciFlow.Analysis.Sobolev.ScalarH1CutoffRecovery
import DifferentialGeometry.Topology.Manifold.RegularNeighborhood
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! # Order ideal property of the native scalar zero-boundary H1 domain -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma compact_cutoff (U : TopologicalSpace.Opens M) {K : Set M}
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧ ∀ x ∈ K, χ x = 1 := by
  obtain ⟨f, r, _, _, _, _, _, _, hL, hKL, hLU, _⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_compact_regular_superlevel_between
      (I := I) hK U.isOpen hKU
  obtain ⟨χ, hχ, _, hχs, hχK⟩ :=
    exists_contMDiff_support_eq_eq_one_iff (n := ⊤) I isOpen_interior hK.isClosed hKL
  have hs : tsupport χ ⊆ {x | r ≤ f x} := by
    rw [tsupport, hχs]
    exact closure_minimal interior_subset hL.isClosed
  exact ⟨χ, hχ, hL.of_isClosed_subset (isClosed_tsupport χ) hs,
    hs.trans hLU, fun x hx => (hχK x).mp hx⟩

private lemma min_core_relative (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (a : TensorH1Compl g 0 0)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ scalarH1ToL2 g a x)
    (S : SmoothCcTensorH1 g 0 0)
    (hS : tsupport (TensorRSField.scalar0 S.toCcTensor.toSection) ⊆ U) :
    scalarH1Min g a (scalarH1PosPart g (smoothToTensorH1Compl g 0 0 S)) ∈
      scalarRelativeFormDomain g (U : Set M) := by
  let f := TensorRSField.scalar0 S.toCcTensor.toSection
  obtain ⟨χ, hχ, hχc, hχU, hχK⟩ := compact_cutoff (I := I) U
    (SmoothCcTensor.scalar0_hasCompactSupport g S.toCcTensor) hS
  let w := scalarH1Min g a (scalarH1PosPart g (smoothToTensorH1Compl g 0 0 S))
  have hcore : (fun x => scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 S) x)
      =ᵐ[riemannianVolumeMeasure I M g] f := by
    rw [scalarH1ToL2_smoothToTensorH1Compl]
    exact (SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2).coeFn_toLp
  have heq : scalarH1CompactMul g χ hχ hχc w = w := by
    apply scalarH1ToL2_injective g
    apply Lp.ext
    filter_upwards [scalarH1CompactMul_scalar g χ hχ hχc w,
      scalarH1Min_scalar g a (scalarH1PosPart g (smoothToTensorH1Compl g 0 0 S)),
      scalarH1PosPart_scalar g (smoothToTensorH1Compl g 0 0 S), hcore, ha]
      with x hmul hmin hpos hf ha'
    rw [hmul]
    by_cases hx : x ∈ tsupport f
    · rw [hχK x hx, one_mul]
    · have hf0 : f x = 0 := image_eq_zero_of_notMem_tsupport hx
      change scalarH1ToL2 g w x = _ at hmin
      rw [hmin, hpos, hf, hf0, max_self, min_eq_right ha', mul_zero]
  change w ∈ scalarRelativeFormDomain g (U : Set M)
  rw [← heq]
  exact scalarH1CompactMul_mem_relative g χ hχ hχc U hχU w

private lemma min_pos_norm (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) :
    ‖scalarH1Min g a (scalarH1PosPart g b)‖ ≤ ‖a‖ + ‖b‖ := by
  have he := scalarH1Lattice_norm g a (scalarH1PosPart g b)
  have hb := scalarH1Parts_norm g b
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  nlinarith [sq_nonneg ‖scalarH1Max g a (scalarH1PosPart g b)‖,
    sq_nonneg ‖scalarH1NegPart g b‖, mul_nonneg (norm_nonneg a) (norm_nonneg b)]

private lemma min_pos_error {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |min a (max c 0) - a| ≤ |c - b| := by
  by_cases hc : 0 ≤ c
  · rw [max_eq_left hc]
    by_cases hac : a ≤ c
    · rw [min_eq_left hac, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_right (le_of_not_ge hac), abs_of_nonpos (by linarith)]
      linarith [neg_le_abs (c - b)]
  · rw [max_eq_right (le_of_not_ge hc), min_eq_right ha, zero_sub, abs_neg,
      abs_of_nonneg ha]
    linarith [neg_le_abs (c - b)]

private lemma min_pos_L2_error (g : SmoothRiemannianMetric I M)
    (a b c : TensorH1Compl g 0 0)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ scalarH1ToL2 g a x)
    (hab : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      scalarH1ToL2 g a x ≤ scalarH1ToL2 g b x) :
    ‖scalarH1ToL2 g (scalarH1Min g a (scalarH1PosPart g c)) - scalarH1ToL2 g a‖ ≤
      ‖scalarH1ToL2 g c - scalarH1ToL2 g b‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (scalarH1ToL2 g (scalarH1Min g a (scalarH1PosPart g c)))
      (scalarH1ToL2 g a), Lp.coeFn_sub (scalarH1ToL2 g c) (scalarH1ToL2 g b),
    scalarH1Min_scalar g a (scalarH1PosPart g c), scalarH1PosPart_scalar g c, ha, hab]
    with x hleft hright hmin hpos ha' hab'
  simpa only [hleft, hright, Pi.sub_apply, hmin, hpos, Real.norm_eq_abs] using
    min_pos_error ha' hab'

private lemma relative_weak_closed (g : SmoothRiemannianMetric I M) (U : Set M)
    (s : ℕ → TensorH1Compl g 0 0) (a : TensorH1Compl g 0 0)
    (hs : ∀ n, s n ∈ scalarRelativeFormDomain g U)
    (hw : ∀ l : TensorH1Compl g 0 0 →L[ℝ] ℝ,
      Tendsto (fun n => l (s n)) atTop (𝓝 (l a))) :
    a ∈ scalarRelativeFormDomain g U := by
  let P := scalarRelativeFormDomain g U
  change a ∈ P
  rw [← P.orthogonal_orthogonal]
  apply (Pᗮ.mem_orthogonal a).mpr
  intro z hz
  have he (n : ℕ) : ⟪z, s n⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (hs n) hz
  have ht := hw (innerSL ℝ z)
  simp only [innerSL_apply_apply, he] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- Nonnegative native H1 elements dominated by a relative element are relative. -/
theorem scalarRelativeFormDomain_order_ideal (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) (a b : TensorH1Compl g 0 0) :
    (∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ scalarH1ToL2 g a x) →
    (∀ᵐ x ∂riemannianVolumeMeasure I M g, scalarH1ToL2 g a x ≤ scalarH1ToL2 g b x) →
    b ∈ scalarRelativeFormDomain g (U : Set M) →
    a ∈ scalarRelativeFormDomain g (U : Set M) := by
  intro ha hab hb
  classical
  rw [← SetLike.mem_coe, scalarRelativeFormDomain_coe] at hb
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp hb
  choose f hf hfc hU he using hs
  let S := fun n => (⟨SmoothCcTensor.ofScalar g (f n) (hf n) (hfc n)⟩ :
    SmoothCcTensorH1 g 0 0)
  let b' := fun n => smoothToTensorH1Compl g 0 0 (S n)
  have hblim : Tendsto b' atTop (𝓝 b) := by
    convert hlim using 1
    exact funext (fun n => (he n).symm)
  let w := fun n => scalarH1Min g a (scalarH1PosPart g (b' n))
  have hwrel (n : ℕ) : w n ∈ scalarRelativeFormDomain g (U : Set M) := by
    apply min_core_relative g U a ha (S n)
    simpa only [S, SmoothCcTensor.scalar0_ofScalar] using hU n
  obtain ⟨R, hR0, hR⟩ := (Metric.isBounded_range_of_tendsto b' hblim).exists_pos_norm_le
  have hwbound (n : ℕ) : ‖w n‖ ≤ ‖a‖ + R :=
    (min_pos_norm g a (b' n)).trans (add_le_add le_rfl (hR _ (mem_range_self n)))
  have hL2 : Tendsto (fun n => scalarH1ToL2 g (w n)) atTop (𝓝 (scalarH1ToL2 g a)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hbn := tendsto_iff_norm_sub_tendsto_zero.mp
      (((scalarH1ToL2 g).continuous.tendsto b).comp hblim)
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun n => min_pos_L2_error g a b (b' n) ha hab) hbn
  obtain ⟨a', φ, _, hclass, _, hweak, _⟩ :=
    scalarH1_weak_subsequence_of_tendsto_L2 g w (scalarH1ToL2 g a)
      ⟨‖a‖ + R, add_nonneg (norm_nonneg _) hR0.le⟩ hwbound hL2
  have hea : a' = a := scalarH1ToL2_injective g hclass
  subst a'
  exact relative_weak_closed g U (fun n => w (φ n)) a (fun n => hwrel (φ n)) hweak

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
