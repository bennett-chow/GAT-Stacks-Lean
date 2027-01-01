/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingEuclidean

/-! # Finite smooth marked chart weights -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- One finite smooth partition with globally smooth coordinate extensions and
a positive collar about the entire closed support of each weight. -/
def nativeDiscMarkingWeightsContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) Y)
    (c : Y → OpenPartialHomeomorph Y E) (U : Y → Set E),
    (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Y) →
    (∀ p, p ∈ (c p).source ∧ IsOpen (U p) ∧ U p ⊆ (c p).target ∧ c p p ∈ U p) →
    let : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
    let : PseudoMetricSpace Y := h.toPseudoMetricSpace
    let : MetricSpace Y := MetricSpace.ofT0PseudoMetricSpace Y
    ∃ (l : ℕ) (p : Fin l → Y) (s : Fin l → ℝ) (w : Fin l → Y → ℝ) (χ : Fin l → Y → E),
      (∀ x, (∀ i, 0 ≤ w i x) ∧ (∑ i, w i x) = 1) ∧
      ∀ i, let y := p i
        0 < s i ∧ Metric.closedBall (c y y) (2 * s i) ⊆ U y ∧
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (w i) ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (χ i) ∧
        (∀ x, w i x ∈ Icc (0 : ℝ) 1) ∧
        ∃ δ J : ℝ, 0 < δ ∧ 0 ≤ J ∧ δ < s i / 2 ∧
          (∀ x b, |w i x - w i b| ≤ J * dist x b ∧ dist (χ i x) (χ i b) ≤ J * dist x b) ∧
          ∀ x ∈ tsupport (w i), ∀ b, dist x b ≤ δ →
            b ∈ (c y).source ∧ χ i b = c y b ∧ χ i b ∈ Metric.ball (c y y) (s i / 2)

open Metric DifferentialGeometry.Geometry

private theorem extend_coordinate {F Y : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (c : OpenPartialHomeomorph Y F) (K : Set Y)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ Y) (hK : IsClosed K) (hk : K ⊆ c.source) :
    ∃ χ : Y → F, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ χ ∧ ∀ᶠ x in 𝓝ˢ K, χ x = c x := by
  obtain ⟨a, h₀, h₁, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, F) c.open_source.isClosed_compl hK (disjoint_left.mpr fun _ hx hy => hx (hk hy))
    (n := ⊤)
  refine ⟨fun x => a x • c x, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ c.source
    · exact (a.contMDiff x).smul
        (contMDiffAt_of_mem_maximalAtlas (ComplexManifold.maximalAtlas_real hc) hx)
    · apply (contMDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
      filter_upwards [h₀.filter_mono (nhds_le_nhdsSet (show x ∈ c.sourceᶜ from hx))] with y hy
      exact (congrArg (fun r : ℝ => r • c y) hy).trans (zero_smul _ _)
  · filter_upwards [h₁] with x hx
    exact (congrArg (fun r : ℝ => r • c x) hx).trans (one_smul ℝ _)

private theorem weight_lip {F Y G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [FiniteDimensional ℂ F] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ConnectedSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (f : Y → G) (hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, G) ∞ f) :
    let : LocallyCompactSpace Y := Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, F)
    let : PseudoMetricSpace Y := h.toPseudoMetricSpace
    ∃ J : ℝ, 0 ≤ J ∧ ∀ x y, dist (f x) (f y) ≤ J * dist x y := by
  intro _ _
  obtain ⟨C, _, hC⟩ := exists_riemannian_lipschitz_of_contMDiff h (hf.of_le (by simp))
  have hl : LipschitzWith C f := hC
  exact ⟨C, C.coe_nonneg, fun x y => hl.dist_le_mul x y⟩

/-- Shrink each coordinate ball before forming the finite cover. Extend
the coordinates smoothly and only then take the common collar of a support. -/
theorem native_disc_marking_weights : nativeDiscMarkingWeightsContract := by
  intro E _ _ _ Y _ _ _ _ _ _ h c U hc hu _ _ _
  have hrad (p : Y) : ∃ s : ℝ, 0 < s ∧ closedBall (c p p) (2 * s) ⊆ U p := by
    obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.mem_iff.mp
      ((hu p).2.1.mem_nhds (hu p).2.2.2)
    exact ⟨r / 2, by positivity, by rwa [show 2 * (r / 2) = r by ring]⟩
  choose r hr hb using hrad
  let V := fun p => (c p).source ∩ c p ⁻¹' ball (c p p) (r p / 2)
  have ho (p) : IsOpen (V p) := (c p).isOpen_inter_preimage isOpen_ball
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V ho
    (fun x _ => mem_iUnion.mpr ⟨x, (hu x).1, mem_ball_self (half_pos (hr x))⟩)
  let e := (Fintype.equivFin t).symm
  let p := fun i => (e i).val
  have hcov : univ ⊆ ⋃ i, V (p i) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht hx)
    obtain ⟨i, hi⟩ := e.surjective ⟨y, hy⟩
    exact mem_iUnion.mpr ⟨i, by simpa only [p, hi] using hxy⟩
  obtain ⟨w, hw⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E)
    isClosed_univ (fun i => V (p i)) (fun i => ho _) hcov
  choose χ hχ heq using fun i => extend_coordinate (c (p i)) (tsupport (w i))
    (hc _) (isClosed_tsupport _) ((hw i).trans inter_subset_left)
  refine ⟨_, p, r ∘ p, fun i => w i, χ, ?_, ?_⟩
  · intro x
    refine ⟨fun i => w.nonneg i x, ?_⟩
    simpa only [finsum_eq_sum_of_fintype] using w.sum_eq_one (mem_univ x)
  intro i
  refine ⟨hr _, hb _, (w i).contMDiff, hχ i, fun x => ⟨w.nonneg i x, w.le_one i x⟩, ?_⟩
  obtain ⟨A, hA, ha⟩ := weight_lip h (w i) (w i).contMDiff
  obtain ⟨B, _, hb'⟩ := weight_lip h (χ i) (hχ i)
  have hmem : ∀ᶠ x in 𝓝ˢ (tsupport (w i)), x ∈ V (p i) ∧ χ i x = c (p i) x :=
    Filter.Eventually.and ((ho _).mem_nhdsSet.mpr (hw i)) (heq i)
  obtain ⟨a, ha', hinc⟩ := (hasBasis_nhdsSet_cthickening
    (isClosed_tsupport (w i)).isCompact).mem_iff.mp hmem
  have hp := hr (p i)
  refine ⟨min a (r (p i) / 4), max A B, by positivity, hA.trans (le_max_left _ _),
    (min_le_right _ _).trans_lt (by dsimp; linarith), ?_, ?_⟩
  · intro x b
    rw [← Real.dist_eq]
    exact ⟨(ha x b).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg),
      (hb' x b).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)⟩
  intro x hx b hbx
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hinc (mem_cthickening_of_dist_le b x a _ hx
    ((dist_comm b x).trans_le (hbx.trans (min_le_left _ _))))
  exact ⟨h₁, h₃, h₃.symm ▸ h₂⟩

end DifferentialGeometry.PDE.RicciFlow
end
