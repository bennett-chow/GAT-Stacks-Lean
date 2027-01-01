/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeTerminalCore
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceImmersion

/-! # Intrinsic metric error on compact subsets of the terminal open -/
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

open DifferentialGeometry.Geometry

/-- Transfer the chart rate to the metric tensor norm in the
terminal metric on compact sets of the same open manifold. -/
def nativeDiscTensorLimitContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [T2Space Y] [SigmaCompactSpace Y]
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) Y) (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (σ T : ℝ), σ < T →
    (∀ x : Y, let q := chartAt F x
      ∀ V : Set F, IsCompact V → V ⊆ q.target →
        ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ z ∈ V,
          ‖pullbackMetricCoefficients h q.symm z -
            pullbackMetricCoefficients (g t) q.symm z‖ ≤ B * (T - t)) →
    ∀ K : Set Y, IsCompact K →
      let e := fun t x => metricTensorErrorNorm (I := 𝓘(ℝ, F))
        (Tensor0SBundle.metricTensorField (g t)) h x
      (∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ x ∈ K, e t x ≤ B * (T - t)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] T, ∀ x ∈ K, e t x ≤ ε

open Tensor0SBundle

omit [T2Space M] [SigmaCompactSpace M] in
private lemma tensor_chart_error (h g : SmoothRiemannianMetric II M)
    (q : OpenPartialHomeomorph M E) (z : E)
    (hs : Function.Surjective (mfderiv II II q.symm z)) {R b : ℝ}
    (hr : 0 ≤ R) (hb : 0 ≤ b)
    (hl : ∀ u : E, ‖u‖ ^ 2 ≤ R * pullbackMetricCoefficients h q.symm z u u)
    (he : ‖pullbackMetricCoefficients h q.symm z -
      pullbackMetricCoefficients g q.symm z‖ ≤ b) :
    metricTensorErrorNorm (I := II) (metricTensorField g) h (q.symm z) ≤
      Real.sqrt (Fintype.card (Fin 2 → Fin (Module.finrank ℝ E)) : ℝ) * (R * b) := by
  have hpair (v w : TangentSpace II (q.symm z))
      (hv : h.inner _ v v = 1) (hw : h.inner _ w w = 1) :
      |g.inner _ v w - h.inner _ v w| ≤ R * b := by
    obtain ⟨u, rfl⟩ := hs v
    obtain ⟨a, rfl⟩ := hs w
    have hu : ‖u‖ ^ 2 ≤ R := (hl u).trans_eq
      ((congrArg (R * ·) hv).trans (mul_one R))
    have ha : ‖a‖ ^ 2 ≤ R := (hl a).trans_eq
      ((congrArg (R * ·) hw).trans (mul_one R))
    have hp : ‖u‖ * ‖a‖ ≤ R := by nlinarith [sq_nonneg (‖u‖ - ‖a‖)]
    let C := pullbackMetricCoefficients h q.symm z - pullbackMetricCoefficients g q.symm z
    rw [abs_sub_comm]
    change |C u a| ≤ R * b
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ‖C‖ * ‖u‖ * ‖a‖ := C.le_opNorm₂ _ _
      _ ≤ R * b := by rw [mul_assoc, mul_comm R]; exact mul_le_mul he hp (by positivity) hb
  obtain ⟨e, ho⟩ := exists_orthonormal_basis (I := II) h (q.symm z)
  have hi := metricInverseInBasis_identity_of_orthonormal (I := II) h e ho
  apply sqrt_normSq0S_le_card_of_component_bound (I := II) h (q.symm z) 2 e hi
    _ (R * b) (mul_nonneg hr hb)
  intro slots
  simp only [component0S, _root_.sub_apply, metricTensorField_apply]
  exact hpair _ _ (by simp [ho]) (by simp [ho])

/-- Use a compact neighborhood in each chart, form one rate constant
by compact induction and then take the terminal limit from the left. -/
theorem native_disc_tensor_limit : nativeDiscTensorLimitContract := by
  intro F _ _ _ Y _ _ _ _ _ g h σ T hσ hc K hk e
  let P := fun V : Set Y => ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ico σ T, ∀ y ∈ V, e t y ≤ B * (T - t)
  have hK : P K := by
    refine hk.induction_on (p := P) ⟨0, le_rfl, by simp⟩ ?_ ?_ ?_
    · rintro s u hsu ⟨B, hb, hB⟩
      exact ⟨B, hb, fun t ht y hy => hB t ht y (hsu hy)⟩
    · rintro s u ⟨A, ha, hA⟩ ⟨B, hb, hB⟩
      refine ⟨max A B, ha.trans (le_max_left _ _), ?_⟩
      intro t ht y hy
      have hn := sub_nonneg.mpr ht.2.le
      rcases hy with hy | hy
      · exact (hA t ht y hy).trans (mul_le_mul_of_nonneg_right (le_max_left A B) hn)
      exact (hB t ht y hy).trans (mul_le_mul_of_nonneg_right (le_max_right A B) hn)
    intro x _
    let q := chartAt F x
    have hx : x ∈ q.source := mem_chart_source F x
    obtain ⟨V, hv, hi, hu⟩ := exists_compact_subset q.open_target (q.map_source hx)
    obtain ⟨B, hb, hB⟩ := hc x V hv hu
    obtain ⟨R, hr, hR⟩ := native_disc_local_orders h x V 1 1 hv hu one_pos one_pos
    have hr₀ := zero_le_one.trans hr
    have hlow := hR h (by intros; simp)
    have hd := (native_disc_pullback_metric h q
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, F)) (n := ∞) x)).1
    let d := Real.sqrt (Fintype.card (Fin 2 → Fin (Module.finrank ℝ F)) : ℝ)
    refine ⟨q.source ∩ q ⁻¹' V, mem_nhdsWithin_of_mem_nhds
      (inter_mem (q.open_source.mem_nhds hx)
        ((q.continuousAt hx) (mem_interior_iff_mem_nhds.mp hi))),
      d * (R * B), mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hr₀ hb), ?_⟩
    rintro t ht y ⟨hy, hy'⟩
    have hp := tensor_chart_error h (g t) q (q y) (hd.symm.mfderiv_bijective (q.map_source hy)).2
      hr₀ (mul_nonneg hb (sub_nonneg.mpr ht.2.le)) (fun u => (hlow (q y) hy' u).1)
      (hB t ht (q y) hy')
    rw [q.left_inv hy] at hp
    rw [mul_assoc, mul_assoc]
    exact hp
  refine ⟨hK, ?_⟩
  obtain ⟨B, _, hB⟩ := hK
  intro ε hε
  have ht : Tendsto (fun t => B * (T - t)) (𝓝[<] T) (𝓝 0) := by
    simpa using ((show ContinuousAt (fun t => B * (T - t)) T by fun_prop).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio T)))
  filter_upwards [ht.eventually (gt_mem_nhds hε), self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hσ)] with t h₁ h₂ h₃
  exact fun x hx => (hB t ⟨le_of_lt h₃, h₂⟩ x hx).trans (le_of_lt h₁)

end DifferentialGeometry.PDE.RicciFlow
end
