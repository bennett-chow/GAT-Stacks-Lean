/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameSmoothRegularity
import RicciFlow.Geometry.Hodge.Laplacian

/-!
# Actual strong equations for the completed Hodge solutions

Smooth reconstruction preserves the original covariant H1 element. The actual
Green identity then turns the full variational equation into the pointwise
geometric Hodge equation. The coefficient-mean-zero constrained problem retains
its genuine finite smooth correction, whose induced D derivative is zero.
No regularity or correction of the unknown is assumed.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] [T2Space M] [CompactSpace M] [I.Boundaryless]
variable (g : SmoothRiemannianMetric I M)
  (D : CovariantDerivative I E (TangentSpace I))
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
  (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
  (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)

private theorem hodge_inner_smooth {k : ℕ} (α β : DifferentialForm I M k) :
    ⟪FrameH1.hodgeDifferential g D X hframe horth hD ht hT k (toFrameH1 g X k α),
      FrameH1.hodgeDifferential g D X hframe horth hD ht hT k (toFrameH1 g X k β)⟫_ℝ =
      l2Pairing g k (hodgeLaplacian g k α) β := by
  rw [WithLp.prod_inner_apply, l2Pairing_hodgeLaplacian]
  change ⟪FormH1.d g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k (toFrameH1 g X k α)),
    FormH1.d g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k (toFrameH1 g X k β))⟫_ℝ +
    ⟪FormH1.delta g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k (toFrameH1 g X k α)),
    FormH1.delta g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k (toFrameH1 g X k β))⟫_ℝ = _
  rw [frameH1EquivFormH1_apply_smooth, frameH1EquivFormH1_apply_smooth,
    FormH1.d_toFormH1, FormH1.d_toFormH1, FormH1.delta_toFormH1, FormH1.delta_toFormH1,
    toFormL2_inner, toFormL2_inner]

/-- A full actual weak solution with smooth forcing is the same H1 element as a strong solution. -/
theorem exists_smooth_strong_solution_of_hodge_weak [NeZero (Module.finrank ℝ E)] {k : ℕ}
    (F : DifferentialForm I M (k + 1)) (u : FrameH1 g X (k + 1))
    (hu : ∀ β : DifferentialForm I M (k + 1),
      ⟪FrameH1.hodgeDifferential g D X hframe horth hD ht hT (k + 1) u,
        FrameH1.hodgeDifferential g D X hframe horth hD ht hT (k + 1)
          (toFrameH1 g X (k + 1) β)⟫_ℝ =
        ⟪toFormL2 g (k + 1) F, toFormL2 g (k + 1) β⟫_ℝ) :
    ∃ α : DifferentialForm I M (k + 1),
      And (toFrameH1 g X (k + 1) α = u) (hodgeLaplacian g (k + 1) α = F) := by
  obtain ⟨α, hα⟩ := exists_smooth_form_of_hodge_weak g X hframe horth D hD ht hT F u hu
  refine ⟨α, hα, (hodgeLaplacian_eq_iff_pairing g α F).mpr ?_⟩
  intro β
  have h := hu β
  rw [← hα, hodge_inner_smooth, toFormL2_inner] at h
  rwa [← l2Pairing_hodgeLaplacian]

/-- A constrained actual weak solution satisfies the strong equation with its finite
parallel correction. -/
theorem exists_smooth_strong_solution_of_meanZero_hodge_weak [NeZero (Module.finrank ℝ E)]
    {k : ℕ} (F : DifferentialForm I M (k + 1))
    (u : meanZeroFrameH1 g X hframe horth (k + 1))
    (hu : ∀ w : meanZeroFrameH1 g X hframe horth (k + 1),
      meanZeroHodgeBilinear g D X hframe horth hD ht hT (k + 1) u w =
        ⟪toFormL2 g (k + 1) F, FrameH1.value g X (k + 1) w⟫_ℝ) :
    ∃ α : DifferentialForm I M (k + 1), ∃ a : PiLp 2 (fun _ : Fin (k + 1) → ι => ℝ),
      And (toFrameH1 g X (k + 1) α = u)
        (And (hodgeLaplacian g (k + 1) α = F + meanRepresenter g X (k + 1) a)
          (∀ x, D.alternating (k + 1) (meanRepresenter g X (k + 1) a) x = 0)) := by
  obtain ⟨a, ha⟩ := meanZero_hodgeWeakSolution_exists_smooth_correction
    g D X hframe horth hD ht hT (toFormL2 g (k + 1) F) u hu
  have hfull (β : DifferentialForm I M (k + 1)) :
      ⟪FrameH1.hodgeDifferential g D X hframe horth hD ht hT (k + 1) u,
        FrameH1.hodgeDifferential g D X hframe horth hD ht hT (k + 1)
          (toFrameH1 g X (k + 1) β)⟫_ℝ =
        ⟪toFormL2 g (k + 1) (F + meanRepresenter g X (k + 1) a),
          toFormL2 g (k + 1) β⟫_ℝ := by
    simpa only [map_add, FrameH1.value_toFrameH1] using ha (toFrameH1 g X (k + 1) β)
  obtain ⟨α, hα, he⟩ := exists_smooth_strong_solution_of_hodge_weak
    g D X hframe horth hD ht hT (F + meanRepresenter g X (k + 1) a) u hfull
  exact ⟨α, a, hα, he, alternating_meanRepresenter_eq_zero g D X hframe horth hD (k + 1) a⟩
end DifferentialGeometry.Geometry.Hodge.Frame
