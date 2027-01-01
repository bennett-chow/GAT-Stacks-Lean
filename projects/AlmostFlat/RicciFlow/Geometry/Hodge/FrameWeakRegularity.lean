/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameSourceRegularity
import RicciFlow.Geometry.Hodge.FrameWeakH2
import RicciFlow.Analysis.Elliptic.ScalarRegularityBootstrap
import DifferentialGeometry.Analysis.Sobolev.Manifold.Morrey.HigherOrder

/-!
# Higher regularity for actual full and constrained weak Hodge solutions

Forcing with chart Sobolev order m produces actual measured coefficients of
order m+2, with finite chart norm. Induction begins with the proved H2 gain,
uses the actual first-order source producer, and applies the domain-one scalar
resolvent regularity theorem. No intermediate smoothness or higher domain
membership of the unknown is an assumption.

The coefficient-mean-zero constrained problem is included by the proved finite
smooth forcing correction. All derivatives and measures belong to the stated
metric; the model remains an arbitrary finite-dimensional normed space.
These conclusions concern fixed smooth geometry, not estimates uniform under
collapse. Positive model dimension and positive form degree are retained.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure Analysis.Laplacian Analysis.Sobolev.Chart
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
  (D : CovariantDerivative I E (TangentSpace I))
  (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
  (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)

/-- A full weak Hodge solution gains two chart Sobolev orders over its actual forcing. -/
theorem coefficient_memWkpChart_add_two_of_hodge_weak {k m : ℕ}
    (F : FormL2 g (k + 1)) (u : FrameH1 g X (k + 1))
    (hF : ∀ v : Fin (k + 1) → ι, MemWkpChart (I := I) m 2
      (coefficientValueLp g X hframe horth (k + 1) v F : M → ℝ))
    (hu : ∀ β : DifferentialForm I M (k + 1),
      ⟪FrameH1.hodgeDifferential g D X hframe horth hD ht hT (k + 1) u,
        FrameH1.hodgeDifferential g D X hframe horth hD ht hT (k + 1)
          (toFrameH1 g X (k + 1) β)⟫_ℝ = ⟪F, toFormL2 g (k + 1) β⟫_ℝ)
    (v : Fin (k + 1) → ι) :
    And (MemWkpChart (I := I) (m + 2) 2
      (coefficientValueLp g X hframe horth (k + 1) v (FrameH1.value g X (k + 1) u) : M → ℝ))
      (wkpNormChart (I := I) (m + 2) 2
      (coefficientValueLp g X hframe horth (k + 1) v
        (FrameH1.value g X (k + 1) u) : M → ℝ) < ⊤) := by
  have hm : ∀ w : Fin (k + 1) → ι, MemWkpChart (I := I) (m + 2) 2
      (coefficientValueLp g X hframe horth (k + 1) w (FrameH1.value g X (k + 1) u) : M → ℝ) := by
    induction m with
    | zero => exact fun w =>
        (coefficient_memWkpChart_two_of_hodge_weak g X hframe horth D hD ht hT F u hu w).1
    | succ m ih =>
      have hprev := ih (fun w => (hF w).le_succ)
      intro w
      have hs := hodgeScalarResolventSource_memWkpChart g X hframe horth D hD ht hT F u hF hprev w
      have h := (ScalarRegularityBootstrap.resolvent_memWkpChart_add_two g (m + 1) _ hs).1
      rw [← coefficientH1_eq_resolvent_of_hodge_weak g X hframe horth D hD ht hT F u hu w,
        coefficientH1_value] at h
      exact h
  exact ⟨hm v, wkpNormChart_lt_top_of_memWkpChart (by norm_num) (hm v)⟩

omit [NeZero (Module.finrank ℝ E)] in
private theorem smooth_coefficient_mem {k m : ℕ} (α : DifferentialForm I M k) (v : Fin k → ι) :
    MemWkpChart (I := I) m 2
      (coefficientValueLp g X hframe horth k v (toFormL2 g k α) : M → ℝ) := by
  have he : (coefficientValueLp g X hframe horth k v (toFormL2 g k α) : M → ℝ) =ᵐ[
      riemannianVolumeMeasure I M g] formCoefficient X α v := by
    rw [coefficientValueLp_smooth, ← zeroFormL2ToLp_smooth]
    simpa only [LinearEquiv.apply_symm_apply] using
      zeroFormL2ToLp_smooth_ae g (zeroFormLinearEquiv.symm (formCoefficient X α v))
  apply (MemWkpChart_congr_chartPushed_ae (by norm_num) (fun a =>
    chartPushed_aeEq_of_ae_eq_riemannianMeasure g a (Lp.stronglyMeasurable _).measurable
      (formCoefficient X α v).contMDiff.continuous.measurable he)).mpr
  exact memWkpChart_of_contMDiff_k (by norm_num) m (formCoefficient X α v).contMDiff

/-- The constrained weak Hodge solution has the same two-order gain from the actual forcing. -/
theorem coefficient_memWkpChart_add_two_of_meanZero_hodge_weak {k m : ℕ}
    (F : FormL2 g (k + 1)) (u : meanZeroFrameH1 g X hframe horth (k + 1))
    (hF : ∀ v : Fin (k + 1) → ι, MemWkpChart (I := I) m 2
      (coefficientValueLp g X hframe horth (k + 1) v F : M → ℝ))
    (hu : ∀ w : meanZeroFrameH1 g X hframe horth (k + 1),
      meanZeroHodgeBilinear g D X hframe horth hD ht hT (k + 1) u w =
        ⟪F, FrameH1.value g X (k + 1) w⟫_ℝ)
    (v : Fin (k + 1) → ι) :
    And (MemWkpChart (I := I) (m + 2) 2
      (coefficientValueLp g X hframe horth (k + 1) v (FrameH1.value g X (k + 1) u) : M → ℝ))
      (wkpNormChart (I := I) (m + 2) 2
      (coefficientValueLp g X hframe horth (k + 1) v
        (FrameH1.value g X (k + 1) u) : M → ℝ) < ⊤) := by
  obtain ⟨a, ha⟩ := meanZero_hodgeWeakSolution_exists_smooth_correction
    g D X hframe horth hD ht hT F u hu
  let α := meanRepresenter g X (k + 1) a
  have hc (w : Fin (k + 1) → ι) : MemWkpChart (I := I) m 2
      (coefficientValueLp g X hframe horth (k + 1) w
        (F + toFormL2 g (k + 1) α) : M → ℝ) := by
    rw [map_add]
    apply (MemWkpChart_congr_chartPushed_ae (by norm_num) (fun b =>
      chartPushed_aeEq_of_ae_eq_riemannianMeasure g b (Lp.stronglyMeasurable _).measurable
        ((Lp.stronglyMeasurable _).measurable.add (Lp.stronglyMeasurable _).measurable)
        (Lp.coeFn_add _ _))).mpr
    exact MemWkpChart_add (by norm_num) (hF w) (smooth_coefficient_mem g X hframe horth α w)
  exact coefficient_memWkpChart_add_two_of_hodge_weak g X hframe horth D hD ht hT
    (F + toFormL2 g (k + 1) α) u hc (fun β => ha (toFrameH1 g X (k + 1) β)) v
end DifferentialGeometry.Geometry.Hodge.Frame
