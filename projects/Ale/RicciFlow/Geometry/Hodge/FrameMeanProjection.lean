/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameMeanRepresenters
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Actual finite-mode projections for the frame Hodge problem

The adjoint of the actual coefficient-integral map has finite-dimensional range
and explicit smooth coframe-wedge representatives. Its Hilbert orthogonal
projection therefore has a unique smooth representative and its complement is
exactly the coefficient-mean-zero space. For a parallel frame, every projected
representative is parallel. No unrestricted coefficient array is identified
with an alternating form, and no connectedness or positive volume is required.
On a disconnected manifold these are the globally constant coframe modes;
no claim is made here that they exhaust all parallel sections.
-/
noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : SmoothRiemannianMetric I M)
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)

/-- Actual finite-dimensional smooth coframe-constant modes in geometric L2. -/
def constantFrameFormsL2 (k : ℕ) : Submodule ℝ (FormL2 g k) :=
  (coefficientIntegralsL2 g X hframe horth k).adjoint.range

instance constantFrameFormsL2.finiteDimensional (k : ℕ) :
    FiniteDimensional ℝ (constantFrameFormsL2 g X hframe horth k) := by
  unfold constantFrameFormsL2
  infer_instance

/-- The actual orthogonal projection onto coframe-constant modes. -/
def frameMeanProjectionL2 (k : ℕ) : FormL2 g k →L[ℝ] FormL2 g k :=
  (constantFrameFormsL2 g X hframe horth k).starProjection

/-- The actual complementary projection used in the projected variational energy. -/
def frameMeanComplementL2 (k : ℕ) : FormL2 g k →L[ℝ] FormL2 g k :=
  ContinuousLinearMap.id ℝ _ - frameMeanProjectionL2 g X hframe horth k

/-- The complement is exactly the coefficient-integral zero space. -/
theorem constantFrameFormsL2_orthogonal (k : ℕ) :
    (constantFrameFormsL2 g X hframe horth k)ᗮ =
      (coefficientIntegralsL2 g X hframe horth k).ker := by
  simp only [constantFrameFormsL2, ContinuousLinearMap.orthogonal_range,
    ContinuousLinearMap.adjoint_adjoint]

/-- Projection zero is precisely vanishing of every actual coefficient integral. -/
theorem frameMeanProjectionL2_eq_zero_iff {k : ℕ} (u : FormL2 g k) :
    frameMeanProjectionL2 g X hframe horth k u = 0 ↔
      coefficientIntegralsL2 g X hframe horth k u = 0 := by
  change u ∈ (frameMeanProjectionL2 g X hframe horth k).ker ↔ _
  rw [frameMeanProjectionL2, Submodule.ker_starProjection, constantFrameFormsL2_orthogonal]
  rfl

/-- Every projected L2 element is represented by an explicit smooth synthesis. -/
theorem frameMeanProjectionL2_exists_smooth {k : ℕ} (u : FormL2 g k) :
    ∃ a : PiLp 2 (fun _ : Fin k → ι => ℝ),
      toFormL2 g k (meanRepresenter g X k a) = frameMeanProjectionL2 g X hframe horth k u := by
  obtain ⟨a, ha⟩ := (constantFrameFormsL2 g X hframe horth k).starProjection_apply_mem u
  refine ⟨a, ?_⟩
  rw [← coefficientIntegralsL2_adjoint g X hframe horth]
  exact ha

/-- The smooth representative of the actual orthogonal projection. -/
def frameMeanProjection (k : ℕ) : FormL2 g k →ₗ[ℝ] DifferentialForm I M k where
  toFun u := meanRepresenter g X k
    (frameMeanProjectionL2_exists_smooth g X hframe horth u).choose
  map_add' u v := by
    apply toFormL2_injective g k
    apply (frameMeanProjectionL2_exists_smooth g X hframe horth (u + v)).choose_spec.trans
    simp only [map_add,
      (frameMeanProjectionL2_exists_smooth g X hframe horth u).choose_spec,
      (frameMeanProjectionL2_exists_smooth g X hframe horth v).choose_spec]
  map_smul' c u := by
    apply toFormL2_injective g k
    apply (frameMeanProjectionL2_exists_smooth g X hframe horth (c • u)).choose_spec.trans
    simp only [map_smul, RingHom.id_apply,
      (frameMeanProjectionL2_exists_smooth g X hframe horth u).choose_spec]

/-- The smooth synthesis represents the actual Hilbert orthogonal projection exactly. -/
theorem toFormL2_frameMeanProjection {k : ℕ} (u : FormL2 g k) :
    toFormL2 g k (frameMeanProjection g X hframe horth k u) =
      frameMeanProjectionL2 g X hframe horth k u :=
  (frameMeanProjectionL2_exists_smooth g X hframe horth u).choose_spec

/-- Its induced covariant derivative vanishes for a parallel frame. -/
theorem alternating_frameMeanProjection_eq_zero
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hD : ∀ i x, D (X i) x = 0) {k : ℕ} (u : FormL2 g k) (x : M) :
    D.alternating k (frameMeanProjection g X hframe horth k u) x = 0 :=
  alternating_meanRepresenter_eq_zero g D X hframe horth hD k _ x

end DifferentialGeometry.Geometry.Hodge.Frame
