/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameProjectedCoercivity
import RicciFlow.Geometry.Hodge.FrameStrongEquation
/-!
# Actual smooth forcing and regularity of the projected correction

The projected Q d / delta pairing differs from the ordinary Hodge pairing by
the genuine smooth forcing delta Pi d(u). For a stationary correction to a
smooth initial form, the ordinary source is delta Pi d(eta) - Delta(initial).
The proved constrained regularity theorem therefore yields a smooth form in
the original H1 class and the exact strong equation
Delta(eta) = delta Pi d(eta) + p, with an actual finite D-parallel multiplier p.
No multiplier is discarded and no regularity of the weak unknown is assumed.
-/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Integral.Measure
private theorem inner_complement {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (K : Submodule ℝ V) [K.HasOrthogonalProjection] (x y : V) :
    ⟪x - K.starProjection x, y - K.starProjection y⟫_ℝ =
      ⟪x, y⟫_ℝ - ⟪K.starProjection x, y⟫_ℝ := by
  have hxy := K.inner_starProjection_left_eq_right x y
  have hxx : ⟪K.starProjection x, K.starProjection y⟫_ℝ =
      ⟪K.starProjection x, y⟫_ℝ := by
    rw [← K.inner_starProjection_left_eq_right]
    rw [Submodule.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem x)]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hxx, ← hxy]
  ring
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (g : SmoothRiemannianMetric I M)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (hD : ∀ i x, D (X i) x = 0) {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, orderedTorsionNorm g D X x ≤ t)


private theorem hodge_inner_projected {k : ℕ} (u v : FrameH1 g X k) :
    ⟪FrameH1.hodgeDifferential g D X hframe horth hD ht hT k u,
      FrameH1.hodgeDifferential g D X hframe horth hD ht hT k v⟫_ℝ =
      ⟪FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT k u,
        FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT k v⟫_ℝ +
      ⟪frameMeanProjectionL2 g X hframe horth (k + 1)
        (FormH1.d g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k u)),
        FormH1.d g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k v)⟫_ℝ := by
  let du := FormH1.d g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k u)
  let dv := FormH1.d g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k v)
  let cu := FormH1.delta g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k u)
  let cv := FormH1.delta g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k v)
  let K := constantFrameFormsL2 g X hframe horth (k + 1)
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪du, dv⟫_ℝ + ⟪cu, cv⟫_ℝ =
    (⟪du - K.starProjection du, dv - K.starProjection dv⟫_ℝ + ⟪cu, cv⟫_ℝ) +
      ⟪K.starProjection du, dv⟫_ℝ
  rw [inner_complement]
  ring

private theorem inner_d_smooth {k : ℕ} (u : FrameH1 g X k)
    (β : DifferentialForm I M (k + 1)) :
    ⟪FormH1.d g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k u),
      toFormL2 g (k + 1) β⟫_ℝ =
      ⟪FrameH1.value g X k u, toFormL2 g k (codifferential g β)⟫_ℝ := by
  refine (toFrameH1_denseRange g X k).induction ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨α, rfl⟩
  rw [frameH1EquivFormH1_apply_smooth, FormH1.d_toFormH1, FrameH1.value_toFrameH1,
    toFormL2_inner, toFormL2_inner]
  exact l2Pairing_adjoint_pair g k α β

private theorem hodge_inner_left_smooth {k : ℕ} (omega : DifferentialForm I M k)
    (v : FrameH1 g X k) :
    ⟪FrameH1.hodgeDifferential g D X hframe horth hD ht hT k (toFrameH1 g X k omega),
      FrameH1.hodgeDifferential g D X hframe horth hD ht hT k v⟫_ℝ =
      ⟪toFormL2 g k (hodgeLaplacian g k omega), FrameH1.value g X k v⟫_ℝ := by
  refine (toFrameH1_denseRange g X k).induction ?_
    (isClosed_eq (by fun_prop) (by fun_prop)) v
  rintro _ ⟨β, rfl⟩
  rw [FrameH1.hodgeDifferential_inner_right_smooth,
    FrameH1.value_toFrameH1]
  change ⟪FormH1.d g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k
    (toFrameH1 g X k omega)), toFormL2 g (k + 1) (exteriorDerivative β)⟫_ℝ +
    ⟪FormH1.delta g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k
    (toFrameH1 g X k omega)), toFormL2 g (k - 1) (codifferentialInDegree g k β)⟫_ℝ = _
  rw [frameH1EquivFormH1_apply_smooth, FormH1.d_toFormH1, FormH1.delta_toFormH1,
    toFormL2_inner, toFormL2_inner, toFormL2_inner, l2Pairing_hodgeLaplacian]

/-- The exact ordinary energy removed by projection has an actual smooth forcing representative. -/
theorem FrameH1.projectedHodgeDifferential_inner {k : ℕ} (u v : FrameH1 g X k) :
    ⟪projectedHodgeDifferential g D X hframe horth hD ht hT k u,
      projectedHodgeDifferential g D X hframe horth hD ht hT k v⟫_ℝ =
      ⟪hodgeDifferential g D X hframe horth hD ht hT k u,
        hodgeDifferential g D X hframe horth hD ht hT k v⟫_ℝ -
      ⟪toFormL2 g k (codifferential g (frameMeanProjection g X hframe horth (k + 1)
          (FormH1.d g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k u)))),
        value g X k v⟫_ℝ := by
  let dU : FormL2 g (k + 1) := FormH1.d g k
    (frameH1EquivFormH1 g D X hframe horth hD ht hT k u)
  let z : DifferentialForm I M (k + 1) := frameMeanProjection g X hframe horth (k + 1) dU
  have hz : toFormL2 g (k + 1) z = frameMeanProjectionL2 g X hframe horth (k + 1) dU :=
    toFormL2_frameMeanProjection g X hframe horth (k := k + 1) dU
  have hgreen :
      ⟪frameMeanProjectionL2 g X hframe horth (k + 1) dU,
        FormH1.d g k (frameH1EquivFormH1 g D X hframe horth hD ht hT k v)⟫_ℝ =
      ⟪toFormL2 g k (codifferential g z), value g X k v⟫_ℝ := by
    rw [← hz, real_inner_comm, inner_d_smooth, real_inner_comm]
  have hp := hodge_inner_projected g D X hframe horth hD ht hT u v
  rw [hgreen] at hp
  exact eq_sub_of_add_eq hp.symm

/-- The actual smooth source produced by the projected stationary equation. -/
def projectedCorrectionForcing {k : ℕ} (omega : DifferentialForm I M (k + 1))
    (u : FrameH1 g X (k + 1)) : DifferentialForm I M (k + 1) :=
  codifferential g (frameMeanProjection g X hframe horth (k + 2)
    (FormH1.d g (k + 1) (frameH1EquivFormH1 g D X hframe horth hD ht hT (k + 1)
      (toFrameH1 g X (k + 1) omega + (u : FrameH1 g X (k + 1)))))) - hodgeLaplacian g (k + 1) omega

/-- The projected equation gives the ordinary constrained weak equation with its actual source. -/
theorem projectedCorrection_forcing_weak {k : ℕ} (omega : DifferentialForm I M (k + 1))
    (u : meanZeroFrameH1 g X hframe horth (k + 1))
    (hu : ∀ w : meanZeroFrameH1 g X hframe horth (k + 1),
      ⟪FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT (k + 1)
          (toFrameH1 g X (k + 1) omega + (u : FrameH1 g X (k + 1))),
        FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT (k + 1) w⟫_ℝ = 0)
    (w : meanZeroFrameH1 g X hframe horth (k + 1)) :
    meanZeroHodgeBilinear g D X hframe horth hD ht hT (k + 1) u w =
      ⟪toFormL2 g (k + 1) (projectedCorrectionForcing g D X hframe horth hD ht hT omega u),
        FrameH1.value g X (k + 1) w⟫_ℝ := by
  have hp := FrameH1.projectedHodgeDifferential_inner g D X hframe horth hD ht hT
    (toFrameH1 g X (k + 1) omega + (u : FrameH1 g X (k + 1))) w
  rw [hu w, map_add, inner_add_left, hodge_inner_left_smooth] at hp
  rw [meanZeroHodgeBilinear_apply]
  unfold projectedCorrectionForcing
  rw [map_sub, inner_sub_left]
  linarith

/-- An actual projected weak correction has a smooth strong representative and a finite
parallel multiplier in its projected Euler equation. -/
theorem exists_smooth_projectedCorrection_strong [NeZero (Module.finrank ℝ E)] {k : ℕ}
    (omega : DifferentialForm I M (k + 1))
    (u : meanZeroFrameH1 g X hframe horth (k + 1))
    (hu : ∀ w : meanZeroFrameH1 g X hframe horth (k + 1),
      ⟪FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT (k + 1)
          (toFrameH1 g X (k + 1) omega + (u : FrameH1 g X (k + 1))),
        FrameH1.projectedHodgeDifferential g D X hframe horth hD ht hT (k + 1) w⟫_ℝ = 0) :
    ∃ α : DifferentialForm I M (k + 1), ∃ a : PiLp 2 (fun _ : Fin (k + 1) → ι => ℝ),
      And (toFrameH1 g X (k + 1) α = u)
        (And (hodgeLaplacian g (k + 1) (omega + α) =
          codifferential g (frameMeanProjection g X hframe horth (k + 2)
            (toFormL2 g (k + 2) (exteriorDerivative (omega + α)))) +
              meanRepresenter g X (k + 1) a)
          (∀ x, D.alternating (k + 1) (meanRepresenter g X (k + 1) a) x = 0)) := by
  obtain ⟨α, a, hα, he, ha⟩ := exists_smooth_strong_solution_of_meanZero_hodge_weak
    g D X hframe horth hD ht hT
    (projectedCorrectionForcing g D X hframe horth hD ht hT omega u) u
    (projectedCorrection_forcing_weak g D X hframe horth hD ht hT omega u hu)
  refine ⟨α, a, hα, ?_, ha⟩
  have hF : projectedCorrectionForcing g D X hframe horth hD ht hT omega u =
      codifferential g (frameMeanProjection g X hframe horth (k + 2)
        (toFormL2 g (k + 2) (exteriorDerivative (omega + α)))) -
          hodgeLaplacian g (k + 1) omega := by
    have heta : toFrameH1 g X (k + 1) omega + (u : FrameH1 g X (k + 1)) =
        toFrameH1 g X (k + 1) (omega + α) := by rw [map_add, hα]
    unfold projectedCorrectionForcing
    rw [heta, frameH1EquivFormH1_apply_smooth, FormH1.d_toFormH1]
  rw [map_add, he, hF]
  abel

end DifferentialGeometry.Geometry.Hodge.Frame
