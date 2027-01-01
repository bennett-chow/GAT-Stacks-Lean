/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceDisc

/-! # Local retraction from selected equations -/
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

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- The selected equations have full differential rank at the center.
Control the other equations only on the kernel of the selected differential
along the selected zero set. -/
def nativeDiscPieceSystem {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    (S : Set N) (x : N) : Prop :=
  ∃ (k m : ℕ) (F : N → (Fin k → ℂ)) (Q : N → (Fin m → ℂ)) (C : ℝ),
    ContDiffAt ℂ 2 F x ∧ ContDiffAt ℂ 2 Q x ∧ Function.Surjective (fderiv ℂ F x) ∧
    ∀ᶠ y in 𝓝 x, (y ∈ S ↔ F y = 0 ∧ Q y = 0) ∧
      (F y = 0 → ∀ v, fderiv ℂ F y v = 0 →
        ‖fderiv ℂ Q y v‖ ≤ C * ‖Q y‖ * ‖v‖)

/-- Solve the selected equations in the given ambient chart and
derive the residual estimate before solving the remaining equations. -/
def nativeDiscPieceSystemContract : Prop :=
  ∀ {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N] [FiniteDimensional ℂ N]
    (S : Set N) (x : N), x ∈ S → nativeDiscPieceSystem S x → nativeDiscPieceResidual S x

private lemma selected_retract {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
    [FiniteDimensional ℂ N] {k : ℕ} (F : N → (Fin k → ℂ)) (x : N) (hx : F x = 0)
    (hf : ContDiffAt ℂ 2 F x) (hs : Function.Surjective (fderiv ℂ F x)) :
    ∃ g : N → N, ContDiffAt ℂ 2 g x ∧ g x = x ∧
      ∀ᶠ y in 𝓝 x, F (g y) = 0 ∧ (F y = 0 → g y = y) := by
  let : CompleteSpace N := FiniteDimensional.complete ℂ N
  let A := fderiv ℂ F x
  obtain ⟨L, hL⟩ := ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hs
  have hA (v) : A (L v) = v := hL v
  let P := fun y => y - L (A y)
  let H := fun y => P y + L (F y)
  have hP : ContDiff ℂ 2 P :=
    contDiff_id.sub (L.contDiff.comp A.contDiff)
  have hH : ContDiffAt ℂ 2 H x := hP.contDiffAt.add (L.contDiff.contDiffAt.comp x hf)
  have hD : HasFDerivAt H ((ContinuousLinearEquiv.refl ℂ N) : N →L[ℂ] N) x := by
    have h₀ := (hasFDerivAt_id (𝕜 := ℂ) x).sub
      (L.hasFDerivAt.comp x A.hasFDerivAt)
    have h₁ := h₀.add (L.hasFDerivAt.comp x (hf.differentiableAt (by decide)).hasFDerivAt)
    simp only [A, sub_add_cancel] at h₁
    exact h₁
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by decide
  let e := hH.toOpenPartialHomeomorph H hD hn
  have he : (e : N → N) = H := rfl
  have hpx : P x = H x := by simp [H, hx]
  have hi : ContDiffAt ℂ 2 e.symm (P x) := by
    rw [hpx]
    exact hH.to_localInverse hD hn
  have he₀ : x ∈ e.source := hH.mem_toOpenPartialHomeomorph_source hD hn
  have he₁ : P x ∈ e.target := hpx ▸ e.map_source he₀
  have ha (y) : A (H y) = F y := by simp [H, P, map_add, map_sub, hA]
  have hb (y) : A (P y) = 0 := by simp [P, map_sub, hA]
  refine ⟨e.symm ∘ P, hi.comp x hP.contDiffAt, ?_, ?_⟩
  · rw [Function.comp_apply, hpx, ← he, e.left_inv he₀]
  filter_upwards [e.open_source.mem_nhds he₀,
    hP.continuous.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds he₁)] with y hy hy'
  change P y ∈ e.target at hy'
  simp only [Function.comp_apply]
  constructor
  · rw [← ha, ← he, e.right_inv hy', hb]
  intro h
  rw [show P y = H y by simp [H, h], ← he, e.left_inv hy]

/-- Pull the remaining equations back to the retraction. Differentiate
the identically zero selected equations before applying the bound. -/
theorem native_disc_piece_system : nativeDiscPieceSystemContract := by
  intro N _ _ _ S x hx h
  obtain ⟨k, m, F, Q, C, hf, hq, hs, he⟩ := h
  obtain ⟨hfx, hqx⟩ := he.self_of_nhds.1.mp hx
  obtain ⟨g, hg, hgx, hgf⟩ := selected_retract F x hfx hf hs
  let B := ‖fderiv ℂ g x‖ + 1
  have hb : 0 < B := by unfold B; positivity
  have hd : ∀ᶠ y in 𝓝 x, ‖fderiv ℂ g y‖ < B :=
    (hg.fderiv_right (m := 1) (by decide)).continuousAt.norm.eventually
      (gt_mem_nhds (by unfold B; exact lt_add_one _))
  have ht : Tendsto g (𝓝 x) (𝓝 x) := by
    simpa only [hgx] using hg.continuousAt.tendsto
  refine ⟨g, m, Q ∘ g, |C| * B, hgx, by rw [Function.comp_apply, hgx, hqx], ?_, ?_⟩
  · filter_upwards [he.filter_mono nhdsWithin_le_nhds, hgf.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with y hy hfy hy'
    exact hfy.2 (hy.1.mp hy').1
  have hz : F ∘ g =ᶠ[𝓝 x] fun _ => 0 := hgf.mono fun _ h' => h'.1
  filter_upwards [hg.eventually (by decide), hd, ht.eventually he, hz.eventuallyEq_nhds,
    ht.eventually (hf.eventually (by decide)), ht.eventually (hq.eventually (by decide))]
    with y hgy hby hey hzy hfy hqy
  have dg := hgy.differentiableAt (by decide)
  have df := hfy.differentiableAt (by decide)
  have dq := hqy.differentiableAt (by decide)
  refine ⟨hgy, dq.comp y dg, ?_, fun h' => hey.1.mpr ⟨hzy.self_of_nhds, h'⟩⟩
  have h₀ : (fderiv ℂ F (g y)).comp (fderiv ℂ g y) = 0 := by
    rw [← fderiv_comp y df dg, hzy.fderiv_eq]
    exact (hasFDerivAt_const (𝕜 := ℂ) _ _).fderiv
  rw [fderiv_comp y dq dg]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hv : fderiv ℂ F (g y) (fderiv ℂ g y v) = 0 :=
    DFunLike.congr_fun h₀ v
  refine (hey.2 hzy.self_of_nhds _ hv).trans ?_
  calc
    _ ≤ |C| * ‖Q (g y)‖ * (B * ‖v‖) := mul_le_mul
      (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
      ((fderiv ℂ g y).le_of_opNorm_le hby.le v) (norm_nonneg _) (by positivity)
    _ = _ := by simp only [Function.comp_apply]; ring

end DifferentialGeometry.PDE.RicciFlow
end
