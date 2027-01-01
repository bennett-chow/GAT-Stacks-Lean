/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRegular

/-! # Finite projections on the principal pieces of the resolution -/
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

/-- Finitely many projections control every parameter differential
near the missing point and have uniformly bounded transverse counts. -/
def nativeDiscMarkingProjections {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S U : Set E) (x : E) : Prop :=
  S ⊆ U ∧ IsOpen U ∧ x ∈ U ∧
    ∃ (j m N : ℕ) (p : Fin m → E → EuclideanSpace ℂ (Fin j)),
      let D := EuclideanSpace ℂ (Fin j)
      0 < j ∧ (∀ z ∈ S, nativeDiscMarkingPatch S z j) ∧
      (∀ i, ContDiffAt ℂ 2 (p i) x) ∧
      (∀ᶠ z in 𝓝 x, ∀ A : D →L[ℂ] E, Function.Injective A →
        ∃ i, ∀ v, ‖A v‖ ≤ 2 * ‖fderiv ℂ (p i) z (A v)‖) ∧
      ∀ i (b : D) (B : Set E), B ⊆ S →
        (∀ z ∈ B, p i z = b ∧
          ∃ G : D → E, G 0 = z ∧ DifferentiableAt ℂ G 0 ∧ (∀ᶠ a in 𝓝 0, G a ∈ S) ∧
            Function.Surjective (fderiv ℂ (p i ∘ G) 0)) →
        B.Finite ∧ B.ncard ≤ N

/-- Select a finite family before the choice of center or tangent space. -/
def nativeDiscMarkingProjectionContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (S U : Set E) (x : E), nativeDiscMarkingArea S U x → nativeDiscMarkingProjections S U x

section Projection

variable {D V N : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup N] [InnerProductSpace ℂ N]
  [FiniteDimensional ℂ D] [FiniteDimensional ℂ V] [FiniteDimensional ℂ N]

omit [FiniteDimensional ℂ N] in
private lemma isometric_parameters (A : D →L[ℂ] N) (hi : Function.Injective A) :
    ∃ R : D ≃L[ℂ] D, ∀ v, ‖A (R v)‖ = ‖v‖ := by
  let f := A.toLinearMap
  obtain ⟨b⟩ := (f.normDet_ne_zero_tfae.out 5 4).mp hi
  let e := (stdOrthonormalBasis ℂ D).equiv b (Equiv.refl _)
  let R := (e.toLinearEquiv.trans (LinearEquiv.ofInjective f hi).symm).toContinuousLinearEquiv
  refine ⟨R, fun v => ?_⟩
  have he : A (R v) = (e v).val := LinearEquiv.ofInjective_symm_apply f (h := hi) (e v)
  rw [he]
  exact e.norm_map v

private lemma finite_projections (D : Type*) [NormedAddCommGroup D] [InnerProductSpace ℂ D]
    [FiniteDimensional ℂ D] (B : N →L[ℂ] V) (hi : Function.Injective B) :
    ∃ (m : ℕ) (p : Fin m → V →L[ℂ] D), ∀ᶠ T in 𝓝 B, ∀ A : D →L[ℂ] N,
      Function.Injective A → ∃ i, ∀ v, ‖A v‖ ≤ 2 * ‖p i (T (A v))‖ := by
  classical
  let : ProperSpace (D →L[ℂ] N) := FiniteDimensional.proper ℂ _
  let K := Metric.closedBall (0 : D →L[ℂ] N) 1 ∩ {A | ∀ v, ‖A v‖ = ‖v‖}
  have hk : IsCompact K := by
    refine (isCompact_closedBall _ _).inter_right ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq
      (continuous_id.clm_apply continuous_const).norm continuous_const
  let F := fun (L : V →L[ℂ] D) (T : N →L[ℂ] V) (A : D →L[ℂ] N) =>
    ‖ContinuousLinearMap.id ℂ D - L.comp (T.comp A)‖
  let U := fun L => {A | F L B A < 1 / 2}
  have ho (L) : IsOpen (U L) := by
    apply isOpen_lt _ continuous_const
    unfold F
    fun_prop
  have hcov : K ⊆ ⋃ L, U L := by
    intro A ha
    have hin : Function.Injective A := by
      intro x y he
      exact sub_eq_zero.mp (norm_eq_zero.mp (by rw [← ha.2, map_sub, he, sub_self, norm_zero]))
    obtain ⟨g, hg⟩ := (B.comp A).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (hi.comp hin))
    let L := g.toContinuousLinearMap
    have hL : L.comp (B.comp A) = ContinuousLinearMap.id ℂ D :=
      ContinuousLinearMap.ext fun v => DFunLike.congr_fun hg v
    refine mem_iUnion.mpr ⟨L, ?_⟩
    change F L B A < 1 / 2
    simp [F, hL]
  obtain ⟨t, ht⟩ := hk.elim_finite_subcover U ho hcov
  let e := t.equivFin
  let p := fun i => (e.symm i).val
  have ht' : ∀ᶠ T in 𝓝 B, ∀ A ∈ K, ∃ i, F (p i) T A < 1 / 2 := by
    apply hk.eventually_forall_of_forall_eventually
    intro A ha
    obtain ⟨L, hL, h⟩ := mem_iUnion₂.mp (ht ha)
    let i := e ⟨L, hL⟩
    have he : p i = L := by simp [p, i]
    have hc : Continuous (fun z : (N →L[ℂ] V) × (D →L[ℂ] N) => F L z.1 z.2) := by
      unfold F
      fun_prop
    change F L B A < 1 / 2 at h
    have hnear : ∀ᶠ z in 𝓝 (B, A), F L z.1 z.2 < 1 / 2 :=
      (hc.continuousAt (x := (B, A))).eventually (gt_mem_nhds h)
    filter_upwards [hnear] with z hz
    exact ⟨i, by rwa [he]⟩
  refine ⟨t.card, p, ?_⟩
  filter_upwards [ht'] with T hT
  intro A ha
  obtain ⟨R, hR⟩ := isometric_parameters A ha
  let C := A.comp R.toContinuousLinearMap
  have hc : C ∈ K := by
    refine ⟨?_, hR⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact C.opNorm_le_bound zero_le_one fun v => by rw [one_mul]; exact (hR v).le
  obtain ⟨i, hi'⟩ := hT C hc
  refine ⟨i, ?_⟩
  intro v
  obtain ⟨w, rfl⟩ := R.surjective v
  have h : ‖w - p i (T (A (R w)))‖ ≤ 1 / 2 * ‖w‖ :=
    (ContinuousLinearMap.id ℂ D - (p i).comp (T.comp C)).le_of_opNorm_le hi'.le w
  rw [hR]
  linarith [norm_sub_norm_le w (p i (T (A (R w))))]

end Projection

/-- Push the finite frame cover through the actual normalized
map. A fixed linear equivalence changes the target for counting. -/
theorem native_disc_marking_projection : nativeDiscMarkingProjectionContract := by
  intro E _ _ _ S U x h
  obtain ⟨hs, ho, hx, n, j, w, N, hj, hp, hw, hi, hcount⟩ := h
  let D := EuclideanSpace ℂ (Fin j)
  obtain ⟨m, P, hP⟩ := finite_projections D (fderiv ℂ w x) hi
  let p := fun i => P i ∘ w
  refine ⟨hs, ho, hx, j, m, N, p, hj, hp, ?_, ?_, ?_⟩
  · exact fun i => (P i).contDiff.contDiffAt.comp x (hw.of_le (by simp))
  · have hd := (hw.fderiv_right (m := 1) (by simp)).continuousAt
    have hw' : ContDiffAt ℂ 2 w x := hw.of_le (by simp)
    filter_upwards [hd.eventually hP, hw'.eventually (by decide)] with z hz hdz
    intro A ha
    obtain ⟨i, hi'⟩ := hz A ha
    refine ⟨i, fun v => ?_⟩
    unfold p
    rw [fderiv_comp z (P i).differentiableAt (hdz.differentiableAt (by decide)),
      (P i).hasFDerivAt.fderiv]
    exact hi' v
  intro i b B hB h
  let e := EuclideanSpace.equiv (Fin j) ℂ
  refine hcount (e.toContinuousLinearMap.comp (P i)) (e b) B hB ?_
  intro z hz
  obtain ⟨he, G, hG, hg, hmem, hsur⟩ := h z hz
  refine ⟨congrArg e he, G, hG, hg, hmem, ?_⟩
  have hd : DifferentiableAt ℂ (p i ∘ G) 0 := by
    by_contra hn
    rw [fderiv_zero_of_not_differentiableAt hn] at hsur
    have : Nonempty (Fin j) := ⟨⟨0, hj⟩⟩
    obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℂ (Fin j))
    obtain ⟨a, ha⟩ := hsur v
    exact hv ha.symm
  change Function.Surjective (fderiv ℂ (e ∘ (p i ∘ G)) 0)
  rw [fderiv_comp _ e.differentiableAt hd, e.hasFDerivAt.fderiv]
  exact e.surjective.comp hsur

end DifferentialGeometry.PDE.RicciFlow
end
