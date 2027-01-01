/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingAmbientTrace

/-! # Paired projective metrics by real polarization -/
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

/-- The squared lengths on all real directions for the original
projective metric and the ordinary interpolating metrics. -/
def nativeDiscQuadraticTrace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    {X : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X]
    (σ : Measure X) (S : Set X) (ι : X → Y) {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k))
    (o : Y) (n : ℕ) (t : ℝ) : Prop :=
  let N := EuclideanSpace ℂ (Fin (n + 1))
  ∃ C : ChartedSpace N S, letI : ChartedSpace N S := C
  ∃ H : IsManifold 𝓘(ℂ, N) ∞ S, letI : IsManifold 𝓘(ℂ, N) ∞ S := H
  ∃ K : SigmaCompactSpace S, letI : SigmaCompactSpace S := K
  letI : MeasurableSpace S := borel S
  ∃ (g : SmoothRiemannianMetric 𝓘(ℝ, N) S)
    (m : Fin (n + 1) → SmoothRiemannianMetric 𝓘(ℝ, N) S),
  let μ := riemannianVolumeMeasure 𝓘(ℝ, N) S g
  (∀ i, CanonicalKahlerPotential.IsKahler (m i)) ∧
  IsFiniteMeasure μ ∧ σ = μ.map Subtype.val ∧
  let j : S → Y := ι ∘ Subtype.val
  ContMDiff 𝓘(ℂ, N) 𝓘(ℂ, F) ∞ j ∧
  let w := V o
  let ξ := fun y => ‖inner ℂ w (V y)‖ ^ 2
  let c := 1 - t ^ 2
  let δ := fun x => 1 - c * ξ (j x)
  let a := fun x => 1 / δ x
  ∃ (d : ℕ) (P : EuclideanSpace ℂ (Fin k) → ℂ), ContDiff ℂ ∞ P ∧
    (∀ (r : ℂ) z, P (r • z) = r ^ d * P z) ∧
    (∀ x ∈ closure S, x ∈ S ↔ P (V (ι x)) ≠ 0) ∧
      ∀ᵐ x ∂μ,
        let A := EuclideanSpace ℂ (Fin k)
        ∃ (γ : N → S) (p : N), ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, N) ∞ γ p ∧ γ p = x ∧
          let G := j ∘ γ
          Function.Injective (mfderiv 𝓘(ℝ, N) 𝓘(ℝ, F) G p) ∧
          ∀ Z : N → A, ContDiffAt ℂ 2 Z p → Z p = V (j x) →
            (∀ᶠ y in 𝓝 p, (∃ r : ℂ, V (G y) = r • Z y) ∧ inner ℂ (Z p) (Z y) = 1) →
            let D := fderiv ℂ Z p
            ∀ u : N,
              let U := mfderiv 𝓘(ℝ, N) 𝓘(ℝ, N) γ p u
              g.inner (γ p) U U = ‖D u‖ ^ 2 ∧
              ∀ i : Fin (n + 1), (m i).inner (γ p) U U =
                (1 + i.val * a x) * ‖D u‖ ^ 2 - i.val * c / δ x ^ 2 * ‖inner ℂ (D u) w‖ ^ 2

/-- Polarization and the adapted complex frame determine both real
Gram matrices, including their common first complex line. -/
def nativeDiscMarkingQuadraticContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    (σ : Measure X) (S : Set X) (j : X → Y) {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k))
    (o : Y) (n : ℕ) (t : ℝ),
    nativeDiscQuadraticTrace (F := F) σ S j V o n t →
    nativeDiscAmbientTrace (F := F) σ S j V o n t

open private real_pairs from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPaired

section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℂ N]
variable {J : Type*} [AddCommGroup J] [Module ℝ J] [TopologicalSpace J]
variable {n : ℕ}
local notation "L" => Fin (n + 1) ⊕ Fin (n + 1)

private lemma quadratic_polar (B : J →L[ℝ] J →L[ℝ] ℝ) (T : N →L[ℝ] J)
    (hs : ∀ x y, B x y = B y x) (D : N →L[ℂ] F) (w : F) (a b : ℝ)
    (h : ∀ u, B (T u) (T u) = a * ‖D u‖ ^ 2 - b * ‖inner ℂ (D u) w‖ ^ 2) (u v : N) :
    letI : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
    B (T u) (T v) = a * inner ℝ (D u) (D v) -
      b * inner ℝ (inner ℂ w (D u)) (inner ℂ w (D v)) := by
  let : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
  have he := h (u + v)
  rw [_root_.map_add T, _root_.map_add B, _root_.add_apply, _root_.map_add,
    _root_.map_add, hs (T v) (T u), h, h, _root_.map_add,
    norm_inner_symm (D u) w, norm_inner_symm (D v) w, norm_inner_symm (D u + D v) w,
    inner_add_right, norm_add_sq_real, norm_add_sq_real] at he
  linarith only [he]

private lemma quadratic_component (z : Fin (n + 1) → ℂ) (hz : ∀ l : Fin n, z l.succ = 0) :
    let q := Sum.elim z (fun l => Complex.I • z l)
    let y : Fin (n + 1) → ℝ := Fin.cons (‖z 0‖ ^ 2) (fun _ => 0)
    ∀ l k : L, inner ℝ (q l) (q k) = if l = k then Sum.elim y y l else 0 := by
  intro q y l k
  have hne (i : Fin n) : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  have hI : inner ℝ (z 0) (Complex.I • z 0) = 0 := real_inner_I_smul_self ℂ _
  have hI' := (real_inner_comm (z 0) (Complex.I • z 0)).trans hI
  cases l with
  | inl i | inr i =>
    cases k with
    | inl j | inr j =>
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [q, Sum.elim_inl, Sum.elim_inr, hI, hI', real_inner_self_eq_norm_sq] <;>
        simp [y, hz, hne]

private lemma quadratic_gram (B : J →L[ℝ] J →L[ℝ] ℝ) (T : N →L[ℝ] J)
    (hs : ∀ x y, B x y = B y x) (D : N →L[ℂ] F) (w : F)
    (v : Fin (n + 1) → N) (hv : Orthonormal ℂ (D ∘ v))
    (hz : ∀ l : Fin n, inner ℂ (D (v l.succ)) w = 0) (a b : ℝ)
    (h : ∀ u, B (T u) (T u) = a * ‖D u‖ ^ 2 - b * ‖inner ℂ (D u) w‖ ^ 2) :
    let e := Sum.elim v (fun l => Complex.I • v l)
    let u : Fin (n + 1) → ℝ := Fin.cons (a - b * ‖inner ℂ (D (v 0)) w‖ ^ 2) (fun _ => a)
    ∀ l k : L, B (T (e l)) (T (e k)) = if l = k then Sum.elim u u l else 0 := by
  let : InnerProductSpace ℝ F := InnerProductSpace.rclikeToReal ℂ F
  intro e u l k
  have he : D ∘ e = Sum.elim (D ∘ v) (fun i => Complex.I • D (v i)) := by
    funext i
    cases i <;> simp [e]
  have ho : Orthonormal ℝ (D ∘ e) := by rw [he]; exact real_pairs _ hv
  rw [orthonormal_iff_ite] at ho
  let z := fun i => inner ℂ w (D (v i))
  have hzero (i : Fin n) : z i.succ = 0 := by
    rw [show z i.succ = inner ℂ w (D (v i.succ)) from rfl, ← inner_conj_symm, hz, _root_.map_zero]
  have hz' (i) : inner ℂ w (D (e i)) = Sum.elim z (fun j => Complex.I • z j) i := by
    cases i <;> simp [e, z]
  have h₁ := ho l k
  simp only [Function.comp_apply] at h₁
  rw [quadratic_polar B T hs D w a b h, h₁, hz', hz', quadratic_component z hzero]
  split
  · cases l with
    | inl i | inr i =>
      cases i using Fin.cases <;> simp [u, z, norm_inner_symm w (D (v 0))]
  · ring

end

private lemma quadratic_radial (c δ p i : ℝ) :
    (1 + i * (1 / δ)) - i * c / δ ^ 2 * p = 1 + i * ((δ - c * p) / δ ^ 2) := by
  by_cases hd : δ = 0
  · simp [hd]
  field_simp
  ring

/-- Recover both real Gram matrices on the same piece from the two
directional formulas without choosing a measurable frame. -/
theorem native_disc_marking_quadratic : nativeDiscMarkingQuadraticContract := by
  intro F _ _ Y _ _ X _ _ _ σ S j k V o n t ht
  obtain ⟨C, H, K, g, m, hm, hμ, he, hj, d, P, hP, hp, hb, hdir⟩ := ht
  refine ⟨C, H, K, g, m, hm, hμ, he, hj, d, P, hP, hp, hb, ?_⟩
  filter_upwards [hdir] with x hx
  obtain ⟨γ, p, hγ, hγp, hi, h⟩ := hx
  refine ⟨γ, p, hγ, hγp, hi, ?_⟩
  intro Z hz hz' hl D v hv hv' b i e T u r
  let c := 1 - t ^ 2
  let δ := 1 - c * ‖inner ℂ (V o) (V (j x.val))‖ ^ 2
  let a := 1 + i.val * (1 / δ)
  have h₀ := quadratic_gram (g.inner (γ p)) T (g.symm _) D (V o) v hv hv' 1 0
    (fun w => by simpa using! (h Z hz hz' hl w).1)
  have h₁ := quadratic_gram ((m i).inner (γ p)) T ((m i).symm _) D (V o) v hv hv'
    a (i.val * c / δ ^ 2) (fun w => (h Z hz hz' hl w).2 i)
  constructor
  · intro l k
    refine (h₀ l k).trans ?_
    cases l with
    | inl j | inr j => cases j using Fin.cases <;> simp
  · intro l k
    refine (h₁ l k).trans ?_
    dsimp only [r, u, a, b]
    rw [quadratic_radial]
    rfl

end DifferentialGeometry.PDE.RicciFlow
end
