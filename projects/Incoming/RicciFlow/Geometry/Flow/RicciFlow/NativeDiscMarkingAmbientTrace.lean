/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingCofactor

/-! # Reference metric trace from the holomorphic inclusion -/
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

/-- A holomorphic inclusion and the frame values of the piece
metrics. No measurable cofactor trace is supplied. -/
def nativeDiscAmbientTrace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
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
            ∀ v : Fin (n + 1) → N, Orthonormal ℂ (D ∘ v) →
              (∀ l : Fin n, inner ℂ (D (v l.succ)) w = 0) →
              let b := (δ x - c * ‖inner ℂ (D (v 0)) w‖ ^ 2) / δ x ^ 2
              ∀ i : Fin (n + 1),
                let e := Sum.elim v (fun l => Complex.I • v l)
                let D₀ := mfderiv 𝓘(ℝ, N) 𝓘(ℝ, N) γ p
                let u : Fin (n + 1) → ℝ := Fin.cons (1 + i.val * b) (fun _ => 1 + i.val * a x)
                let r := Sum.elim u u
                (∀ l k, g.inner (γ p) (D₀ (e l)) (D₀ (e k)) =
                  if l = k then (1 : ℝ) else 0) ∧
                ∀ l k, (m i).inner (γ p) (D₀ (e l)) (D₀ (e k)) =
                  if l = k then r l else 0

/-- Compute the ambient trace using the pullback of the original
Kähler form and the volume ratio in the same paired frame. -/
def nativeDiscMarkingAmbientTraceContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {X : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] (σ : Measure X) (S : Set X)
    (j : X → Y) {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k)) (o : Y) (n : ℕ) (t : ℝ),
    CanonicalKahlerPotential.IsKahler h →
    nativeDiscAmbientTrace (F := F) σ S j V o n t → nativeDiscCofactorTrace h σ S j V o n t

open private cofactor_basis cofactor_volume cofactor_ortho cofactor_eval
  from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingCofactor
open private trace_eq_orthonormal_sum
  from RicciFlow.Analysis.Complex.CanonicalKahlerPotentialLaplacian
open private canonicalJ_in_preferred_coordinates
  from RicciFlow.Analysis.Complex.CanonicalRealTangentJMap

section PairedTrace

variable {d : ℕ}
local notation "N" => EuclideanSpace ℂ (Fin d)
local notation "I₀" => 𝓘(ℝ, EuclideanSpace ℂ (Fin d))

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℂ (Fin d)) S]
  [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin d)) ∞ S]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]

private lemma ambient_turn (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (hh : CanonicalKahlerPotential.IsKahler h) (G : N → Y) (p v : N)
    (hg : MDifferentiableAt 𝓘(ℂ, N) 𝓘(ℂ, F) G p) :
    pullbackMetricCoefficients h G p (Complex.I • v) (Complex.I • v) =
      pullbackMetricCoefficients h G p v v := by
  have he := canonicalRealTangentJ_mfderiv hg v
  erw [canonicalJ_in_preferred_coordinates (E := N) p v] at he
  rw [pullbackMetricCoefficients_apply, pullbackMetricCoefficients_apply, he, hh.1]

omit [T2Space S] [IsManifold 𝓘(ℂ, N) ∞ S] in
private lemma ambient_direction (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    (j : S → Y) (hj : ContMDiff 𝓘(ℂ, N) 𝓘(ℂ, F) ∞ j) (γ : N → S) (p v : N)
    (hγ : ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, N) ∞ γ p) (r : ℝ) (hr : 0 < r) :
    let w := (Real.sqrt r)⁻¹ • mfderiv I₀ I₀ γ p v
    SchwarzPotential.pullbackValue h j (γ p) w =
      pullbackMetricCoefficients h (j ∘ γ) p v v / r := by
  intro w
  have hd := mdifferentiableAt_real_of_complex (hγ.mdifferentiableAt (by simp))
  have hj' := (SchwarzPotential.contMDiff_real_of_complex hj).mdifferentiable (by simp)
  unfold SchwarzPotential.pullbackValue w
  rw [pullbackMetricCoefficients_apply, mfderiv_comp p (hj' _) hd]
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt hr.le, div_eq_inv_mul]
  rfl

omit [T2Space S] in
private lemma ambient_paired (m : SmoothRiemannianMetric I₀ S)
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) (hh : CanonicalKahlerPotential.IsKahler h)
    (j : S → Y) (hj : ContMDiff 𝓘(ℂ, N) 𝓘(ℂ, F) ∞ j)
    (γ : N → S) (p : N) (hγ : ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, N) ∞ γ p)
    (v : Fin d → N) (u : Fin d → ℝ) (hu : ∀ i, 0 < u i) :
    let V := Sum.elim v (fun l => Complex.I • v l)
    let e := fun l => mfderiv I₀ I₀ γ p (V l)
    let r := Sum.elim u u
    (∀ l k, m.inner (γ p) (e l) (e k) = if l = k then r l else 0) →
    MixedTrace.realTrace m (SchwarzPotential.pullbackForm h j hj) (γ p) =
      2 * ∑ i, pullbackMetricCoefficients h (j ∘ γ) p (v i) (v i) / u i := by
  intro V e r hm
  have hr (l) : 0 < r l := by cases l <;> exact hu _
  let w := fun l => (Real.sqrt (r l))⁻¹ • e l
  have ho := cofactor_ortho m (γ p) e r hr hm
  obtain ⟨a, b, hb⟩ := cofactor_basis m (γ p) w ho
  have hob (i j) : m.inner (γ p) (b i) (b j) = if i = j then (1 : ℝ) else 0 := by
    rw [hb, hb]
    simpa only [a.injective.eq_iff] using ho (a i) (a j)
  let α := SchwarzPotential.pullbackForm h j hj
  have hg := ((hj _).comp p hγ).mdifferentiableAt (by simp)
  have eq : MixedTrace.realTrace m α (γ p) =
      ∑ l, pullbackMetricCoefficients h (j ∘ γ) p (V l) (V l) / r l := by
    unfold MixedTrace.realTrace
    rw [trace_eq_orthonormal_sum m (γ p) b hob, ← Equiv.sum_comp a]
    apply Finset.sum_congr rfl
    intro i _
    rw [MixedTrace.inner_raisedEndomorphism, hb, SchwarzPotential.pullbackForm_twisted h j hj hh]
    exact ambient_direction h j hj γ p (V (a i)) hγ _ (hr _)
  rw [eq, Fintype.sum_sum_type, two_mul]
  simp only [V, r, Sum.elim_inl, Sum.elim_inr, ambient_turn h hh (j ∘ γ) p _ hg]

end PairedTrace

/-- Recover the reference cost as the normalized trace of the actual
ambient Kähler form with the same density as the scalar tests. -/
theorem native_disc_marking_ambienttrace : nativeDiscMarkingAmbientTraceContract := by
  intro F _ _ Y _ _ _ h X _ _ _ _ σ S j k V o n t hh ht
  obtain ⟨C, H, K, g, m, hm, hμ, he, hj, d, P, hP, hp, hb, hframe⟩ := ht
  let N := EuclideanSpace ℂ (Fin (n + 1))
  let J : S → Y := j ∘ Subtype.val
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  let α := SchwarzPotential.pullbackForm h J hj
  let R := fun (i : Fin (n + 1)) (x : S) =>
    riemannianVolumeDensity g (m i) x * MixedTrace.realTrace (m i) α x / (2 * (n + 1 : ℝ))
  refine ⟨C, H, K, g, m, hm, hμ, he, SchwarzPotential.contMDiff_real_of_complex hj,
    d, P, hP, hp, hb, R, ?_, ?_⟩
  · intro i
    have hc : Continuous (MixedTrace.realTrace (m i) α) := by
      have h₀ := (MixedTrace.contMDiff_complexTrace (m i) α).continuous
      convert h₀.mul (continuous_const (y := (2 : ℝ))) using 1
      funext x
      simp [MixedTrace.complexTrace]
    exact (((riemannianVolumeDensity_contMDiff g (m i)).continuous.mul hc).div_const
      (2 * (n + 1 : ℝ))).measurable
  filter_upwards [hframe] with x hx
  obtain ⟨γ, p, hγ, rfl, hi, hdiag⟩ := hx
  have hg : ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 (J ∘ γ) p :=
    ((hj _).comp p hγ).of_le (by simp)
  refine ⟨γ, p, hγ, rfl, hg, hi, ?_⟩
  intro Z hz hz' hl D v hv hv' b i z w
  obtain ⟨hg', hm'⟩ := hdiag Z hz hz' hl v hv hv' i
  refine ⟨hg', hm', ?_⟩
  let δ := 1 - (1 - t ^ 2) * ‖inner ℂ (V o) (V (J (γ p)))‖ ^ 2
  let A := 1 + i.val * (1 / δ)
  let B := 1 + i.val * b
  let u : Fin (n + 1) → ℝ := Fin.cons B (fun _ => A)
  let W := Sum.elim v (fun l => Complex.I • v l)
  let e := fun l => mfderiv 𝓘(ℝ, N) 𝓘(ℝ, N) γ p (W l)
  obtain ⟨hu, hvol⟩ := cofactor_volume g (m i) (γ p) e u hg' hm'
  have htr := ambient_paired (m i) h hh J hj γ p hγ v u hu hm'
  unfold R α
  rw [hvol, htr]
  exact cofactor_eval A B (fun l => pullbackMetricCoefficients h (J ∘ γ) p (v l) (v l)) hu

end DifferentialGeometry.PDE.RicciFlow
end
