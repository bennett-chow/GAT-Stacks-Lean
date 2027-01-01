/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingGreenForm

/-! # Physical Laplacians and volume ratios in the paired frame -/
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

/-- On the smooth piece, the two metrics are diagonal on the paired
real frame. No Laplacian or density identity is assumed. -/
def nativeDiscCofactorTrace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {X : Type*} [TopologicalSpace X]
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
  ContMDiff 𝓘(ℝ, N) 𝓘(ℝ, F) ∞ j ∧
  let w := V o
  let ξ := fun y => ‖inner ℂ w (V y)‖ ^ 2
  let c := 1 - t ^ 2
  let δ := fun x => 1 - c * ξ (j x)
  let a := fun x => 1 / δ x
  ∃ (d : ℕ) (P : EuclideanSpace ℂ (Fin k) → ℂ), ContDiff ℂ ∞ P ∧
    (∀ (r : ℂ) z, P (r • z) = r ^ d * P z) ∧
    (∀ x ∈ closure S, x ∈ S ↔ P (V (ι x)) ≠ 0) ∧
    ∃ R : Fin (n + 1) → S → ℝ, (∀ i, Measurable (R i)) ∧
      ∀ᵐ x ∂μ,
        let A := EuclideanSpace ℂ (Fin k)
        ∃ (γ : N → S) (p : N), ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, N) ∞ γ p ∧ γ p = x ∧
          let G := j ∘ γ
          ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p ∧
          let H := fun v => pullbackMetricCoefficients h G p v v
          Function.Injective (mfderiv 𝓘(ℝ, N) 𝓘(ℝ, F) G p) ∧
          ∀ Z : N → A, ContDiffAt ℂ 2 Z p → Z p = V (j x) →
            (∀ᶠ y in 𝓝 p, (∃ r : ℂ, V (G y) = r • Z y) ∧ inner ℂ (Z p) (Z y) = 1) →
            let D := fderiv ℂ Z p
            ∀ v : Fin (n + 1) → N, Orthonormal ℂ (D ∘ v) →
              (∀ l : Fin n, inner ℂ (D (v l.succ)) w = 0) →
              let b := (δ x - c * ‖inner ℂ (D (v 0)) w‖ ^ 2) / δ x ^ 2
              ∀ i : Fin (n + 1),
                let z := (1 + i.val * a x) ^ n / (n + 1 : ℝ)
                let w := (1 + i.val * b) / (1 + i.val * a x) * z
                let e := Sum.elim v (fun l => Complex.I • v l)
                let D₀ := mfderiv 𝓘(ℝ, N) 𝓘(ℝ, N) γ p
                let u : Fin (n + 1) → ℝ := Fin.cons (1 + i.val * b) (fun _ => 1 + i.val * a x)
                let r := Sum.elim u u
                (∀ l k, g.inner (γ p) (D₀ (e l)) (D₀ (e k)) =
                  if l = k then (1 : ℝ) else 0) ∧
                (∀ l k, (m i).inner (γ p) (D₀ (e l)) (D₀ (e k)) =
                  if l = k then r l else 0) ∧
                R i x = z * H (v 0) + w * (∑ l : Fin n, H (v l.succ))

/-- Compute the reference volume density and ordinary Kähler
Laplacian in the same paired frame to identify the cofactor trace. -/
def nativeDiscMarkingCofactorContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {X : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X] (σ : Measure X) (S : Set X)
    (j : X → Y) {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k)) (o : Y) (n : ℕ) (t : ℝ),
    nativeDiscCofactorTrace h σ S j V o n t → nativeDiscGreenFormTrace h σ S j V o n t

section PairedFrame

variable {d : ℕ}
local notation "N" => EuclideanSpace ℂ (Fin d)
local notation "I₀" => 𝓘(ℝ, EuclideanSpace ℂ (Fin d))
local notation "L" => (Fin d ⊕ Fin d)

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℂ (Fin d)) S]
  [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin d)) ∞ S]

omit [T2Space S] in
private lemma cofactor_basis (g : SmoothRiemannianMetric I₀ S) (x : S)
    (e : L → TangentSpace I₀ x)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0) :
    ∃ (a : Fin (Module.finrank ℝ N) ≃ L)
      (b : Module.Basis (Fin (Module.finrank ℝ N)) ℝ (TangentSpace I₀ x)),
      ∀ i, b i = e (a i) := by
  have hd : Module.finrank ℝ N = Fintype.card L := by
    rw [← Module.finrank_mul_finrank ℝ ℂ N]
    simp [two_mul]
  let a := Fintype.equivOfCardEq (α := Fin (Module.finrank ℝ N)) (β := L)
    ((Fintype.card_fin _).trans hd)
  have hi : LinearIndependent ℝ (e ∘ a) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have h := congrArg (g.inner x (e (a i))) hc
    simpa [Function.comp_def, _root_.map_sum, he] using h
  have hc : Fintype.card (Fin (Module.finrank ℝ N)) =
      Module.finrank ℝ (TangentSpace I₀ x) := Fintype.card_fin _
  refine ⟨a, basisOfLinearIndependentOfCardEqFinrank' (e ∘ a) hi hc, ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  exact fun _ => rfl

private lemma cofactor_volume [SigmaCompactSpace S] (g m : SmoothRiemannianMetric I₀ S) (x : S)
    (e : L → TangentSpace I₀ x) (u : Fin d → ℝ)
    (hg : ∀ i j, g.inner x (e i) (e j) = if i = j then (1 : ℝ) else 0)
    (hm : ∀ i j, m.inner x (e i) (e j) = if i = j then Sum.elim u u i else 0) :
    (∀ i, 0 < u i) ∧ riemannianVolumeDensity g m x = ∏ i, u i := by
  have hu (i : Fin d) : 0 < u i := by
    have hn : e (.inl i) ≠ 0 := by
      intro h
      have h₀ := hg (.inl i) (.inl i)
      simp [h] at h₀
    simpa [hm] using m.pos x _ hn
  refine ⟨hu, ?_⟩
  obtain ⟨a, b, hb⟩ := cofactor_basis g x e hg
  have h₀ : MixedTrace.metricGram g x b = 1 := by
    ext i j
    simp only [MixedTrace.metricGram, hb, hg, a.injective.eq_iff, Matrix.one_apply]
  have h₁ : MixedTrace.metricGram m x b = Matrix.diagonal (Sum.elim u u ∘ a) := by
    ext i j
    simp only [MixedTrace.metricGram, hb, hm, a.injective.eq_iff, Matrix.diagonal_apply,
      Function.comp_apply]
  rw [MixedTrace.riemannianVolumeDensity_eq_gram_ratio g m x b, h₀, h₁,
    Matrix.det_one, div_one, Matrix.det_diagonal]
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp a (Sum.elim u u), Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, ← sq]
  exact Real.sqrt_sq (Finset.prod_nonneg fun i _ => (hu i).le)

omit [T2Space S] in
private lemma cofactor_ortho (m : SmoothRiemannianMetric I₀ S) (x : S)
    (e : L → TangentSpace I₀ x) (u : L → ℝ) (hu : ∀ i, 0 < u i)
    (hm : ∀ i j, m.inner x (e i) (e j) = if i = j then u i else 0) :
    let w := fun i => (Real.sqrt (u i))⁻¹ • e i
    ∀ i j, m.inner x (w i) (w j) = if i = j then (1 : ℝ) else 0 := by
  intro w i j
  simp only [w, map_smul, _root_.smul_apply, smul_eq_mul, hm]
  split_ifs with h
  · subst j
    rw [← mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt (hu i).le, inv_mul_cancel₀ (hu i).ne']
  simp

private lemma cofactor_turn (f : N → ℝ) (p v : N) :
    nativeDiscLevi f p (Complex.I • v) = nativeDiscLevi f p v := by
  have he : Complex.I • (Complex.I • v) = -v := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  unfold nativeDiscLevi
  simp only [he, map_neg, _root_.neg_apply, neg_neg]
  rw [add_comm]

private lemma cofactor_laplace (m : SmoothRiemannianMetric I₀ S)
    (hm : CanonicalKahlerPotential.IsKahler m) (γ : N → S) (p : N)
    (hγ : ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, N) ∞ γ p)
    (v : Fin d → N) (u : Fin d → ℝ) (hu : ∀ i, 0 < u i)
    (f : S → ℝ) (hf : ContMDiff I₀ 𝓘(ℝ) ∞ f) :
    let V := Sum.elim v (fun l => Complex.I • v l)
    let e := fun l => mfderiv I₀ I₀ γ p (V l)
    let r := Sum.elim u u
    (∀ l k, m.inner (γ p) (e l) (e k) = if l = k then r l else 0) →
    laplacian (LeviCivita m) m f (γ p) =
      2 * ∑ i, nativeDiscLevi (f ∘ γ) p (v i) / u i := by
  intro V e r h
  have hr (l) : 0 < r l := by cases l <;> exact hu _
  let w := fun i => (Real.sqrt (r i))⁻¹ • e i
  have ho := cofactor_ortho m (γ p) e r hr h
  obtain ⟨a, b, hb⟩ := cofactor_basis m (γ p) w ho
  have hob (i j) : m.inner (γ p) (b i) (b j) = if i = j then (1 : ℝ) else 0 := by
    rw [hb, hb]
    simpa only [a.injective.eq_iff] using ho (a i) (a j)
  have ht := native_disc_germ_hessian m hm ⊤ f hf.contMDiffOn
  let A := hermitianHessian m f (γ p)
  have hw (l) : A (w l) (w l) = nativeDiscLevi (f ∘ γ) p (V l) / r l := by
    have hv : A (e l) (e l) = nativeDiscLevi (f ∘ γ) p (V l) :=
      ht.1 γ p (mem_univ _) hγ (V l)
    simp only [w, map_smul, LinearMap.smul_apply, smul_eq_mul, hv]
    rw [← mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt (hr l).le, div_eq_inv_mul]
  have eq : laplacian (LeviCivita m) m f (γ p) =
      ∑ l, nativeDiscLevi (f ∘ γ) p (V l) / r l := by
    rw [ht.2 _ (mem_univ _) b hob, ← Equiv.sum_comp a]
    exact Finset.sum_congr rfl fun i _ => by rw [hb]; exact hw _
  rw [eq, Fintype.sum_sum_type, two_mul]
  simp only [V, r, Sum.elim_inl, Sum.elim_inr, cofactor_turn]

private lemma cofactor_eval {n : ℕ} (A B : ℝ) (F : Fin (n + 1) → ℝ) :
    let u : Fin (n + 1) → ℝ := Fin.cons B (fun _ => A)
    (∀ i, 0 < u i) →
    (∏ i, u i) * (2 * ∑ i, F i / u i) / (2 * (n + 1 : ℝ)) =
      A ^ n / (n + 1 : ℝ) * F 0 + B / A * (A ^ n / (n + 1 : ℝ)) *
        (∑ l : Fin n, F l.succ) := by
  intro u hu
  have hb : 0 < B := hu 0
  rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
  simp only [u, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Finset.sum_div]
  cases n with
  | zero => simp; field_simp
  | succ n =>
    have ha : 0 < A := by simpa only [u, Fin.cons_succ] using hu (Fin.succ 0)
    field_simp

end PairedFrame

/-- Each complex eigenvalue contributes twice to the real Gram matrix
and once to the volume ratio. The two real Hessian terms contribute
equally in the Kähler trace. -/
theorem native_disc_marking_cofactor : nativeDiscMarkingCofactorContract := by
  intro F _ _ Y _ _ _ h X _ _ _ _ σ S j k V o n t ht
  obtain ⟨C, H, K, g, m, hm, hμ, he, hj, d, P, hP, hp, hb, R, hR, hframe⟩ := ht
  let N := EuclideanSpace ℂ (Fin (n + 1))
  let J : S → Y := j ∘ Subtype.val
  refine ⟨C, ComplexManifold.realIsManifold, K, g, m, hμ, he, hj, d, P, hP, hp, hb, R, hR, ?_⟩
  filter_upwards [hframe] with x hx
  obtain ⟨γ, p, hγ, rfl, hg, hi, hdiag⟩ := hx
  refine ⟨J ∘ γ, p, hg, rfl, hi, ?_⟩
  intro Z hz hz' hl D v hv hv' b i z w
  obtain ⟨hg', hm', hr⟩ := hdiag Z hz hz' hl v hv hv' i
  refine ⟨hr, ?_⟩
  intro f hf
  let δ := 1 - (1 - t ^ 2) * ‖inner ℂ (V o) (V (J (γ p)))‖ ^ 2
  let A := 1 + i.val * (1 / δ)
  let B := 1 + i.val * b
  let u : Fin (n + 1) → ℝ := Fin.cons B (fun _ => A)
  let W := Sum.elim v (fun l => Complex.I • v l)
  let e := fun l => mfderiv 𝓘(ℝ, N) 𝓘(ℝ, N) γ p (W l)
  obtain ⟨hu, hvol⟩ := cofactor_volume g (m i) (γ p) e u hg' hm'
  have hlap := cofactor_laplace (m i) (hm i) γ p hγ v u hu (f ∘ J) (hf.comp hj) hm'
  change riemannianVolumeDensity g (m i) (γ p) *
    laplacian (LeviCivita (m i)) (m i) (f ∘ J) (γ p) / (2 * (n + 1 : ℝ)) = _
  rw [hvol, hlap]
  exact cofactor_eval A B (fun l => nativeDiscLevi ((f ∘ J) ∘ γ) p (v l)) hu

end DifferentialGeometry.PDE.RicciFlow
end
