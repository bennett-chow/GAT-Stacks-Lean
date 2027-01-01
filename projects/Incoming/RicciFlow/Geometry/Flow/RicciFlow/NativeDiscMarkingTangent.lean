/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRays

/-! # Construct the horizontal lift and adapted orthonormal basis -/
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

/-- Traces in local parameters of an immersed piece. The metric bound
is on the full tangent plane. The cofactor expression is required in
any adapted orthonormal basis, without specifying a choice of basis. -/
def nativeDiscImmersionTrace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {X : Type*} [MeasurableSpace X]
    (σ : Measure X) (j : X → Y) {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k))
    (o : Y) (n : ℕ) (C t : ℝ) : Prop :=
  let w := V o
  let ξ := fun y => ‖inner ℂ w (V y)‖ ^ 2
  let c := 1 - t ^ 2
  let δ := fun x => 1 - c * ξ (j x)
  let a := fun x => 1 / δ x
  ∃ (T : Fin (n + 1) → (Y → ℝ) → X → ℝ) (R : Fin (n + 1) → X → ℝ),
    (∀ i, Integrable (R i) σ ∧
      ∀ f g : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f → ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ g →
        Integrable (fun x => f (j x) * T i g x) σ ∧ Integrable (fun x => g (j x) * T i f x) σ ∧
        (∫ x, f (j x) * T i g x ∂σ) = ∫ x, g (j x) * T i f x ∂σ) ∧
    ∀ᵐ x ∂σ,
      let N := EuclideanSpace ℂ (Fin (n + 1))
      let A := EuclideanSpace ℂ (Fin k)
      ∃ (G : N → Y) (p : N), ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p ∧ G p = j x ∧
        let H := fun v => pullbackMetricCoefficients h G p v v
        let L := fun (f : Y → ℝ) v => nativeDiscLevi (f ∘ G) p v
        (∀ v, v ≠ 0 → 0 < H v) ∧
        ∀ Z : N → A, ContDiffAt ℂ 2 Z p → Z p = V (j x) →
          (∀ᶠ y in 𝓝 p, (∃ r : ℂ, V (G y) = r • Z y) ∧ inner ℂ (Z p) (Z y) = 1) →
          let D := fderiv ℂ Z p
          (∀ v, H v ≤ C * ‖D v‖ ^ 2) ∧
          ∀ v : Fin (n + 1) → N, Orthonormal ℂ (D ∘ v) →
            (∀ l : Fin n, inner ℂ (D (v l.succ)) w = 0) →
            let b := (δ x - c * ‖inner ℂ (D (v 0)) w‖ ^ 2) / δ x ^ 2
            ∀ i : Fin (n + 1),
              let z := a x ^ i.val / (n + 1 : ℝ)
              let w := ((n : ℝ) - i.val + i.val * (b / a x)) * z / n
              R i x = z * H (v 0) + w * (∑ l : Fin n, H (v l.succ)) ∧
              ∀ f : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f →
                T i f x = z * L f (v 0) + w * (∑ l : Fin n, L f (v l.succ))

/-- Construct both the normalized local lift and an adapted
orthonormal basis on each piece, including the zero projection case. -/
def nativeDiscMarkingTangentContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) Y) {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k)),
    (∀ y, ‖V y‖ = 1) →
    (∀ y, ∃ Z : Y → EuclideanSpace ℂ (Fin k),
      ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, EuclideanSpace ℂ (Fin k)) ∞ Z y ∧
      (∀ᶠ x in 𝓝 y, ∃ r : ℂ, V x = r • Z x)) →
    (∀ y, ∃ Z : Y → EuclideanSpace ℂ (Fin k),
      ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, EuclideanSpace ℂ (Fin k)) ∞ Z y ∧
      (∀ᶠ x in 𝓝 y, ∃ r : ℂ, V x = r • Z x)) ∧
    ∀ {X : Type*} [MeasurableSpace X] (σ : Measure X) (j : X → Y)
      (o : Y) (n : ℕ) (C t : ℝ), nativeDiscImmersionTrace h σ j V o n C t →
      ∃ P : X → ℝ, nativeDiscRayTrace h σ j V o n C t P

section Tangent

variable {A N : Type*} [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  [NormedAddCommGroup N] [NormedSpace ℂ N]

private lemma tangent_normalize (W Z : N → A) (p : N)
    (hW : ‖W p‖ = 1) (hZ : ContDiffAt ℂ 2 Z p)
    (he : ∀ᶠ y in 𝓝 p, ∃ r : ℂ, W y = r • Z y) :
    ∃ Q : N → A, ContDiffAt ℂ 2 Q p ∧ Q p = W p ∧
      (∀ᶠ y in 𝓝 p, (∃ r : ℂ, W y = r • Q y) ∧ inner ℂ (Q p) (Q y) = 1) ∧
      ∀ v, inner ℂ (Q p) (fderiv ℂ Q p v) = 0 := by
  let a := fun y => inner ℂ (W p) (Z y)
  have ha : ContDiffAt ℂ 2 a p := (innerSL ℂ (W p)).contDiff.contDiffAt.comp p hZ
  obtain ⟨r, hr⟩ := he.self_of_nhds
  have hr' : r * a p = 1 := by
    change r * inner ℂ (W p) (Z p) = 1
    rw [← inner_smul_right, ← hr, inner_self_eq_norm_sq_to_K, hW]
    simp
  have hn := right_ne_zero_of_mul_eq_one hr'
  let Q := fun y => (a y)⁻¹ • Z y
  have hQ : ContDiffAt ℂ 2 Q p := (ha.inv hn).smul hZ
  have hp : Q p = W p := by
    unfold Q
    rw [← eq_inv_of_mul_eq_one_left hr', ← hr]
  have hg : ∀ᶠ y in 𝓝 p, (∃ s : ℂ, W y = s • Q y) ∧ inner ℂ (Q p) (Q y) = 1 := by
    filter_upwards [he, ha.continuousAt.eventually_ne hn] with y hy hy'
    obtain ⟨s, hs⟩ := hy
    refine ⟨⟨s * a y, ?_⟩, ?_⟩
    · unfold Q
      rw [hs, smul_smul, mul_assoc, mul_inv_cancel₀ hy', mul_one]
    · rw [hp, show Q y = (a y)⁻¹ • Z y from rfl, inner_smul_right]
      exact inv_mul_cancel₀ hy'
  refine ⟨Q, hQ, hp, hg, ?_⟩
  have hconst : (innerSL ℂ (Q p)) ∘ Q =ᶠ[𝓝 p] fun _ => (1 : ℂ) :=
    hg.mono fun _ hy => hy.2
  have hd := hconst.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp p (innerSL ℂ (Q p)).differentiableAt (hQ.differentiableAt (by decide)),
    ContinuousLinearMap.fderiv, fderiv_fun_const] at hd
  intro v
  exact DFunLike.congr_fun hd v

private lemma tangent_basis [FiniteDimensional ℂ A] {n : ℕ}
    (h : Module.finrank ℂ A = Fintype.card (Fin (n + 1))) (w : A) :
    ∃ e : OrthonormalBasis (Fin (n + 1)) ℂ A, ∀ i : Fin n, inner ℂ (e i.succ) w = 0 := by
  classical
  by_cases hw : w = 0
  · have hv : Orthonormal ℂ ((∅ : Set (Fin (n + 1))).domRestrict (fun _ => w)) := by
      exact ⟨fun i => i.property.elim, fun i => i.property.elim⟩
    obtain ⟨e, _⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq h hv
    exact ⟨e, fun _ => by rw [hw, inner_zero_right]⟩
  let z := (‖w‖ : ℂ)⁻¹ • w
  have hz : ‖z‖ = 1 := by
    unfold z
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg
      (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hv : Orthonormal ℂ (({0} : Set (Fin (n + 1))).domRestrict (fun _ => z)) :=
    orthonormal_subsingleton_iff.mpr fun _ => hz
  obtain ⟨e, he⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq h hv
  refine ⟨e, fun i => ?_⟩
  have hu : inner ℂ (e i.succ) (e 0) = 0 := e.orthonormal.2 (Fin.succ_ne_zero i)
  rw [he 0 (mem_singleton _)] at hu
  unfold z at hu
  rw [inner_smul_right] at hu
  exact (mul_eq_zero.mp hu).resolve_left (by simpa using hw)

private lemma tangent_preimages [FiniteDimensional ℂ N] {n : ℕ}
    (h : Module.finrank ℂ N = n + 1) (D : N →L[ℂ] A) (hi : Function.Injective D) (w : A) :
    ∃ v : Fin (n + 1) → N, Orthonormal ℂ (D ∘ v) ∧
      ∀ i : Fin n, inner ℂ (D (v i.succ)) w = 0 := by
  let R := LinearMap.range D.toLinearMap
  have hr : Module.finrank ℂ R = Fintype.card (Fin (n + 1)) := by
    rw [Fintype.card_fin, ← h]
    exact LinearMap.finrank_range_of_inj hi
  obtain ⟨e, he⟩ := tangent_basis hr (R.orthogonalProjectionOnto w)
  choose v hv using fun i => (e i).property
  have hv' : D ∘ v = R.subtypeₗᵢ ∘ e := funext hv
  refine ⟨v, hv' ▸ e.orthonormal.comp_linearIsometry R.subtypeₗᵢ, ?_⟩
  intro i
  change inner ℂ ((D ∘ v) i.succ) w = 0
  rw [hv']
  exact (R.inner_orthogonalProjectionOnto_eq_of_mem_left (e i.succ) w).symm.trans (he i)

end Tangent

private lemma tangent_select {X : Type*} [MeasurableSpace X] {σ : Measure X}
    (Q : X → ℝ → Prop) (he : ∀ᵐ x ∂σ, ∃ r, Q x r) : ∃ P : X → ℝ, ∀ᵐ x ∂σ, Q x (P x) := by
  classical
  refine ⟨fun x => if hx : ∃ r, Q x r then hx.choose else 0, ?_⟩
  filter_upwards [he] with x hx
  rw [dite_eq_left hx]
  exact hx.choose_spec

/-- Only the scalar coefficient is chosen almost everywhere. Integrated
trace operators and the measure are unchanged by this pointwise choice. -/
theorem native_disc_marking_tangent : nativeDiscMarkingTangentContract := by
  intro F _ _ _ Y _ _ _ h k V hV hZ
  constructor
  · intro y
    obtain ⟨Z, hz, he⟩ := hZ y
    refine ⟨Z, ?_, he⟩
    rw [contMDiffAt_iff] at hz ⊢
    refine ⟨hz.1, ?_⟩
    simpa only [mfld_simps] using hz.2.restrict_scalars ℝ
  intro X _ σ j o n C t ht
  obtain ⟨T, R, hsym, hpiece⟩ := ht
  let w := V o
  let c := 1 - t ^ 2
  let δ := fun x => 1 - c * ‖inner ℂ w (V (j x))‖ ^ 2
  let a := fun x => 1 / δ x
  let Q := fun (x : X) (r₀ : ℝ) =>
    let b := (δ x - c * r₀) / δ x ^ 2
    ∃ d : ℕ,
      let N := EuclideanSpace ℂ (Fin d)
      let A := EuclideanSpace ℂ (Fin k)
      ∃ (G : N → Y) (p : N) (v : Fin (n + 1) → N) (Z : N → A),
        ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p ∧ G p = j x ∧
        let H := fun l => pullbackMetricCoefficients h G p (v l) (v l)
        let L := fun (f : Y → ℝ) l => nativeDiscLevi (f ∘ G) p (v l)
        (∀ l, H l ≤ C) ∧ ContDiffAt ℂ 2 Z p ∧ ‖Z p‖ = 1 ∧
        (∀ᶠ y in 𝓝 p, ∃ r : ℂ, V (G y) = r • Z y) ∧
        let D := fun i => fderiv ℂ Z p (v i)
        (∀ l, ‖D l‖ = 1 ∧ inner ℂ (Z p) (D l) = 0) ∧
        r₀ = ‖inner ℂ (D 0) w‖ ^ 2 ∧ (∀ l : Fin n, inner ℂ (D l.succ) w = 0) ∧
        ∀ i : Fin (n + 1),
          let z := a x ^ i.val / (n + 1 : ℝ)
          let w := ((n : ℝ) - i.val + i.val * (b / a x)) * z / n
          R i x = z * H 0 + w * (∑ l : Fin n, H l.succ) ∧
          ∀ f : Y → ℝ, ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f →
            T i f x = z * L f 0 + w * (∑ l : Fin n, L f l.succ)
  suffices hpoint : ∀ᵐ x ∂σ, ∃ r₀, Q x r₀ by
    obtain ⟨P, hp⟩ := tangent_select Q hpoint
    exact ⟨P, T, R, hsym, hp⟩
  filter_upwards [hpiece] with x hx
  obtain ⟨G, p, hG, he, hpos, hcmp⟩ := hx
  obtain ⟨Z, hz, hloc⟩ := hZ (G p)
  have hcomp : ContDiffAt ℂ 2 (Z ∘ G) p :=
    contMDiffAt_iff_contDiffAt.mp ((hz.of_le (by simp)).comp p hG)
  obtain ⟨L, hL, hLp, hg, hd⟩ :=
    tangent_normalize (V ∘ G) (Z ∘ G) p (hV _) hcomp (hG.continuousAt.eventually hloc)
  have hLp' : L p = V (j x) := hLp.trans (congrArg V he)
  obtain ⟨hh, htr⟩ := hcmp L hL hLp' hg
  let D := fderiv ℂ L p
  have hi : Function.Injective D := by
    intro u v huv
    by_contra hne
    have h₀ := (hpos _ (sub_ne_zero.mpr hne)).trans_le (hh (u - v))
    have hz₀ : D (u - v) = 0 := by rw [map_sub, huv, sub_self]
    change 0 < C * ‖D (u - v)‖ ^ 2 at h₀
    simp [hz₀] at h₀
  obtain ⟨v, hv, horth⟩ := tangent_preimages (n := n) (by simp) D hi w
  refine ⟨‖inner ℂ (D (v 0)) w‖ ^ 2, n + 1, G, p, v, L, hG, he, ?_, hL,
    (congrArg norm hLp').trans (hV (j x)), hg.mono (fun _ hy => hy.1),
    fun l => ⟨hv.1 l, hd _⟩,
    rfl, horth, htr v hv horth⟩
  intro l
  have hu : ‖D (v l)‖ = 1 := hv.1 l
  exact (hh (v l)).trans_eq (by change C * ‖D (v l)‖ ^ 2 = C; rw [hu, one_pow, mul_one])

end DifferentialGeometry.PDE.RicciFlow
end
