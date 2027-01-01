/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingQuadratic

/-! # Ordinary Kähler metrics from the projective reference metric -/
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

/-- One reference metric on the piece, fixed before the center
and scale. Its squared lengths are given by horizontal derivatives. -/
def nativeDiscReferenceTrace {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    {X : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X]
    (σ : Measure X) (S : Set X) (ι : X → Y) {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k))
    (n : ℕ) : Prop :=
  let N := EuclideanSpace ℂ (Fin (n + 1))
  ∃ C : ChartedSpace N S, letI : ChartedSpace N S := C
  ∃ H : IsManifold 𝓘(ℂ, N) ∞ S, letI : IsManifold 𝓘(ℂ, N) ∞ S := H
  ∃ K : SigmaCompactSpace S, letI : SigmaCompactSpace S := K
  letI : MeasurableSpace S := borel S
  ∃ (g : SmoothRiemannianMetric 𝓘(ℝ, N) S),
  let μ := riemannianVolumeMeasure 𝓘(ℝ, N) S g
  CanonicalKahlerPotential.IsKahler g ∧
  IsFiniteMeasure μ ∧ σ = μ.map Subtype.val ∧
  let j : S → Y := ι ∘ Subtype.val
  ContMDiff 𝓘(ℂ, N) 𝓘(ℂ, F) ∞ j ∧
  ∃ (d : ℕ) (P : EuclideanSpace ℂ (Fin k) → ℂ), ContDiff ℂ ∞ P ∧
    (∀ (r : ℂ) z, P (r • z) = r ^ d * P z) ∧
    (∀ x ∈ closure S, x ∈ S ↔ P (V (ι x)) ≠ 0) ∧
      ∀ x : S,
        let A := EuclideanSpace ℂ (Fin k)
        ∃ (γ : N → S) (p : N), ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, N) ∞ γ p ∧ γ p = x ∧
          Function.Surjective (mfderiv 𝓘(ℝ, N) 𝓘(ℝ, N) γ p) ∧
          let G := j ∘ γ
          Function.Injective (mfderiv 𝓘(ℝ, N) 𝓘(ℝ, F) G p) ∧
          ∀ Z : N → A, ContDiffAt ℂ 2 Z p → Z p = V (j x) →
            (∀ᶠ y in 𝓝 p, (∃ r : ℂ, V (G y) = r • Z y) ∧ inner ℂ (Z p) (Z y) = 1) →
            let D := fderiv ℂ Z p
            ∀ u : N,
              let U := mfderiv 𝓘(ℝ, N) 𝓘(ℝ, N) γ p u
              g.inner (γ p) U U = ‖D u‖ ^ 2

/-- Manufacture the ordinary metrics at any center and positive
scale by adding multiples of the tilted projective form. -/
def nativeDiscMarkingReferenceContract : Prop :=
  (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (z v w : E),
    ‖z‖ = 1 → inner ℂ z v = 0 → ‖w‖ = 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
    ∀ s ∈ Icc (0 : ℝ) 1,
    let c := 1 - t ^ 2
    let δ := 1 - c * ‖inner ℂ z w‖ ^ 2
    let F := fun y : E => (1 - s) * Real.log (‖y‖ ^ 2) +
      s * Real.log (‖y‖ ^ 2 - c * ‖inner ℂ w y‖ ^ 2)
    let Q := fderiv ℝ (fderiv ℝ F) z
    let H := (Q v v + Q (Complex.I • v) (Complex.I • v)) / 4
    ContDiffAt ℝ ∞ F z ∧
    H = (1 - s + s / δ) * ‖v‖ ^ 2 - s * c / δ ^ 2 * ‖inner ℂ v w‖ ^ 2 ∧
    (1 - s + s * t ^ 2 / δ ^ 2) * ‖v‖ ^ 2 ≤ H) →
  ∀ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k)),
    (∀ y, ‖V y‖ = 1) →
    (∀ y, let q := chartAt F y
      let A := EuclideanSpace ℂ (Fin k)
      ∃ (W : F → A) (L : A →L[ℂ] ℂ), AnalyticAt ℂ W (q y) ∧
        Function.Injective (fderiv ℂ W (q y)) ∧
        (∀ᶠ x in 𝓝 y, L (W (q x)) = 1 ∧ ∃ r : ℂ, V x = r • W (q x))) →
    ∀ {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
      (σ : Measure X) (S : Set X) (j : X → Y) (n : ℕ),
      nativeDiscReferenceTrace (F := F) σ S j V n →
      ∀ (o : Y) (t : ℝ), 0 < t → t ≤ 1 →
      nativeDiscQuadraticTrace (F := F) σ S j V o n t

open private section_lifts section_smooth
  from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingSection
open private ray_formula from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRays
open private height_range from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeight
open private tangent_normalize from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingTangent

private theorem reference_line (hp :
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (z v w : E),
      ‖z‖ = 1 → inner ℂ z v = 0 → ‖w‖ = 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ s ∈ Icc (0 : ℝ) 1,
      let c := 1 - t ^ 2
      let δ := 1 - c * ‖inner ℂ z w‖ ^ 2
      let F := fun y : E => (1 - s) * Real.log (‖y‖ ^ 2) +
        s * Real.log (‖y‖ ^ 2 - c * ‖inner ℂ w y‖ ^ 2)
      let Q := fderiv ℝ (fderiv ℝ F) z
      let H := (Q v v + Q (Complex.I • v) (Complex.I • v)) / 4
      ContDiffAt ℝ ∞ F z ∧
      H = (1 - s + s / δ) * ‖v‖ ^ 2 - s * c / δ ^ 2 * ‖inner ℂ v w‖ ^ 2 ∧
      (1 - s + s * t ^ 2 / δ ^ 2) * ‖v‖ ^ 2 ≤ H)
    {N A : Type} [NormedAddCommGroup N] [NormedSpace ℂ N]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    (Z : N → A) (p v : N) (w : A) (u : N → ℝ) (t : ℝ)
    (ht : 0 < t) (ht' : t ≤ 1) (hZ : ContDiffAt ℂ 2 Z p) (hz : ‖Z p‖ = 1) (hw : ‖w‖ = 1)
    (hu : ∀ᶠ y in 𝓝 p, u y = ‖inner ℂ w (Z y)‖ ^ 2 / ‖Z y‖ ^ 2)
    (hr : u p ∈ Icc (0 : ℝ) 1)
    (hv : inner ℂ (Z p) (fderiv ℂ Z p v) = 0) :
    let c := 1 - t ^ 2
    let δ := 1 - c * u p
    let z := fderiv ℂ Z p v
    let r := 1 / δ * ‖z‖ ^ 2 - c / δ ^ 2 * ‖inner ℂ z w‖ ^ 2
    let ℓ := fun y => (1 / 2 : ℝ) * Real.log (1 - c * u y)
    nativeDiscLevi ℓ p v = r - ‖z‖ ^ 2 ∧ 0 ≤ r := by
  intro c δ z r ℓ
  have e : u p = ‖inner ℂ (Z p) w‖ ^ 2 := by
    rw [hu.self_of_nhds, hz, one_pow, div_one, norm_inner_symm w (Z p)]
  have hd : 0 < δ := (height_range ht ht' hr).1
  let S := fun y : A => ‖y‖ ^ 2 - c * ‖inner ℂ w y‖ ^ 2
  let U := fun y : A => ‖y‖ ^ 2
  have h₀ := hp (Z p) (fderiv ℂ Z p v) w hz hv hw t ht ht' 0 ⟨le_rfl, zero_le_one⟩
  have h₁ := hp (Z p) (fderiv ℂ Z p v) w hz hv hw t ht ht' 1 ⟨zero_le_one, le_rfl⟩
  simp only [sub_zero, zero_mul, one_mul, zero_div, add_zero] at h₀
  simp only [sub_self, zero_mul, zero_add, one_mul, ← e] at h₁
  have hU := native_disc_pullback Z (Real.log ∘ U) p hZ (h₀.1.of_le (by decide))
  have hS := native_disc_pullback Z (Real.log ∘ S) p hZ (h₁.1.of_le (by decide))
  let q := fun y => 1 - c * u y
  have he : ∀ᶠ y in 𝓝 p, 0 < (S ∘ Z) y ∧ 0 < (U ∘ Z) y ∧
      q y = (S ∘ Z) y / (1 * (U ∘ Z) y ^ 1) := by
    have hcont : ContinuousAt (U ∘ Z) p := (hZ.continuousAt.norm.pow 2)
    have hpos : 0 < (U ∘ Z) p := by simp [U, hz]
    have hs : ContinuousAt (S ∘ Z) p :=
      hZ.continuousAt.norm.pow 2 |>.sub (continuousAt_const.mul
        ((continuousAt_const.inner hZ.continuousAt).norm.pow 2))
    have hs' : 0 < (S ∘ Z) p := by
      simpa only [Function.comp_apply, S, hz, one_pow, norm_inner_symm w (Z p), δ, e] using hd
    filter_upwards [hs.eventually (Ioi_mem_nhds hs'), hcont.eventually (Ioi_mem_nhds hpos),
      hu] with y hsy huy hy
    refine ⟨hsy, huy, ?_⟩
    change 0 < ‖Z y‖ ^ 2 at huy
    simp only [q, hy, Function.comp_apply, S, U, one_mul, pow_one, sub_div, div_self huy.ne',
      mul_div_assoc]
  have hb := (native_disc_log_ratio (S ∘ Z) (U ∘ Z) q p 1 (1 / 2) 1
    one_pos hS.1 hU.1 he).2 v
  change nativeDiscLevi ℓ p v = (1 / 2 : ℝ) *
    (nativeDiscLevi ((Real.log ∘ S) ∘ Z) p v -
      (↑(1 : ℕ) : ℝ) * nativeDiscLevi ((Real.log ∘ U) ∘ Z) p v) at hb
  rw [hS.2, hU.2, Nat.cast_one, one_mul] at hb
  rw [hb]
  constructor
  · dsimp only [nativeDiscLevi, Function.comp_def, S, U, δ, c, r, z]
    linarith only [h₁.2.1, h₀.2.1]
  · exact le_trans (by positivity) (h₁.2.2.trans_eq h₁.2.1)

open FCapacityPotentialRicciFlowProof FCapacityPotentialRicciFlow
open FCapacityCanonicalApproximation

omit [T2Space M] [SigmaCompactSpace M] in
private lemma reference_metric (g : SmoothRiemannianMetric II M)
    (hg : CanonicalKahlerPotential.IsKahler g) (L : C^∞⟮II, M; ℝ⟯)
    (hpos : ∀ x (v : TangentSpace II x), 0 ≤ g.inner x v v +
      manifoldDdc canonicalRealTangentJ L L.contMDiff x ![v, canonicalRealTangentJ x v])
    (r : ℝ) (hr : 0 ≤ r) :
    ∃ m : SmoothRiemannianMetric II M, CanonicalKahlerPotential.IsKahler m ∧
      ∀ x (v : TangentSpace II x), m.inner x v v = g.inner x v v + r *
        (g.inner x v v +
          manifoldDdc canonicalRealTangentJ L L.contMDiff x ![v, canonicalRealTangentJ x v]) := by
  let A := canonicalFundamentalForm g
  let B := manifoldDdc canonicalRealTangentJ L L.contMDiff
  let Θ := A + r • (A + B)
  have ha : MetricOfForm g A := by
    intro x u v
    rw [show A = canonicalFundamentalForm g from rfl, canonicalFundamentalForm_apply g hg.1,
      hg.1]
  have h₁ := metricOfForm_isReal11 ha
  have h₂ : FCapacityCanonicalApproximation.IsReal11 Θ :=
    isReal11_add h₁ (isReal11_smul r (isReal11_add h₁ (isReal11_manifoldDdc L.contMDiff)))
  have he (x : M) (v : TangentSpace II x) :
      Θ x ![v, canonicalRealTangentJ x v] = g.inner x v v +
        r * (g.inner x v v + B x ![v, canonicalRealTangentJ x v]) := by
    rw [ha x v v]
    rfl
  have hp : ∀ x, FCapacityCanonicalApproximation.PosAt Θ x := by
    intro x v hv
    rw [he]
    exact add_pos_of_pos_of_nonneg (g.pos x v hv) (mul_nonneg hr (hpos x v))
  have hm := metricOfForm_formMetric Θ h₂ hp
  refine ⟨_, ⟨metricOfForm_hermitian hm, ?_⟩, fun x v => (hm x v v).trans (he x v)⟩
  rw [metricOfForm_canonicalFundamentalForm hm]
  unfold Θ A B
  rw [DifferentialForm.exteriorDerivative_add, DifferentialForm.exteriorDerivative_smul,
    DifferentialForm.exteriorDerivative_add, hg.2, exteriorDerivative_manifoldDdc]
  simp

private lemma reference_horizontal {N A : Type} [NormedAddCommGroup N] [NormedSpace ℂ N]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A]
    (Z : N → A) (p : N) (hZ : ContDiffAt ℂ 2 Z p)
    (hl : ∀ᶠ y in 𝓝 p, inner ℂ (Z p) (Z y) = 1) (v : N) :
    inner ℂ (Z p) (fderiv ℂ Z p v) = 0 := by
  have hconst : (innerSL ℂ (Z p)) ∘ Z =ᶠ[𝓝 p] fun _ => (1 : ℂ) := hl
  have hd := hconst.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp p (innerSL ℂ (Z p)).differentiableAt (hZ.differentiableAt (by decide)),
    ContinuousLinearMap.fderiv, fderiv_fun_const] at hd
  exact DFunLike.congr_fun hd v

/-- Use one smooth potential at each center and positive scale. The
reference metric and reference volume are independent of both. -/
theorem native_disc_marking_reference : nativeDiscMarkingReferenceContract := by
  intro hlev F _ _ _ Y _ _ _ k V hv hw X _ _ _ σ S j n htest o t ht ht'
  obtain ⟨C, H, K, g, hg, hμ, he, hj, d, P, hP, hp, hb, hcharts⟩ := htest
  let N := EuclideanSpace ℂ (Fin (n + 1))
  let A := EuclideanSpace ℂ (Fin k)
  let J : S → Y := j ∘ Subtype.val
  let w := V o
  let c := 1 - t ^ 2
  let u := fun x : S => ‖inner ℂ w (V (J x))‖ ^ 2
  have hu (x) : u x ∈ Icc (0 : ℝ) 1 := by
    have h := norm_inner_le_norm (𝕜 := ℂ) w (V (J x))
    have hw' : ‖w‖ = 1 := hv o
    rw [hw', hv, one_mul] at h
    exact ⟨sq_nonneg _, pow_le_one₀ (norm_nonneg _) h⟩
  have hs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ (fun y => ‖inner ℂ w (V y)‖ ^ 2) := by
    intro y
    obtain ⟨Z, hz⟩ := section_lifts V hw y
    exact section_smooth V hv (innerSL ℂ w) 1 (innerSL ℂ w).contDiff
      (by intro r z; rw [_root_.map_smul, pow_one, smul_eq_mul]) y Z
      hz.self_of_nhds.2.2 (hz.mono fun _ h' => h'.1)
  have hq : ContMDiff 𝓘(ℝ, N) 𝓘(ℝ) ∞ (fun x => 1 - c * u x) :=
    contMDiff_const.sub (contMDiff_const.mul (hs.comp
      (SchwarzPotential.contMDiff_real_of_complex hj)))
  let L : C^∞⟮𝓘(ℝ, N), S; ℝ⟯ :=
    ⟨fun x => (1 / 2 : ℝ) * Real.log (1 - c * u x), by
      refine contMDiff_const.mul ?_
      intro x
      exact (Real.contDiffAt_log.mpr (height_range ht ht' (hu x)).1.ne').contMDiffAt.comp x
        (hq x)⟩
  let B := manifoldDdc canonicalRealTangentJ L L.contMDiff
  have hdir (γ : N → S) (p : N) (hγ : ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, N) ∞ γ p)
      (Z : N → A) (hz : ContDiffAt ℂ 2 Z p) (hZ : Z p = V (J (γ p)))
      (hl : ∀ᶠ y in 𝓝 p, (∃ r : ℂ, V (J (γ y)) = r • Z y) ∧ inner ℂ (Z p) (Z y) = 1)
      (v : N) :
      let z := fderiv ℂ Z p v
      let U := mfderiv 𝓘(ℝ, N) 𝓘(ℝ, N) γ p v
      let δ := 1 - c * u (γ p)
      let r := 1 / δ * ‖z‖ ^ 2 - c / δ ^ 2 * ‖inner ℂ z w‖ ^ 2
      B (γ p) ![U, canonicalRealTangentJ (γ p) U] = r - ‖z‖ ^ 2 ∧ 0 ≤ r := by
    have hξ : ∀ᶠ y in 𝓝 p, (u ∘ γ) y = ‖inner ℂ w (Z y)‖ ^ 2 / ‖Z y‖ ^ 2 := by
      filter_upwards [hl] with y hy
      obtain ⟨r, hr⟩ := hy.1
      exact ray_formula w (hv _) hr
    have h₀ := reference_line hlev Z p v w (u ∘ γ) t ht ht' hz
      ((congrArg norm hZ).trans (hv _)) (hv o) hξ (hu _)
      (reference_horizontal Z p hz (hl.mono fun _ h' => h'.2) v)
    have h₁ := (native_disc_intrinsic_levi L γ p (⇑L ∘ γ) hγ .rfl).2 v
    exact ⟨h₁.symm.trans h₀.1, h₀.2⟩
  have hpos (x : S) (v : TangentSpace 𝓘(ℝ, N) x) :
      0 ≤ g.inner x v v + B x ![v, canonicalRealTangentJ x v] := by
    obtain ⟨γ, p, hγ, rfl, hsur, _, hmetric⟩ := hcharts x
    obtain ⟨a, rfl⟩ := hsur v
    obtain ⟨Z, hz⟩ := section_lifts V hw (J (γ p))
    have hG := (hj (γ p)).comp p hγ
    have hcomp : ContDiffAt ℂ 2 (Z ∘ (J ∘ γ)) p :=
      contMDiffAt_iff_contDiffAt.mp ((hz.self_of_nhds.2.1.comp p hG).of_le (by simp))
    obtain ⟨Q, hQ, hQp, hl, _⟩ := tangent_normalize (V ∘ J ∘ γ) (Z ∘ J ∘ γ) p
      (hv _) hcomp (hG.continuousAt.eventually (hz.mono fun _ hh => hh.1))
    have hd := hdir γ p hγ Q hQ hQp hl a
    rw [hmetric Q hQ hQp hl a, hd.1, ← add_sub_assoc, add_sub_cancel_left]
    exact hd.2
  choose m hm hval using fun i : Fin (n + 1) =>
    reference_metric g hg L hpos (i.val : ℝ) (Nat.cast_nonneg _)
  refine ⟨C, H, K, g, m, hm, hμ, he, hj, d, P, hP, hp, hb, ae_of_all _ ?_⟩
  intro x
  obtain ⟨γ, p, hγ, rfl, _, hi, hmetric⟩ := hcharts x
  refine ⟨γ, p, hγ, rfl, hi, ?_⟩
  intro Z hz hZ hl D v U
  have h₀ := hmetric Z hz hZ hl v
  refine ⟨h₀, ?_⟩
  intro i
  have h₁ := (hdir γ p hγ Z hz hZ hl v).1
  rw [hval, h₀, h₁]
  dsimp only [D, u, w, c, J, Function.comp_def]
  ring

end DifferentialGeometry.PDE.RicciFlow
end
