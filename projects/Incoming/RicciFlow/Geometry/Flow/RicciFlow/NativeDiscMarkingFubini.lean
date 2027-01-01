/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingReference

/-! # The induced Fubini–Study metric on a holomorphic immersion -/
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

/-- An immersion and a homogeneous boundary equation. The remaining
volume estimates are tested on the induced metric. -/
def nativeDiscFubiniPiece {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    {X : Type*} [TopologicalSpace X]
    [T2Space X] [MeasurableSpace X]
    (test : Measure X → Prop) (S : Set X) (ι : X → Y) {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k))
    (n : ℕ) : Prop :=
  let N := EuclideanSpace ℂ (Fin (n + 1))
  ∃ C : ChartedSpace N S, letI : ChartedSpace N S := C
  ∃ H : IsManifold 𝓘(ℂ, N) ∞ S, letI : IsManifold 𝓘(ℂ, N) ∞ S := H
  ∃ K : SigmaCompactSpace S, letI : SigmaCompactSpace S := K
  letI : MeasurableSpace S := borel S
  let j : S → Y := ι ∘ Subtype.val
  ContMDiff 𝓘(ℂ, N) 𝓘(ℂ, F) ∞ j ∧
  ∃ (d : ℕ) (P : EuclideanSpace ℂ (Fin k) → ℂ), ContDiff ℂ ∞ P ∧
    (∀ (r : ℂ) z, P (r • z) = r ^ d * P z) ∧
    (∀ x ∈ closure S, x ∈ S ↔ P (V (ι x)) ≠ 0) ∧
    (∀ x, Function.Injective (mfderiv 𝓘(ℝ, N) 𝓘(ℝ, F) j x)) ∧
    ∀ g : SmoothRiemannianMetric 𝓘(ℝ, N) S, CanonicalKahlerPotential.IsKahler g →
      (∀ (γ : N → S) (p : N), ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, N) ∞ γ p →
        let A := EuclideanSpace ℂ (Fin k)
        let G := j ∘ γ
        ∀ Z : N → A, ContDiffAt ℂ 2 Z p → Z p = V (G p) →
          (∀ᶠ y in 𝓝 p, (∃ r : ℂ, V (G y) = r • Z y) ∧ inner ℂ (Z p) (Z y) = 1) →
          ∀ u : N, let U := mfderiv 𝓘(ℝ, N) 𝓘(ℝ, N) γ p u
            g.inner (γ p) U U = ‖fderiv ℂ Z p u‖ ^ 2) →
      let μ := riemannianVolumeMeasure 𝓘(ℝ, N) S g
      IsFiniteMeasure μ ∧ test (μ.map Subtype.val)

/-- Construct the induced metric by gluing projective potentials,
then apply the volume estimates to that same metric. -/
def nativeDiscMarkingFubiniContract : Prop :=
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
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    (_h : SmoothRiemannianMetric 𝓘(ℝ, F) Y)
    {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k)),
    (∀ y, ‖V y‖ = 1) →
    (∀ y, let q := chartAt F y
      let A := EuclideanSpace ℂ (Fin k)
      ∃ (W : F → A) (L : A →L[ℂ] ℂ), AnalyticAt ℂ W (q y) ∧
        Function.Injective (fderiv ℂ W (q y)) ∧
        (∀ᶠ x in 𝓝 y, L (W (q x)) = 1 ∧ ∃ r : ℂ, V x = r • W (q x))) →
    ∀ {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
      (test : Measure X → Prop) (S : Set X) (j : X → Y) (n : ℕ),
      nativeDiscFubiniPiece (F := F) test S j V n →
      ∃ σ : Measure X, IsFiniteMeasure σ ∧ test σ ∧ nativeDiscReferenceTrace (F := F) σ S j V n

open FCapacityPotentialRicciFlowProof FCapacityPotentialRicciFlow
open FCapacityCanonicalApproximation
open private section_lifts section_smooth
  from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingSection
open private ray_formula from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRays
open private reference_horizontal from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingReference
open private tangent_normalize from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingTangent
open private smooth_extension from RicciFlow.Geometry.Flow.RicciFlow.NativeHermitianTest

private lemma fubini_scalar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : E → ℂ) (x : E) (hf : ContDiffAt ℂ 2 F x) (hx : F x ≠ 0) :
    let s := fun y => ‖F y‖ ^ 2
    ContDiffAt ℝ 2 (Real.log ∘ s) x ∧ ∀ w, nativeDiscLevi (Real.log ∘ s) x w = 0 := by
  intro s
  let u := Real.log ∘ s
  have h (G : E → ℂ) (hg : ContDiffAt ℂ 2 G x) (hn : G x ≠ 0) :
      ContDiffAt ℝ 2 (fun y => Real.log (‖G y‖ ^ 2)) x ∧
        ∀ w, 0 ≤ nativeDiscLevi (fun y => Real.log (‖G y‖ ^ 2)) x w := by
    simpa only [Fintype.sum_unique] using native_disc_log_sum (fun _ : Unit => G) x
      (fun _ => hg) ⟨(), hn⟩
  obtain ⟨hu, hp⟩ := h F hf hx
  have he : (fun y => Real.log (‖(F y)⁻¹‖ ^ 2)) = (fun y => u y + (-2) * u y + 0) := by
    ext y
    simp only [u, s, Function.comp_apply, norm_inv, inv_pow, Real.log_inv]
    ring
  refine ⟨hu, ?_⟩
  intro w
  have hl := (h (fun y => (F y)⁻¹) (hf.inv hx) (inv_ne_zero hx)).2 w
  rw [he, (native_disc_affine_levi u u x (-2) 0 hu hu).2 w] at hl
  have h₀ : 0 ≤ nativeDiscLevi u x w := hp w
  change nativeDiscLevi u x w = 0
  linarith only [hl, h₀]

private lemma fubini_line (hp :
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
    (Z : N → A) (p v : N) (w : A) (q : N → ℝ)
    (hZ : ContDiffAt ℂ 2 Z p) (hz : ‖Z p‖ = 1)
    (hl : ∀ᶠ y in 𝓝 p, inner ℂ (Z p) (Z y) = 1)
    (hq : 0 < q p) (he : ∀ᶠ y in 𝓝 p, q y = ‖inner ℂ w (Z y)‖ ^ 2 / ‖Z y‖ ^ 2) :
    nativeDiscLevi (fun y => (-(1 / 2) : ℝ) * Real.log (q y)) p v =
      ‖fderiv ℂ Z p v‖ ^ 2 := by
  let f := fun y => inner ℂ w (Z y)
  let s := fun y => ‖f y‖ ^ 2
  let t := fun z : A => ‖z‖ ^ 2
  have hf : ContDiffAt ℂ 2 f p := (innerSL ℂ w).contDiff.contDiffAt.comp p hZ
  have hn : f p ≠ 0 := by
    rw [he.self_of_nhds] at hq
    intro h
    change inner ℂ w (Z p) = 0 at h
    simp [h] at hq
  obtain ⟨hs, hzero⟩ := fubini_scalar f p hf hn
  have h₀ := hp (Z p) (fderiv ℂ Z p v) (Z p) hz (reference_horizontal Z p hZ hl v)
    hz 1 one_pos le_rfl 0 ⟨le_rfl, zero_le_one⟩
  simp only [sub_zero, zero_mul, one_mul, zero_div, add_zero] at h₀
  have ht := native_disc_pullback Z (Real.log ∘ t) p hZ (h₀.1.of_le (by decide))
  have hloc : ∀ᶠ y in 𝓝 p, 0 < s y ∧ 0 < (t ∘ Z) y ∧
      q y = s y / (1 * (t ∘ Z) y ^ 1) := by
    have h₁ : ContinuousAt s p := hf.continuousAt.norm.pow 2
    have h₂ : ContinuousAt (t ∘ Z) p := hZ.continuousAt.norm.pow 2
    filter_upwards [he, h₁.eventually (Ioi_mem_nhds (pow_pos (norm_pos_iff.mpr hn) 2)),
      h₂.eventually (Ioi_mem_nhds (show 0 < (t ∘ Z) p by simp [t, hz]))] with y hy ha hb
    exact ⟨ha, hb, by rw [one_mul, pow_one]; exact hy⟩
  have h := (native_disc_log_ratio s (t ∘ Z) q p 1 (-(1 / 2)) 1 one_pos hs ht.1 hloc).2 v
  rw [h, hzero, Nat.cast_one, one_mul, ← Function.comp_assoc, ht.2]
  dsimp only [nativeDiscLevi, Function.comp_def, t]
  linarith only [h₀.2.1]

local notation "J₀" => canonicalRealTangentJ (E := E) (M := M)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

omit [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℂ E] in
private lemma fubini_chart (x : M) :
    ∃ (γ : E → M) (p : E), ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ γ p ∧ γ p = x ∧
      Function.Bijective (mfderiv II II γ p) := by
  let q := chartAt E x
  have hq := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) x
  have hr := ComplexManifold.maximalAtlas_real hq
  have hd : q.MDifferentiable II II :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hr).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hr).mdifferentiableOn (by simp)⟩
  have hx : x ∈ q.source := mem_chart_source E x
  exact ⟨q.symm, q x, contMDiffAt_symm_of_mem_maximalAtlas hq (q.map_source hx),
    q.left_inv hx, hd.symm.mfderiv_bijective (q.map_source hx)⟩

omit [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℂ E] in
private lemma fubini_unique (A B : DifferentialForm II M 2)
    (ha : FCapacityCanonicalApproximation.IsReal11 A)
    (hb : FCapacityCanonicalApproximation.IsReal11 B) (x : M)
    (h : ∀ v : TangentSpace II x, A x ![v, J₀ x v] = B x ![v, J₀ x v]) :
    A x = B x := by
  let a := A.twistedBilinear J₀ x
  let b := B.twistedBilinear J₀ x
  have hd (v : TangentSpace II x) : a v v = b v v := by
    simpa only [a, b, DifferentialForm.twistedBilinear_apply] using h v
  have he (v w : TangentSpace II x) : a v w = b v w := by
    have h₁ : a w v = a v w := A.twistedBilinear_symm J₀ canonicalRealTangentJ_sq ha x w v
    have h₂ : b w v = b v w := B.twistedBilinear_symm J₀ canonicalRealTangentJ_sq hb x w v
    have hh := hd (v + w)
    simp only [_root_.map_add, _root_.add_apply, h₁, h₂, hd] at hh
    linarith only [hh]
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  have hh := he (v 0) (J₀ x (J₀ x (J₀ x (v 1))))
  simp only [a, b, DifferentialForm.twistedBilinear_apply, canonicalJ_four] at hh
  exact (congrArg (A x) hv).trans (hh.trans (congrArg (B x) hv).symm)

omit [T2Space M] [SigmaCompactSpace M] in
private lemma fubini_glue (L : M → Sc)
    (B : M → DifferentialForm II M 2)
    (hb : ∀ x, B x = manifoldDdc J₀ (L x) (L x).contMDiff)
    (he : ∀ x, ∀ᶠ y in 𝓝 x, B y y = B x y)
    (hp : ∀ x, FCapacityCanonicalApproximation.PosAt (B x) x) :
    ∃ g : SmoothRiemannianMetric II M, CanonicalKahlerPotential.IsKahler g ∧
      ∀ x v, g.inner x v v = B x x ![v, J₀ x v] := by
  let α : DifferentialForm II M 2 := ⟨fun x => B x x, by
    intro x
    apply ((B x).contMDiff x).congr_of_eventuallyEq
    filter_upwards [he x] with y hy
    exact congrArg (fun v : TangentSpace II y [⋀^Fin 2]→L[ℝ] ℝ =>
      TotalSpace.mk' (E := fun z : M => TangentSpace II z [⋀^Fin 2]→L[ℝ] ℝ)
        (E [⋀^Fin 2]→L[ℝ] ℝ) y v) hy⟩
  have h₁ : FCapacityCanonicalApproximation.IsReal11 α := by
    intro x
    change ∀ v w, B x x ![J₀ x v, J₀ x w] = B x x ![v, w]
    rw [hb]
    exact isReal11_manifoldDdc (L x).contMDiff x
  have hc : DifferentialForm.exteriorDerivative α = 0 := by
    apply ContMDiffSection.ext
    intro x
    rw [DifferentialForm.exteriorDerivative_congr_of_eventuallyEq
      (α := α) (α' := B x) (he x), hb, exteriorDerivative_manifoldDdc]
  have hm := metricOfForm_formMetric α h₁ hp
  refine ⟨_, ⟨metricOfForm_hermitian hm, ?_⟩, fun x v => hm x v v⟩
  rwa [metricOfForm_canonicalFundamentalForm hm]

section
variable {N A : Type} [NormedAddCommGroup N] [NormedSpace ℂ N] [FiniteDimensional ℂ N]
  [NormedAddCommGroup A] [InnerProductSpace ℂ A]
  {S : Type*} [TopologicalSpace S] [ChartedSpace N S] [IsManifold 𝓘(ℂ, N) ∞ S] [T2Space S]
local notation "I₀" => 𝓘(ℝ, N)
local notation "J₁" => canonicalRealTangentJ (E := N) (M := S)

private lemma fubini_metric (hp :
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
    (W : S → A) (hv : ∀ x, ‖W x‖ = 1)
    (hs : ∀ b, ContMDiff I₀ 𝓘(ℝ) ∞ (fun x => ‖inner ℂ (W b) (W x)‖ ^ 2))
    (hcharts : ∀ x : S, ∃ (γ : N → S) (p : N),
      ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, N) ∞ γ p ∧ γ p = x ∧
      Function.Surjective (mfderiv I₀ I₀ γ p) ∧
      ∃ Z : N → A, ContDiffAt ℂ 2 Z p ∧ Z p = W (γ p) ∧
        (∀ᶠ y in 𝓝 p, (∃ r : ℂ, W (γ y) = r • Z y) ∧ inner ℂ (Z p) (Z y) = 1) ∧
        ∀ v, v ≠ 0 → 0 < ‖fderiv ℂ Z p v‖ ^ 2) :
    ∃ g : SmoothRiemannianMetric I₀ S, CanonicalKahlerPotential.IsKahler g ∧
      ∀ (γ : N → S) (p : N), ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, N) ∞ γ p →
        ∀ Z : N → A, ContDiffAt ℂ 2 Z p → Z p = W (γ p) →
          (∀ᶠ y in 𝓝 p, (∃ r : ℂ, W (γ y) = r • Z y) ∧ inner ℂ (Z p) (Z y) = 1) →
          ∀ u : N, let U := mfderiv I₀ I₀ γ p u
            g.inner (γ p) U U = ‖fderiv ℂ Z p u‖ ^ 2 := by
  let q := fun b x => ‖inner ℂ (W b) (W x)‖ ^ 2
  let H := fun b x => (-(1 / 2) : ℝ) * Real.log (q b x)
  have hpos (b : S) : 0 < q b b := by simp [q, inner_self_eq_norm_sq_to_K, hv]
  have ext (b : S) : ∃ f : C^∞⟮I₀, S; ℝ⟯, (⇑f =ᶠ[𝓝 b] H b) := by
    have ho : IsOpen {x | 0 < q b x} := isOpen_lt continuous_const (hs b).continuous
    obtain ⟨f, he⟩ := smooth_extension isCompact_singleton ho
      (singleton_subset_iff.mpr (hpos b)) (H b) (fun x hx =>
        contMDiffAt_const.mul ((Real.contDiffAt_log.mpr
          (show 0 < q b x from hx).ne').contMDiffAt.comp x (hs b x)))
    exact ⟨f, he b (mem_singleton _)⟩
  choose L hL using ext
  let B := fun b => manifoldDdc J₁ (L b) (L b).contMDiff
  have hval (γ : N → S) (p : N) (hγ : ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, N) ∞ γ p)
      (Z : N → A) (hz : ContDiffAt ℂ 2 Z p) (hZ : Z p = W (γ p))
      (hl : ∀ᶠ y in 𝓝 p, (∃ r : ℂ, W (γ y) = r • Z y) ∧ inner ℂ (Z p) (Z y) = 1)
      (b : S) (hb : 0 < q b (γ p)) (he : ⇑(L b) =ᶠ[𝓝 (γ p)] H b) (v : N) :
      let U := mfderiv I₀ I₀ γ p v
      B b (γ p) ![U, J₁ (γ p) U] = ‖fderiv ℂ Z p v‖ ^ 2 := by
    have hq : ∀ᶠ y in 𝓝 p, (q b ∘ γ) y = ‖inner ℂ (W b) (Z y)‖ ^ 2 / ‖Z y‖ ^ 2 := by
      filter_upwards [hl] with y hy
      obtain ⟨r, hr⟩ := hy.1
      exact ray_formula (W b) (hv _) hr
    have h₁ := fubini_line hp Z p v (W b) (q b ∘ γ) hz
      ((congrArg norm hZ).trans (hv _)) (hl.mono fun _ hy => hy.2) hb hq
    have h₂ := (native_disc_intrinsic_levi (L b) γ p (H b ∘ γ) hγ
      (he.symm.comp_tendsto hγ.continuousAt)).2 v
    exact h₂.symm.trans h₁
  have he (x : S) : ∀ᶠ y in 𝓝 x, B y y = B x y := by
    filter_upwards [(hs x x).continuousAt.eventually (Ioi_mem_nhds (hpos x)),
      (hL x).eventuallyEq_nhds] with y hy hl
    apply fubini_unique _ _ (isReal11_manifoldDdc (L y).contMDiff)
      (isReal11_manifoldDdc (L x).contMDiff)
    obtain ⟨γ, p, hγ, rfl, hsur, Z, hz, hZ, hloc, _⟩ := hcharts y
    intro u
    obtain ⟨v, rfl⟩ := hsur u
    have eq := hval γ p hγ Z hz hZ hloc
    exact (eq _ (hpos _) (hL _) v).trans (eq x hy hl v).symm
  have hstrict (x : S) : FCapacityCanonicalApproximation.PosAt (B x) x := by
    obtain ⟨γ, p, hγ, rfl, hsur, Z, hz, hZ, hloc, hd⟩ := hcharts x
    intro u hu
    obtain ⟨v, rfl⟩ := hsur u
    rw [hval γ p hγ Z hz hZ hloc _ (hpos _) (hL _) v]
    exact hd v (fun h => hu (by rw [h]; exact (mfderiv I₀ I₀ γ p).map_zero))
  obtain ⟨g, hg, hdiag⟩ := fubini_glue L B (fun _ => rfl) he hstrict
  refine ⟨g, hg, ?_⟩
  intro γ p hγ Z hz hZ hl u
  exact (hdiag _ _).trans (hval γ p hγ Z hz hZ hl _ (hpos _) (hL _) u)

end

/-- Construct the reference metric on an immersed piece. The only
remaining use of volume data is after the form has been glued. -/
theorem native_disc_marking_fubini : nativeDiscMarkingFubiniContract := by
  intro hlev F _ _ _ Y _ _ _ _ _ h k V hv hw X _ _ _ _ test S j n htest
  obtain ⟨C, H, K, hj, d, P, hP, hp, hb, hi, hmass⟩ := htest
  let N := EuclideanSpace ℂ (Fin (n + 1))
  let A := EuclideanSpace ℂ (Fin k)
  let J : S → Y := j ∘ Subtype.val
  let W := V ∘ J
  have hj' := SchwarzPotential.contMDiff_real_of_complex hj
  have hs (b : S) : ContMDiff 𝓘(ℝ, N) 𝓘(ℝ) ∞ (fun x => ‖inner ℂ (W b) (W x)‖ ^ 2) := by
    have hf : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ (fun y => ‖inner ℂ (W b) (V y)‖ ^ 2) := by
      intro y
      obtain ⟨Z, hz⟩ := section_lifts V hw y
      exact section_smooth V hv (innerSL ℂ (W b)) 1 (innerSL ℂ (W b)).contDiff
        (by intro r z; rw [_root_.map_smul, pow_one, smul_eq_mul]) y Z
        hz.self_of_nhds.2.2 (hz.mono fun _ h' => h'.1)
    exact hf.comp hj'
  obtain ⟨hZ, D, hD, hcmp, _⟩ := native_disc_marking_comparison.{_, _, 0} h V hv hw
  have hchart (x : S) : ∃ (γ : N → S) (p : N),
      ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, N) ∞ γ p ∧ γ p = x ∧
      Function.Surjective (mfderiv 𝓘(ℝ, N) 𝓘(ℝ, N) γ p) ∧
      Function.Injective (mfderiv 𝓘(ℝ, N) 𝓘(ℝ, F) (J ∘ γ) p) := by
    obtain ⟨γ, p, hγ, he, hbij⟩ := fubini_chart (E := N) x
    refine ⟨γ, p, hγ, he, hbij.2, ?_⟩
    have hr := mdifferentiableAt_real_of_complex (hγ.mdifferentiableAt (by simp))
    rw [mfderiv_comp p ((hj' _).mdifferentiableAt (by simp)) hr]
    exact (hi _).comp hbij.1
  obtain ⟨g, hg, hval⟩ := fubini_metric (N := N) hlev W (fun x => hv (J x)) hs (by
    intro x
    obtain ⟨γ, p, hγ, he, hsur, hinj⟩ := hchart x
    let G := J ∘ γ
    have hG : ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, F) 2 G p :=
      ((hj _).comp p hγ).of_le (by simp)
    obtain ⟨Z, hz, hloc⟩ := hZ (G p)
    have hcomp : ContDiffAt ℂ 2 (Z ∘ G) p :=
      contMDiffAt_iff_contDiffAt.mp ((hz.of_le (by simp)).comp p hG)
    obtain ⟨Q, hQ, hQp, hl, _⟩ := tangent_normalize (V ∘ G) (Z ∘ G) p
      (hv _) hcomp (hG.continuousAt.eventually hloc)
    refine ⟨γ, p, hγ, he, hsur, Q, hQ, hQp, hl, ?_⟩
    have hh := hcmp G p Q hG hQ ((congrArg norm hQp).trans (hv _))
      (hl.mono fun _ h' => h'.1)
    intro v hne
    have hpos : 0 < pullbackMetricCoefficients h G p v v := by
      rw [pullbackMetricCoefficients_apply]
      apply h.pos
      intro hv'
      exact hne (hinj (hv'.trans (_root_.map_zero _).symm))
    exact pos_of_mul_pos_right (hpos.trans_le (hh v)) hD.le)
  obtain ⟨hfin, htest'⟩ := hmass g hg hval
  let : MeasurableSpace S := borel S
  let μ := riemannianVolumeMeasure 𝓘(ℝ, N) S g
  let : IsFiniteMeasure μ := hfin
  refine ⟨μ.map Subtype.val, inferInstance, htest', C, H, K, g, hg, hfin, rfl, hj,
    d, P, hP, hp, hb, ?_⟩
  intro x
  obtain ⟨γ, p, hγ, rfl, hsur, hinj⟩ := hchart x
  exact ⟨γ, p, hγ, rfl, hsur, hinj, hval γ p hγ⟩

end DifferentialGeometry.PDE.RicciFlow
end
