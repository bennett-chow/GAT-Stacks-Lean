/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicShortLoopRotationScale

/-! # Actual dense near-translation launches at one controlled radius

A geometric sequence of radii turns the dimension-only nested approximation
count into the fixed-density family required by the rotation-gap argument.
The original exponential chart and curvature bound remain unchanged.
-/

noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Curvature Connection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- A dimensional finite sequence of scales produces actual launches with
rotation below eta, radius below rho, and fixed density rho/8 on B_(rho/2).
The assumptions use only the largest candidate radius, so they can be imposed
before the compactness argument selects its index. -/
theorem exists_intrinsicShortLoop_dense_scale
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
    {K : ℝ} (hK : 0 < K)
    (hsec : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
      |sectionalCurvature g p v w| ≤ K) (p : M)
    {R : ℝ} (hR : R ≤ sectionalControlRadius (Module.finrank ℝ E) / Real.sqrt K)
    (hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : E) R))
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) E)
    (e : ∀ x : E, E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) x)
    (he : ∀ w, ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞
      (fun x => (⟨x, e x w⟩ : TangentBundle 𝓘(ℝ, E) E)))
    (ho : ∀ x v w, G.inner x (e x v) (e x w) = inner ℝ v w)
    (hframe : ∀ x ∈ Metric.ball (0 : E) R, ∀ X w : E,
      let Z := (LeviCivita G) (fun y => e y w) x
        ((NormedSpace.fromTangentSpace x).symm X)
      Real.sqrt (G.inner x Z Z) ≤ 18 * K * ‖x‖ * ‖X‖ * ‖w‖)
    (hmetric : ∀ x ∈ Metric.ball (0 : E) R, ∀ v w : E,
      G.inner x v w = intrinsicFrameMetric g hEnorm p x v w)
    (hrad : ∀ x w t, (LeviCivita G).derivAlongWithin (fun s : ℝ => s • x)
      (fun s => e (s • x) w) univ t = 0)
    (hcomp : ∀ x ∈ Metric.ball (0 : E) R, ∀ v : E,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ G.inner x v v ∧ G.inner x v v ≤ 2 * ‖v‖ ^ 2)
    {η D : ℝ} (hη : 0 < η) (hηsmall : η ≤ 1 / 1000) (hD : 0 < D)
    (hdist : ∀ q : M, Manifold.riemannianEDist I p q ≤ ENNReal.ofReal D) :
    let N := LinearIsometryEquiv.nestedApproximationCount (Module.finrank ℝ E) (η / 2)
    let L := 2 * (64 : ℝ) ^ N * D
    20 * L < R → K * L ^ 2 ≤ η ^ 2 →
    ∃ ρ : ℝ, 0 < ρ ∧ 128 * D ≤ ρ ∧ ρ ≤ L ∧ 20 * ρ < R ∧ K * ρ ^ 2 ≤ η ^ 2 ∧
      ∀ v : E, ‖v‖ < ρ / 2 → ∃ a : IntrinsicShortLoop g hEnorm p R,
        ‖(a : E)‖ < ρ ∧
        ‖(intrinsicShortLoopRotation g hEnorm p hloc G e ho hmetric a).toContinuousLinearMap -
          ContinuousLinearMap.id ℝ E‖ < η ∧ ‖(a : E) - v‖ ≤ ρ / 8 := by
  dsimp only
  let N := LinearIsometryEquiv.nestedApproximationCount (Module.finrank ℝ E) (η / 2)
  let r : ℕ → ℝ := fun i => 2 * (64 : ℝ) ^ i * D
  intro hbudget hcurv
  change 20 * r N < R at hbudget
  change K * (r N) ^ 2 ≤ η ^ 2 at hcurv
  have hrpos (i : ℕ) : 0 < r i := by dsimp only [r]; positivity
  have hrmono : Monotone r := by
    intro i j hij
    dsimp only [r]
    gcongr
    norm_num
  have hr0 : D < r 0 := by dsimp only [r]; norm_num; linarith
  have hrsucc (i : ℕ) : r (i + 1) = 64 * r i := by
    dsimp only [r]
    rw [pow_succ]
    ring
  have hb : ∀ i < N, 3 * (r (i + 1) + r i) < R := by
    intro i hi
    have hh := hrmono (show i + 1 ≤ N by omega)
    have hh' := hrmono (show i ≤ N by omega)
    linarith [hrpos N]
  obtain ⟨i, hi, hdensity⟩ := exists_intrinsicShortLoop_rotation_scale
    g hEnorm hK hsec p hR hloc G e he ho hframe hmetric hrad hcomp
    (show 0 < η / 2 by positivity) hD.le hdist r hrmono hr0 hb
  let ρ := r (i + 1)
  have hρ : 0 < ρ := hrpos _
  have hρle : ρ ≤ r N := hrmono (by omega)
  have hρlower : 128 * D ≤ ρ := by
    have hh := hrmono (show 1 ≤ i + 1 by omega)
    change 2 * (64 : ℝ) ^ 1 * D ≤ ρ at hh
    norm_num at hh
    exact hh
  have hρbudget : 20 * ρ < R := lt_of_le_of_lt (by gcongr) hbudget
  have hKρ : K * ρ ^ 2 ≤ η ^ 2 := (by gcongr : K * ρ ^ 2 ≤ K * (r N) ^ 2).trans hcurv
  have hratio : ρ = 64 * r i := hrsucc i
  have hDi : D < r i := hr0.trans_le (hrmono (Nat.zero_le i))
  refine ⟨ρ, hρ, hρlower, hρle, hρbudget, hKρ, ?_⟩
  intro v hv
  obtain ⟨a, han, hav, haδ⟩ := hdensity v (by change ‖v‖ + D < ρ; linarith)
  have herror : 108 * K * ρ * r i ≤ 108 * η ^ 2 := by
    calc
      _ ≤ 108 * K * ρ * ρ := by gcongr; exact hrmono (Nat.le_succ i)
      _ = 108 * (K * ρ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hKρ (by norm_num)
  have hηsq : η ^ 2 ≤ η / 1000 := by nlinarith
  refine ⟨a, by change ‖(a : E)‖ ≤ ‖v‖ + D + r i at han; linarith, ?_, ?_⟩
  · change _ ≤ η / 2 + 108 * K * ρ * r i at haδ
    linarith
  · linarith

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
