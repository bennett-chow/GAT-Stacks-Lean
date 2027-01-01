/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.ClosedPointedLimit
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.BallImage
import DifferentialGeometry.Geometry.Curvature.RiemannPerturbation
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Pullback
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Restriction
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models

/-!
# Uniformly small curvature on actual terminal cylinders

One stationary flat closed pointed flow limit gives small source curvature
on every fixed terminal spatial ball, uniformly through the closed past
time interval. Canonical terminal convergence supplies an actual compact
inverse image of the ambient source ball. The time-uniform second-derivative
convergence uses the same pointed maps and the original subsequence.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Pseudolocality.Compactness.ClosedPointedFlowLimit

universe u uE uH

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

section Normed
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] : IsManifold I 1 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

/-- A stationary flat limit gives one eventual index for every point and
every time in a fixed actual terminal closed-ball cylinder. No source
curvature estimate is assumed. Both zero time width and zero radius are
included, and the original pointed subsequence is retained. -/
theorem eventually_curvature_small_on_terminal_cylinder_of_stationary_flat
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M}
    {T : ℝ} {hT : 0 < T} (L : ClosedPointedFlowLimit X g T hT)
    (hterminal : ∀ i, g i 0 = (X.obj i).metric)
    {τ : ℝ} (_hτ : 0 ≤ τ) (hτT : τ ≤ T)
    (hstationary : ∀ t ∈ Icc (-τ) 0, L.flow t = L.space.metric)
    (hflat : ∀ x : L.space.M, curvDerivNorm 0 L.space.metric x = 0)
    {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ t ∈ Icc (-τ) 0,
      ∀ x ∈ riemannianClosedBallOf (g (L.subseq i) 0) (X.obj (L.subseq i)).basepoint R,
        curvDerivNorm 0 (g (L.subseq i) t) x < ε := by
  let K := riemannianClosedBallOf L.space.metric L.space.basepoint (2 * (R + 1) + 1)
  have hc : RiemannianMetricComplete L.space.metric := ⟨L.complete.complete⟩
  have hK : IsCompact K := hc.closedEBall_isCompact _ _
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * (2 * (R + 1) + 1))
  have hrad : 2 * (R + 1) + 1 < ((k + 1 : ℕ) : ℝ) / 2 := by
    push_cast
    linarith
  have hKdomain : K ⊆ L.domain k := by
    intro x hx
    rw [L.domain_eq_ball]
    change riemannianEDistOf L.space.metric L.space.basepoint x ≤
      ENNReal.ofReal (2 * (R + 1) + 1) at hx
    change riemannianEDistOf L.space.metric L.space.basepoint x <
      ENNReal.ofReal (((k + 1 : ℕ) : ℝ) / 2)
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hrad)
  let KV : Set (L.domain k) := Subtype.val ⁻¹' K
  have hKV : IsCompact KV :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by simpa using hKdomain)
  let n : ℝ := Module.finrank ℝ E
  let B : ℝ := 1440 * n ^ 2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let δ := min (1 / 2 : ℝ) (ε / (B + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
  have hδB : B * δ < ε := by
    have hh := (le_div_iff₀ (by positivity : 0 < B + 1)).mp
      (min_le_right (1 / 2 : ℝ) (ε / (B + 1)))
    change δ * (B + 1) ≤ ε at hh
    nlinarith
  obtain ⟨N, hN⟩ := L.converges k KV hKV 2 δ hδ
  have href : ∀ i, (L.metricConvergence.domain i).referenceMetric =
      (L.metricConvergence.domain i).limitMetric := by
    intro i
    rw [L.canonical]
    rfl
  have hcover := L.maps.eventually_ball_subset_image_closed_ball L.metricConvergence
    href L.complete L.space.basepoint
    (A := R + 1) (R := 2 * (R + 1) + 1) (L := 2) (by norm_num) (by linarith)
  filter_upwards [eventually_ge_atTop N, hcover] with i hi hcov
  obtain ⟨hsource, hconv⟩ := hN i hi
  intro t ht x hx
  have htime : t ∈ Icc (-T) 0 := ⟨by linarith [ht.1], ht.2⟩
  have hxopen : x ∈ riemannianBallOf (X.obj (L.subseq i)).metric
      (X.obj (L.subseq i)).basepoint (R + 1) := by
    rw [hterminal] at hx
    change riemannianEDistOf (X.obj (L.subseq i)).metric
      (X.obj (L.subseq i)).basepoint x ≤ ENNReal.ofReal R at hx
    change riemannianEDistOf (X.obj (L.subseq i)).metric
      (X.obj (L.subseq i)).basepoint x < ENNReal.ofReal (R + 1)
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  rw [← L.maps.basepoint_map i] at hxopen
  obtain ⟨y, hy, rfl⟩ := hcov.2 hxopen
  let yv : L.domain k := ⟨y, hKdomain hy⟩
  let gV := L.space.metric.restrictOpen (L.domain k)
  let hV := localPullMetric (g (L.subseq i) t) (L.localMap k i hsource)
    (L.localDiffeomorph k i hsource)
  have hsup := hconv t htime
  rw [hstationary t ht] at hsup
  change metricDerivNormSupOn KV 2 hV gV gV < δ at hsup
  have hjet (a : ℕ) (ha : a ≤ 2) : metricDerivNorm a hV gV gV yv ≤ δ :=
    (derivNorm_le_sup hKV ha hV gV gV (x := yv) hy).trans hsup.le
  have hz : Real.sqrt (normSq0S gV yv 4 (metricRm04At gV yv)) = 0 := by
    have hh := curvDerivNorm_restrictOpen L.space.metric (L.domain k) 0 yv
    rw [hflat y] at hh
    change Real.sqrt (normSq0S gV yv 4 (metricRm04 gV yv)) = 0 at hh
    simpa only [metricRm04_apply] using hh
  have hb := sqrt_normSq_metricRm04At_le_of_metricDerivNorm_le gV hV yv hδhalf hjet
  rw [hz] at hb
  have hb' : curvDerivNorm 0 hV yv < ε := by
    change Real.sqrt (normSq0S hV yv 4 (metricRm04 hV yv)) < ε
    rw [metricRm04_apply]
    apply hb.trans_lt
    convert hδB using 1
    dsimp [B, n]
    ring
  have hpull : curvDerivNorm 0 hV yv =
      curvDerivNorm 0 (g (L.subseq i) t) (L.maps.map i y) := by
    change curvDerivNorm 0 (localPullMetric (g (L.subseq i) t) (L.localMap k i hsource)
      (L.localDiffeomorph k i hsource)) yv = _
    rw [curvDerivNorm_localPullMetric, L.localMap_eq]
  rwa [hpull] at hb'

end Normed

section Euclidean
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- One actual Euclidean identification of every limit slice supplies the
stationary-flat premise internally. The source cylinder, maps and
subsequence are unchanged. -/
theorem eventually_curvature_small_on_terminal_cylinder_of_euclidean_model
    {X : PointedRiemannianSeq.{u, uE, uH} I}
    {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M}
    {T : ℝ} {hT : 0 < T} (L : ClosedPointedFlowLimit X g T hT)
    (hterminal : ∀ i, g i 0 = (X.obj i).metric)
    {τ : ℝ} (hτ : 0 ≤ τ) (hτT : τ ≤ T)
    (Phi : L.space.M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ E)
    (hPhi : ∀ t ∈ Icc (-τ) 0,
      Diffeomorph.pullbackMetricCross euclideanMetric Phi = L.flow t)
    {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ t ∈ Icc (-τ) 0,
      ∀ x ∈ riemannianClosedBallOf (g (L.subseq i) 0) (X.obj (L.subseq i)).basepoint R,
        curvDerivNorm 0 (g (L.subseq i) t) x < ε := by
  have hzero : Diffeomorph.pullbackMetricCross euclideanMetric Phi = L.space.metric := by
    simpa only [L.terminal] using hPhi 0 ⟨neg_nonpos.mpr hτ, le_rfl⟩
  have hstationary : ∀ t ∈ Icc (-τ) 0, L.flow t = L.space.metric := by
    intro t ht
    exact (hPhi t ht).symm.trans hzero
  have hflat (x : L.space.M) : curvDerivNorm 0 L.space.metric x = 0 := by
    rw [← hzero, curvDerivNorm_pullbackMetricCross]
    change Real.sqrt (normSq0S euclideanMetric (Phi x) 4
      (metricRm04At euclideanMetric (Phi x))) = 0
    rw [DifferentialGeometry.Geometry.euclideanMetric_metricRm04At_eq_zero,
      (normSq0S_eq_zero_iff _ _ _ _).mpr rfl, Real.sqrt_zero]
  exact L.eventually_curvature_small_on_terminal_cylinder_of_stationary_flat
    hterminal hτ hτT hstationary hflat hR hε

end Euclidean
end RicciFlow.Pseudolocality.Compactness.ClosedPointedFlowLimit
