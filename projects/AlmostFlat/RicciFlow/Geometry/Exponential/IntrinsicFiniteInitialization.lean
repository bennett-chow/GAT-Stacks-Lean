/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.IntrinsicFiniteWeightedAtlas
import RicciFlow.Geometry.Exponential.IntrinsicWeightedAtlasConnection
import RicciFlow.Geometry.Exponential.SectionalRadialFrame

/-! # Finite-transition flat initialization from actual sectional geometry

Dimension and desired normalized torsion determine the curvature threshold
before the manifold and metric. The actual radial frame, finite subgroup,
coherent weighted coframes, and canonical flat connection are constructed.
The ordered full torsion norm is measured in the original metric.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open Exponential Curvature Connection
universe v w
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private theorem exists_center_parameters (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ > 0, 4 * τ ≤ 3 / 4000 ∧ Real.sqrt n * τ ≤ 1 / 2 ∧
      128 * Real.radialSmoothCutoffDerivativeConstant * (10 : ℝ) ^ n *
        (Real.sqrt n * τ) ≤ ε / 4 := by
  let s := Real.sqrt (n : ℝ)
  let C := Real.radialSmoothCutoffDerivativeConstant
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hC : 0 < C := Real.radialSmoothCutoffDerivativeConstant_pos
  let τ := min (3 / 16000 : ℝ)
    (min (1 / (4 * (1 + s))) (ε / (512 * (1 + s) * (1 + C) * (10 : ℝ) ^ n)))
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have ha : τ ≤ 3 / 16000 := min_le_left _ _
  have hb : τ * (4 * (1 + s)) ≤ 1 :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hc : τ * (512 * (1 + s) * (1 + C) * (10 : ℝ) ^ n) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨τ, hτ, by linarith, ?_, ?_⟩
  · change s * τ ≤ 1 / 2
    nlinarith
  change 128 * C * (10 : ℝ) ^ n * (s * τ) ≤ ε / 4
  calc
    _ = (C * s) * (128 * (10 : ℝ) ^ n * τ) := by ring
    _ ≤ ((1 + s) * (1 + C)) * (128 * (10 : ℝ) ^ n * τ) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = (τ * (512 * (1 + s) * (1 + C) * (10 : ℝ) ^ n)) / 4 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hc (by norm_num)

private theorem center_torsion_scale_bound (n : ℕ) {δ K ρ D κ ε : ℝ}
    (hδ : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2) (hK : 0 ≤ K) (hρ : 0 < ρ)
    (hD : 0 ≤ D) (hDρ : D ≤ ρ) (hKρ : K * ρ ^ 2 ≤ κ)
    (hκ : 36 * (n : ℝ) * κ ≤ ε / 4)
    (hδsmall : 128 * Real.radialSmoothCutoffDerivativeConstant * (10 : ℝ) ^ n * δ ≤ ε / 4)
    (hε : 0 < ε) :
    (2 * ((1 - δ)⁻¹ * ((n : ℝ) * (36 * K * (ρ / 4)) + δ *
      (4 * Real.radialSmoothCutoffDerivativeConstant * (10 : ℝ) ^ n / (ρ / 8))))) * D < ε := by
  have hC := Real.radialSmoothCutoffDerivativeConstant_pos
  have hi : (1 - δ)⁻¹ ≤ 2 := (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by norm_num; linarith)
  have hnon : 0 ≤ (1 - δ)⁻¹ := inv_nonneg.mpr (by linarith)
  calc
    _ ≤ (4 * ((n : ℝ) * (36 * K * (ρ / 4)) + δ *
      (4 * Real.radialSmoothCutoffDerivativeConstant * (10 : ℝ) ^ n / (ρ / 8)))) * ρ := by
        have hB : 0 ≤ (n : ℝ) * (36 * K * (ρ / 4)) + δ *
            (4 * Real.radialSmoothCutoffDerivativeConstant * (10 : ℝ) ^ n / (ρ / 8)) :=
          by positivity
        have hf : 2 * ((1 - δ)⁻¹ * ((n : ℝ) * (36 * K * (ρ / 4)) + δ *
            (4 * Real.radialSmoothCutoffDerivativeConstant * (10 : ℝ) ^ n / (ρ / 8)))) ≤
            4 * ((n : ℝ) * (36 * K * (ρ / 4)) + δ *
              (4 * Real.radialSmoothCutoffDerivativeConstant * (10 : ℝ) ^ n / (ρ / 8))) := by
          nlinarith [mul_le_mul_of_nonneg_right hi hB]
        exact mul_le_mul hf hDρ hD (by positivity)
    _ = 36 * (n : ℝ) * (K * ρ ^ 2) +
        128 * Real.radialSmoothCutoffDerivativeConstant * (10 : ℝ) ^ n * δ := by
      field_simp
      ring
    _ ≤ 36 * (n : ℝ) * κ +
        128 * Real.radialSmoothCutoffDerivativeConstant * (10 : ℝ) ^ n * δ := by gcongr
    _ ≤ ε / 4 + ε / 4 := add_le_add hκ hδsmall
    _ < ε := by linarith

private theorem curvature_diameter_scales {K D B a κ : ℝ}
    (hK : 0 < K) (hD : 0 < D) (hB : 0 < B) (ha : 0 < a)
    (hsmall : K * D ^ 2 < min (κ / B ^ 2) (a ^ 2 / (6400 * B ^ 2))) :
    K * (B * D) ^ 2 ≤ κ ∧ 20 * (B * D) < (a / Real.sqrt K) / 2 := by
  have hL : 0 < B * D := mul_pos hB hD
  have hsqrt : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  have hsq : (Real.sqrt K) ^ 2 = K := Real.sq_sqrt hK.le
  constructor
  · have hh := (lt_div_iff₀ (sq_pos_of_pos hB)).mp (hsmall.trans_le (min_le_left _ _))
    nlinarith only [hh]
  have hh := (lt_div_iff₀ (show 0 < 6400 * B ^ 2 by positivity)).mp
    (hsmall.trans_le (min_le_right _ _))
  have hlsq : (40 * (B * D) * Real.sqrt K) ^ 2 < a ^ 2 := by
    nlinarith only [hh, hsq, sq_nonneg (B * D)]
  have hh' : 40 * (B * D) * Real.sqrt K < a := by
    nlinarith only [hlsq, ha, mul_pos hL hsqrt]
  apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
  apply (lt_div_iff₀ hsqrt).mpr
  nlinarith only [hh']

/-- A dimension-only curvature-diameter threshold, also depending on the desired
normalized torsion, constructs an actual finite orthogonal coframe reduction and
its canonical smooth flat metric connection. All original geometry is retained.
The positive-dimensional Euclidean model is explicit. -/
theorem exists_uniform_intrinsic_flat_metric_connection (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ζ > 0,
      ∀ [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))]
        (H : Type v) [TopologicalSpace H] (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H)
          [I.Boundaryless]
        (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [SigmaCompactSpace M] [CompactSpace M] [Nonempty M] [PseudoEMetricSpace M]
        [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
        [CompleteSpace M] [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : M =>
          TangentSpace I x)]
      (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm (I := I) g)
      {K : ℝ} (_ : 0 < K)
      (_ : ∀ p : M, ∀ v w : TangentSpace I p, LinearIndependent ℝ ![v, w] →
        |sectionalCurvature g p v w| ≤ K)
      {D : ℝ} (_ : 0 < D)
      (_ : ∀ x y : M, Manifold.riemannianEDist I x y ≤ ENNReal.ofReal D),
      K * D ^ 2 < ζ →
      letI : IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin n))
        (TangentSpace I : M → Type _) := ⟨g.inner, g.contMDiff, hEnorm.inner_eq⟩
      ∃ J : Subgroup (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
        Finite J ∧ Nat.card J < LinearIsometryEquiv.nestedApproximationCount n (3 / 4000) ∧
      ∃ S : FiberBundle.SmoothCoframeAtlas I (EuclideanSpace ℝ (Fin n)) (TangentSpace I) M,
        (∀ i j x, x ∈ S.domain i → x ∈ S.domain j →
          (S.coframe i x).symm.trans (S.coframe j x) ∈ J) ∧
      ∃ D₀ : CovariantDerivative I (EuclideanSpace ℝ (Fin n)) (TangentSpace I : M → Type _),
        ∃ hD₀ : CovariantDerivative.ContMDiffCovariantDerivative D₀ ∞,
          letI := hD₀
          D₀ = S.covariantDerivative ∧ D₀.IsMetricCompatible ∧
          (∀ x, riemannOp D₀ x = 0) ∧
          (∀ i u x, x ∈ S.domain i → D₀ (fun y => (S.coframe i y).symm u) x = 0) ∧
          ∀ i x, x ∈ S.domain i →
            Real.sqrt (∑ j, ∑ k, ‖D₀.torsion x
              ((S.coframe i x).symm (EuclideanSpace.single j 1))
              ((S.coframe i x).symm (EuclideanSpace.single k 1))‖ ^ 2) * D < ε := by
  classical
  obtain ⟨τ, hτ, hsep, hδhalf, hδsmall⟩ := exists_center_parameters n hε
  have hcluster : Real.sqrt n * τ < 1 := by linarith
  obtain ⟨η, hη, κ₀, hκ₀, hκη, hbuild⟩ :=
    exists_uniform_intrinsicWeightedCoframeData.{v, w} n hτ hsep hcluster
  let κ := min κ₀ (ε / (144 * ((n : ℝ) + 1)))
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hκsmall : 36 * (n : ℝ) * κ ≤ ε / 4 := by
    have hh : κ * (144 * ((n : ℝ) + 1)) ≤ ε :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  let W := LinearIsometryEquiv.nestedApproximationCount n (3 / 4000)
  let N := LinearIsometryEquiv.nestedApproximationCount n (η / 2)
  let B : ℝ := 2 * (64 : ℝ)^N * (W : ℝ)
  have hW : 1 ≤ (W : ℝ) := by
    exact_mod_cast LinearIsometryEquiv.nestedApproximationCount_pos n (3 / 4000)
  have hB : 0 < B := by dsimp only [B]; positivity
  let a := sectionalControlRadius n
  have ha : 0 < a := sectionalControlRadius_pos n
  let ζ := min (κ / B^2) (a^2 / (6400 * B^2))
  have hζ : 0 < ζ := by dsimp only [ζ]; positivity
  refine ⟨ζ, hζ, ?_⟩
  intro _ H _ I _ M _ _ _ _ _ _ _ _ _ _ _ _ g hEnorm K hK hsec D hD hdiam hsmall
  let : IsContMDiffRiemannianBundle I ∞ (EuclideanSpace ℝ (Fin n))
      (TangentSpace I : M → Type _) := ⟨g.inner, g.contMDiff, hEnorm.inner_eq⟩
  let p : M := Classical.choice inferInstance
  let R := (a / Real.sqrt K) / 2
  let L := 2 * (64 : ℝ)^N * ((W : ℝ) * D)
  have hLeq : L = B * D := by dsimp only [L, B]; ring
  have hsqrt : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  have hR : R ≤ sectionalControlRadius
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) / Real.sqrt K := by
    rw [hn]
    change (a / Real.sqrt K) / 2 ≤ a / Real.sqrt K
    have : 0 < a / Real.sqrt K := div_pos ha hsqrt
    linarith
  obtain ⟨hKL', hLR'⟩ := curvature_diameter_scales hK hD hB ha hsmall
  have hKL : K * L ^ 2 ≤ κ := by rw [hLeq]; exact hKL'
  have hLR : 20 * L < R := by rw [hLeq]; exact hLR'
  obtain ⟨G, e, _, hmetric, hcomp, he0, he, ho, hrad, hframe⟩ :=
    exists_controlled_intrinsic_radial_frame g hEnorm hK hsec p
  have hloc : IsLocalDiffeomorphOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞
      (intrinsicFramedExp g hEnorm p) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) :=
    fun x => (intrinsicFrame_control_of_sectional_bound g hEnorm hK hsec p).2
      ⟨x, Metric.ball_subset_ball hR x.property⟩
  have hmetric' (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.ball 0 R) :=
    hmetric x (by simpa only [hn] using (show ‖x‖ ≤ R from
      (by simpa only [Metric.mem_ball, dist_zero_right] using hx : ‖x‖ < R).le))
  have hcomp' (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Metric.ball 0 R) :=
    hcomp x (by simpa only [hn] using (show ‖x‖ ≤ R from
      (by simpa only [Metric.mem_ball, dist_zero_right] using hx : ‖x‖ < R).le))
  have hframe' : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R,
      ∀ X u : EuclideanSpace ℝ (Fin n),
      let Z := (LeviCivita G) (fun y => e y u) x ((NormedSpace.fromTangentSpace x).symm X)
      Real.sqrt (G.inner x Z Z) ≤ 18 * K * ‖x‖ * ‖X‖ * ‖u‖ := by
    simpa only [hn] using hframe
  have hKL₀ : K * L ^ 2 ≤ κ₀ := hKL.trans (min_le_left _ _)
  have hbuild' := hbuild H I M g hEnorm hK hsec p hR hloc G e he ho hframe' hmetric'
    (fun u => congrArg (fun T => T u) he0) hcomp' hrad hD hdiam
  change 20 * L < R → K * L ^ 2 ≤ κ₀ → _ at hbuild'
  obtain ⟨ρ, hcutR, hρ, _, hρlow, hρL, _, J, hJ, hJcard, _, C, lab, A,
      hLC, hdom, hw, hs, hradA, hoverlap⟩ := hbuild' hLR hKL₀
  let := hJ
  obtain ⟨D₀, hD₀, hcan, hm, hf, hp, ht⟩ :=
    exists_flat_metric_connection_intrinsicWeightedAtlas g hEnorm p hloc G e ho hmetric'
      (by positivity : 0 ≤ ρ / 4) hcutR he hK.le hframe'
      (fun x hx v => (hcomp' x hx v).1) C J lab (Set.toFinite _)
      hLC A hdom hw hs (mul_nonneg (Real.sqrt_nonneg _) hτ.le) hradA hoverlap
  let := hD₀
  refine ⟨J, hJ, hJcard, A.centerAtlas,
    (fun i j x hi hj => A.centerAtlas_transition_mem J hoverlap i j hi hj),
    D₀, hD₀, hcan, hm, hf, ?_, ?_⟩
  · intro i u x hx
    exact hp i u x (by simpa only [FiberBundle.WeightedCoframeData.centerAtlas, hdom] using hx)
  intro i x hx
  have hxC : x ∈ (C i).domain := by
    simpa only [FiberBundle.WeightedCoframeData.centerAtlas, hdom] using hx
  have hKρ : K * ρ ^ 2 ≤ κ :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hρL 2) hK.le).trans hKL
  have hDρ : D ≤ ρ := by nlinarith only [hρlow, hW, hD]
  exact (mul_le_mul_of_nonneg_right (ht i x hxC) hD.le).trans_lt
    (center_torsion_scale_bound n (mul_nonneg (Real.sqrt_nonneg _) hτ.le)
      hδhalf hK.le hρ hD.le hDρ hKρ hκsmall hδsmall hε)

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
