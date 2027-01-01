/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.UnitLengthTimeBound
import DifferentialGeometry.Geometry.Comparison.Distance.Calabi
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.Laplacian

/-! # Actual moving distance supports with two-sided time control

The two fixed geodesic arcs of the Calabi construction are measured in the
actual evolving metric. Their length variation gives absolute time control,
while the same slice support has the usual Ricci-lower-bound Laplacian bound.
-/
set_option autoImplicit false

noncomputable section

open Bundle Filter Set
open Manifold (riemannianEDist)
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology ENNReal

open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
namespace RicciFlow.Geometry.Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]


attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A retained Calabi tail gives an actual moving upper distance support.
The absolute time bound can be used in either time orientation. Only the actual
Ricci bound at the selected regular time is required. -/
theorem distance_upper_support_with_time_bound_of_tail
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) {t : ℝ} (ht : t ∈ D.regular)
    (hEnorm : IsMetricNorm (I := I) (M := M) (S.base.metric t))
    (hn : 2 ≤ Module.finrank ℝ E) {K : ℝ} (hK : 0 ≤ K)
    (hRic : ∀ y : M, ∀ v : TangentSpace I y,
      |ricciTensor (I := I) (S.base.metric t) y v v| ≤ K * (S.base.metric t).inner y v v)
    {O x : M} {r : ℝ}
    (tail : CalabiTail (I := I) (S.base.metric t) hEnorm O x r) :
    ∃ ρ : ℝ → M → ℝ,
      ρ t x = r ∧
      (∀ᶠ y in 𝓝 x, ∀ s : ℝ,
        riemannianEDistOf (I := I) (S.base.metric s) O y ≤ ENNReal.ofReal (ρ s y)) ∧
      DifferentiableAt ℝ (fun s => ρ s x) t ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (ρ t) y) ∧
      MDiffAt (T% fun y : M => gradientFun (I := I) (S.base.metric t) (ρ t) y) x ∧
      (S.base.metric t).inner x (gradientFun (I := I) (S.base.metric t) (ρ t) x)
        (gradientFun (I := I) (S.base.metric t) (ρ t) x) = 1 ∧
      laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (ρ t) x ≤
        2 * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / r +
          ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * Real.sqrt K ∧
      |deriv (fun s => ρ s x) t| ≤ K * r := by
  classical
  have hleft_fin : riemannianEDist I O tail.splitPoint ≠ (⊤ : ENNReal) := by
    rw [tail.initial_edist]
    exact ENNReal.ofReal_ne_top
  obtain ⟨vLeft, hvLeft_exp, hvLeft_norm⟩ :=
    minExp_of_ne_top (I := I) (S.base.metric t) hEnorm O tail.splitPoint hleft_fin
  have hvLeft_norm' : Real.sqrt ((S.base.metric t).inner O vLeft vLeft) = tail.initialLength := by
    rw [hvLeft_norm, tail.initial_edist, ENNReal.toReal_ofReal tail.initialLength_nonneg]
  let eLeft : TangentSpace I O := tail.initialLength⁻¹ • vLeft
  let γ := intrinsicGeodesic (I := I) (S.base.metric t) hEnorm O eLeft
  let e : TangentSpace I tail.splitPoint := tail.terminalLength⁻¹ • tail.endpointVector
  let δ : M → ℝ → M := fun y => intrinsicGeodesic (I := I) (S.base.metric t) hEnorm tail.splitPoint
    (tail.terminalLength⁻¹ • (tangentSpaceModelContinuousLinearEquiv (I := I)
        tail.splitPoint).symm (tail.branch.inv y))
  let L₁ := fun s => arcLength (I := I) (S.base.metric s) γ 0 tail.initialLength
  let L₂ := fun s y => arcLength (I := I) (S.base.metric s) (δ y) 0 tail.terminalLength
  let ρ := fun s y => L₁ s + L₂ s y
  let ρ₀ := fun y => tail.initialLength + branchRadius (I := I) (S.base.metric t) tail.branch y
  have hleft_sq : (S.base.metric t).inner O vLeft vLeft = tail.initialLength ^ 2 := by
    rw [← Real.sq_sqrt (gInner_self_nonneg (I := I) (S.base.metric t) O vLeft), hvLeft_norm']
  have heLeft : (S.base.metric t).inner O eLeft eLeft = 1 := by
    dsimp only [eLeft]
    rw [gInner_smul_self, hleft_sq]
    field_simp [tail.initialLength_pos.ne']
  have hleft_scale : tail.initialLength • eLeft = vLeft := by
    dsimp only [eLeft]
    rw [smul_smul, mul_inv_cancel₀ tail.initialLength_pos.ne', one_smul]
  have hγzero : γ 0 = O := intrinsicGeodesic_zero (I := I) (S.base.metric t) hEnorm O eLeft
  have hγend : γ tail.initialLength = tail.splitPoint := by
    dsimp only [γ]
    rw [← intrinsicGeodesic_smul (I := I) (S.base.metric t) hEnorm O eLeft tail.initialLength,
      hleft_scale, ← expMapIntrinsic_def]
    exact hvLeft_exp
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := intrinsicGeodesic_contMDiff (I := I) (S.base.metric t)
      hEnorm O eLeft
  have hδ (y : M) : ContMDiff 𝓘(ℝ, ℝ) I ∞ (δ y) := intrinsicGeodesic_contMDiff (I := I)
      (S.base.metric t) hEnorm tail.splitPoint _
  have hδzero (y : M) : δ y 0 = tail.splitPoint := intrinsicGeodesic_zero (I := I)
      (S.base.metric t) hEnorm tail.splitPoint _
  have hδend (y : M) (hy : y ∈ tail.branch.dom) : δ y tail.terminalLength = y := by
    dsimp only [δ]
    rw [← intrinsicGeodesic_smul, smul_smul, mul_inv_cancel₀ tail.terminalLength_pos.ne', one_smul,
      ← expMapIntrinsic_def]
    exact tail.branch.right_inv hy
  have hL₁ : L₁ t = tail.initialLength := by
    dsimp only [L₁, γ]
    rw [arcLength_radial, heLeft, Real.sqrt_one, sub_zero, mul_one]
  have hL₂ (y : M) : L₂ t y = branchRadius (I := I) (S.base.metric t) tail.branch y := by
    dsimp only [L₂, δ]
    rw [arcLength_radial, sub_zero, gInner_smul_self,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_pos (inv_pos.mpr
          tail.terminalLength_pos),
      ← mul_assoc, mul_inv_cancel₀ tail.terminalLength_pos.ne', one_mul]
    rfl
  have hρslice : ρ t = ρ₀ := by
    funext y
    exact congrArg₂ (· + ·) hL₁ (hL₂ y)
  have hupper : ∀ᶠ y in 𝓝 x, ∀ s : ℝ,
      riemannianEDistOf (I := I) (S.base.metric s) O y ≤ ENNReal.ofReal (ρ s y) := by
    filter_upwards [tail.branch.hom.open_target.mem_nhds tail.target_mem] with y hy s
    have hed := edistOf_le_two_arcs (I := I) (S.base.metric s) tail.initialLength_nonneg
        tail.terminalLength_pos.le
      (hγ.of_le (by simp)).contMDiffOn ((hδ y).of_le (by simp)).contMDiffOn
      (hγend.trans (hδzero y).symm)
    rw [hγzero, hδend y hy] at hed
    have hL₁n : 0 ≤ L₁ s := intervalIntegral.integral_nonneg tail.initialLength_nonneg (fun _
        _ => Real.sqrt_nonneg _)
    have hL₂n : 0 ≤ L₂ s y := intervalIntegral.integral_nonneg tail.terminalLength_pos.le (fun
        _ _ => Real.sqrt_nonneg _)
    simpa only [ρ, L₁, L₂, ENNReal.ofReal_add hL₁n hL₂n] using hed
  have hγunit (q : ℝ) : (S.base.metric t).inner (γ q)
      (curveVelocity (I := I) γ q) (curveVelocity (I := I) γ q) = 1 :=
    (intrinsicGeodesic_speedSq_eq (I := I) (S.base.metric t) hEnorm O eLeft q).trans heLeft
  have hγvel (q : ℝ) : curveVelocity (I := I) γ q ≠ 0 := by
    intro hzero
    have h := hγunit q
    rw [hzero, map_zero] at h
    exact zero_ne_one h
  have hδxeq : δ x = intrinsicGeodesic (I := I) (S.base.metric t) hEnorm tail.splitPoint e := by
    have hinv : tail.branch.inv x = (tail.endpointVector : E) := by
      have h := tail.branch.left_inv tail.source_mem
      have hexp : expMapIntrinsic (I := I) (S.base.metric t) hEnorm tail.splitPoint
          ((tangentSpaceModelContinuousLinearEquiv (I := I) tail.splitPoint).symm
              (tail.endpointVector : E)) = x := by
        convert! tail.exp_eq using 1
      rw [hexp] at h
      exact h
    have hround : (tangentSpaceModelContinuousLinearEquiv (I := I) tail.splitPoint).symm
        (tail.endpointVector : E) = tail.endpointVector := by
      with_unfolding_all
        exact (tangentSpaceModelContinuousLinearEquiv (I := I)
            tail.splitPoint).symm_apply_apply tail.endpointVector
    dsimp only [δ, e]
    rw [hinv, hround]
  have he : (S.base.metric t).inner tail.splitPoint e e = 1 :=
    tail.inner_normalized_tangent
  have hδunit (q : ℝ) : (S.base.metric t).inner (δ x q)
      (curveVelocity (I := I) (δ x) q) (curveVelocity (I := I) (δ x) q) = 1 := by
    rw [hδxeq]
    exact (intrinsicGeodesic_speedSq_eq (I := I) (S.base.metric t) hEnorm tail.splitPoint e
        q).trans he
  have hδvel (q : ℝ) : curveVelocity (I := I) (δ x) q ≠ 0 := by
    intro hzero
    have h := hδunit q
    rw [hzero, map_zero] at h
    exact zero_ne_one h
  have hleftTime := pathLength_timeDeriv_of_ricciFlow (I := I) S hS tail.initialLength_nonneg ht γ
    (hγ.of_le (by simp)) (fun q _ => hγvel q)
  have hrightTime := pathLength_timeDeriv_of_ricciFlow (I := I) S hS
      tail.terminalLength_pos.le ht (δ x)
    ((hδ x).of_le (by simp)) (fun q _ => hδvel q)
  have hL₁diff : DifferentiableAt ℝ L₁ t := hleftTime.differentiableAt
  have hL₂diff : DifferentiableAt ℝ (fun s => L₂ s x) t := hrightTime.differentiableAt
  have hleftAbs := unit_speed_length_deriv_abs_le S hS ht tail.initialLength_nonneg
    γ (hγ.of_le (by simp)) (fun s _ => hγunit s) (by
      intro s _
      have hh := hRic (γ s) (curveVelocity (I := I) γ s)
      rw [hγunit s, mul_one] at hh
      exact hh)
  have hrightAbs := unit_speed_length_deriv_abs_le S hS ht tail.terminalLength_pos.le
    (δ x) ((hδ x).of_le (by simp)) (fun s _ => hδunit s) (by
      intro s _
      have hh := hRic (δ x s) (curveVelocity (I := I) (δ x) s)
      rw [hδunit s, mul_one] at hh
      exact hh)
  have hnR : (1 : ℝ) ≤ ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
    have hh : 1 ≤ Module.finrank ℝ E - 1 := by omega
    exact_mod_cast hh
  have hnormalized (y : M) (v : TangentSpace I y) :
      -(((Module.finrank ℝ E - 1 : ℕ) : ℝ) * Real.sqrt K ^ 2) *
        (S.base.metric t).inner y v v ≤ ricciTensor (I := I) (S.base.metric t) y v v := by
    rw [Real.sq_sqrt hK]
    have hh := (abs_le.mp (hRic y v)).1
    have hNK := mul_le_mul_of_nonneg_right hnR hK
    have hm := mul_le_mul_of_nonneg_right hNK (metric_inner_self_nonneg (S.base.metric t) y v)
    nlinarith only [hh, hm]
  obtain ⟨_, hρ₀x, _, hρ₀space, hρ₀grad, hρ₀sq, hρ₀lap⟩ :=
    calabi_support_of_tail (S.base.metric t) hEnorm (Real.sqrt K) (Real.sqrt_nonneg K)
      tail (by intro _; dsimp only; intro s _; exact hnormalized _ _)
  refine ⟨ρ, ?_, hupper, hL₁diff.add hL₂diff, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hρslice]
    exact hρ₀x
  · rw [hρslice]
    exact hρ₀space
  · rw [hρslice]
    exact hρ₀grad
  · rw [hρslice]
    exact hρ₀sq
  · rw [hρslice]
    exact hρ₀lap
  · have hd : deriv (fun s => ρ s x) t = deriv L₁ t + deriv (fun s => L₂ s x) t :=
      hL₁diff.hasDerivAt.add hL₂diff.hasDerivAt |>.deriv
    rw [hd]
    calc
      _ ≤ |deriv L₁ t| + |deriv (fun s => L₂ s x) t| := abs_add_le _ _
      _ ≤ K * tail.initialLength + K * tail.terminalLength := add_le_add hleftAbs hrightAbs
      _ = K * r := by rw [← mul_add, tail.length_sum]

end RicciFlow.Geometry.Flow
