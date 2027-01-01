/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.Variation.MetricLength
import RicciFlow.Geometry.Comparison.Variation.CalabiLengthJoint
import DifferentialGeometry.Geometry.Comparison.DistanceIndex
import DifferentialGeometry.Analysis.Calculus.CutoffIntegral
import DifferentialGeometry.Geometry.Comparison.Distance.Calabi

/-!
# Distance upper supports from a Ricci metric germ

The static Calabi construction and index estimate follow the pinned
DifferentialGeometry distance-Laplacian proof. Only the time-variation input is
generalized: the Ricci equation is needed at the contact time alone. The support
is an actual sum of two curve lengths and is nonnegative for every time and point.
The exact spatial gradient square is one, including dimension one.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `calabi_support_regularity` from private
`calabi_support_regularity` in `Geometry/Flow/RicciFlow/Estimates/Distance/Laplacian.lean`;
`distance_upper_support_of_tail_joint_of_super_ricci_at` from private
`distance_upper_support_of_tail` in `Geometry/Flow/RicciFlow/Estimates/Distance/Laplacian.lean`;
`arcLength_deriv_sub_laplacian_branchRadius_ge_of_ricci_le_near_start_of_super_ricci_at` from
`arcLength_deriv_sub_laplacian_branchRadius_ge_of_ricci_le_near_start` in
`Geometry/Flow/RicciFlow/Estimates/Distance/Laplacian.lean`;
`exists_joint_distance_upper_support_of_ricci_le_on_ball_of_super_ricci_at` from
`exists_distance_upper_support_of_ricci_le_on_ball` in
`Geometry/Flow/RicciFlow/Estimates/Distance/Laplacian.lean`. Changes: a smooth family of metrics on
an open time set `J`, with the super-Ricci inequality `-2 Ric ≤ ∂ₜg` at the time considered, in
place of a Ricci flow solution; the private DG lemmas are stated publicly.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped Topology ContDiff
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped ENNReal Manifold
namespace DifferentialGeometry.Geometry.Riemannian.MetricFamily
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem arcLength_deriv_sub_laplacian_branchRadius_ge_of_ricci_le_near_start_of_super_ricci_at
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J)
    (hSR : ∀ p (v : TangentSpace I p), -2 * ricciTensor (g t) p v v ≤
      deriv (fun s => (g s).inner p v v) t)
    (hEnorm : IsMetricNorm (I := I) (M := M) (g t))
    (p : M) (u : TangentSpace I p) {L r K : Real}
    (hr : 0 < r) (hrL : r ≤ L) (hK : 0 ≤ K)
    (hu : (g t).inner p u u = 1)
    (B : ExponentialInverseBranch (I := I) (g t) hEnorm p)
    (hsrc : tangentSpaceModelContinuousLinearEquiv (I := I) p (L • u) ∈ B.hom.source)
    (hmin : ∀ η : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 η (Icc 0 L) →
      η 0 = p → η L = intrinsicGeodesic (I := I) (g t) hEnorm p u L →
      arcLength (I := I) (g t)
        (intrinsicGeodesic (I := I) (g t) hEnorm p u) 0 L ≤
          arcLength (I := I) (g t) η 0 L)
    (hRic : ∀ s ∈ Icc (0 : Real) r,
      let γ := intrinsicGeodesic (I := I) (g t) hEnorm p u
      ricciTensor (I := I) (g t) (γ s)
        (curveVelocity (I := I) γ s) (curveVelocity (I := I) γ s) ≤ K) :
    let γ := intrinsicGeodesic (I := I) (g t) hEnorm p u;
    -((Module.finrank Real E - 1 : Real) * Analysis.CutoffProfile.derivBound ^ 2 / r + K * r) ≤
      deriv (fun s => arcLength (I := I) (g s) γ 0 L) t -
        laplacian (I := I) (LeviCivita (I := I) (g t)) (g t)
          (branchRadius (I := I) (g t) B) (γ L) := by
  let γ := intrinsicGeodesic (I := I) (g t) hEnorm p u
  let Ric := fun s => ricciTensor (I := I) (g t) (γ s)
    (curveVelocity (I := I) γ s) (curveVelocity (I := I) γ s)
  let φ : Real → Real := fun s => 1 - Analysis.CutoffProfile.value (1 + s / r)
  have hL : 0 < L := hr.trans_le hrL
  have hγ : ContMDiff 𝓘(Real, Real) I ∞ γ := intrinsicGeodesic_contMDiff (I := I) (g t) hEnorm p u
  have hunit (s : Real) : (g t).inner (γ s)
      (curveVelocity (I := I) γ s) (curveVelocity (I := I) γ s) = 1 :=
    (intrinsicGeodesic_speedSq_eq (I := I) (g t) hEnorm p u s).trans hu
  have hvel (s : Real) : curveVelocity (I := I) γ s ≠ 0 := by
    intro hv
    have hs := hunit s
    rw [hv, map_zero] at hs
    exact zero_ne_one hs
  have htime : -(∫ s in (0 : Real)..L, Ric s) ≤
      deriv (fun s => arcLength (I := I) (g s) γ 0 L) t :=
    deriv_arcLength_ge_ricci_of_unit_super_ricci_at g hJ hg γ hγ 0 L ht
      hSR hL.le hunit
  have hφ : ContDiff Real ∞ φ :=
    contDiff_const.sub (Analysis.CutoffProfile.contDiff.comp (contDiff_const.add
      (contDiff_id.div_const r)))
  have hφ0 : φ 0 = 0 := by simp only [φ, zero_div, add_zero, Analysis.CutoffProfile.one_of_le_one
    le_rfl, sub_self]
  have hφL : φ L = 1 := by
    have harg : 2 ≤ 1 + L / r := by
      have h : 1 ≤ L / r := (le_div_iff₀ hr).mpr (by simpa using hrL)
      linarith
    simp only [φ, Analysis.CutoffProfile.zero_of_two_le harg, sub_zero]
  have hlap := branchLap_le_ricci_integral_of_minimizing (I := I) (g t) hEnorm p u L hL hu B hsrc
    hmin φ hφ hφ0 hφL
  have hR : IntervalIntegrable Ric MeasureTheory.volume 0 L :=
    (continuous_ricciTensor_velocity (g t) γ hγ).intervalIntegrable 0 L
  have hn : 0 ≤ (Module.finrank Real E - 1 : Real) := by
    have hdim : 1 ≤ Module.finrank Real E := Nat.pos_of_ne_zero (NeZero.ne _)
    have hdimR : (1 : Real) ≤ Module.finrank Real E := by exact_mod_cast hdim
    linarith
  have hcancel := Analysis.CutoffProfile.integral_deriv_sq_add_weighted_le_of_bound_near_zero hr hrL
    hn hK hR hRic
  have hint1 : IntervalIntegrable (fun s => (Module.finrank Real E - 1 : Real) * deriv φ s ^ 2)
    MeasureTheory.volume 0 L :=
    ((contDiff_infty_iff_deriv.mp hφ).2.continuous.pow 2).intervalIntegrable 0 L |>.const_mul _
  have hint2 : IntervalIntegrable (fun s => φ s ^ 2 * Ric s) MeasureTheory.volume 0 L :=
    hR.continuousOn_mul (hφ.continuous.pow 2).continuousOn
  have hid : (∫ s in (0 : Real)..L, ((Module.finrank Real E - 1 : Real) * deriv φ s ^ 2 + (1 - φ s ^
    2) * Ric s)) =
      (∫ s in (0 : Real)..L, ((Module.finrank Real E - 1 : Real) * deriv φ s ^ 2 - φ s ^ 2 * Ric s))
        +
        ∫ s in (0 : Real)..L, Ric s := by
    rw [← intervalIntegral.integral_add (hint1.sub hint2) hR]
    apply intervalIntegral.integral_congr
    intro s _
    ring
  change (∫ s in (0 : Real)..L, ((Module.finrank Real E - 1 : Real) * deriv φ s ^ 2 + (1 - φ s ^ 2)
    * Ric s)) ≤ _ at hcancel
  rw [hid] at hcancel
  dsimp only at hlap
  change laplacian (I := I) (LeviCivita (I := I) (g t)) (g t)
      (branchRadius (I := I) (g t) B) (γ L) ≤
    (∫ s in (0 : Real)..L, ((Module.finrank Real E - 1 : Real) * deriv φ s ^ 2 - φ s ^ 2 * Ric s))
      at hlap
  change _ ≤ deriv (fun s => arcLength (I := I) (g s) γ 0 L) t - _
  linarith

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem arcLength_deriv_sub_laplacian_branchRadius_ge_of_ricci_le_near_start
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J)
    (hEq : ∀ p (v : TangentSpace I p), deriv (fun s => (g s).inner p v v) t =
      -2 * ricciTensor (g t) p v v)
    (hEnorm : IsMetricNorm (I := I) (M := M) (g t))
    (p : M) (u : TangentSpace I p) {L r K : Real}
    (hr : 0 < r) (hrL : r ≤ L) (hK : 0 ≤ K)
    (hu : (g t).inner p u u = 1)
    (B : ExponentialInverseBranch (I := I) (g t) hEnorm p)
    (hsrc : tangentSpaceModelContinuousLinearEquiv (I := I) p (L • u) ∈ B.hom.source)
    (hmin : ∀ η : Real → M,
      ContMDiffOn 𝓘(Real, Real) I 1 η (Icc 0 L) →
      η 0 = p → η L = intrinsicGeodesic (I := I) (g t) hEnorm p u L →
      arcLength (I := I) (g t)
        (intrinsicGeodesic (I := I) (g t) hEnorm p u) 0 L ≤
          arcLength (I := I) (g t) η 0 L)
    (hRic : ∀ s ∈ Icc (0 : Real) r,
      let γ := intrinsicGeodesic (I := I) (g t) hEnorm p u
      ricciTensor (I := I) (g t) (γ s)
        (curveVelocity (I := I) γ s) (curveVelocity (I := I) γ s) ≤ K) :
    let γ := intrinsicGeodesic (I := I) (g t) hEnorm p u;
    -((Module.finrank Real E - 1 : Real) * Analysis.CutoffProfile.derivBound ^ 2 / r + K * r) ≤
      deriv (fun s => arcLength (I := I) (g s) γ 0 L) t -
        laplacian (I := I) (LeviCivita (I := I) (g t)) (g t)
          (branchRadius (I := I) (g t) B) (γ L) := by
  exact arcLength_deriv_sub_laplacian_branchRadius_ge_of_ricci_le_near_start_of_super_ricci_at
    g hJ hg ht (fun p v => (hEq p v).ge) hEnorm p u hr hrL hK hu B hsrc hmin hRic


attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem calabi_support_regularity
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm (I := I) (M := M) g)
    {O x : M} {r : ℝ} (tail : CalabiTail (I := I) g hEnorm O x r) :
    let ρ := fun y => tail.initialLength + branchRadius (I := I) g tail.branch y;
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ρ x ∧ ρ x = r ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) ρ y) ∧
      MDiffAt (T% fun y : M => gradientFun (I := I) g ρ y) x ∧
      g.inner x (gradientFun (I := I) g ρ x) (gradientFun (I := I) g ρ x) = 1 := by
  have hu : 0 < g.inner tail.splitPoint tail.endpointVector tail.endpointVector := by
    apply Real.sqrt_pos.mp
    rw [tail.endpointVector_norm]
    exact tail.terminalLength_pos
  obtain ⟨w, hw, hperp⟩ := exists_perp_pos (I := I) g tail.splitPoint tail.endpointVector hu
  have hwLI : LinearIndependent ℝ w := by
    let b : TangentSpace I tail.splitPoint →ₗ[ℝ] TangentSpace I tail.splitPoint →ₗ[ℝ] ℝ :=
      { toFun := fun v => (g.inner tail.splitPoint v).toLinearMap
        map_add' := by intros; ext; simp
        map_smul' := by intros; ext; simp }
    apply LinearMap.linearIndependent_of_isOrthoᵢ (B := b)
    · intro i j hij
      change g.inner tail.splitPoint (w i) (w j) = 0
      rw [hw i j, ite_eq_right hij]
    · intro i
      change g.inner tail.splitPoint (w i) (w i) ≠ 0
      simp [hw]
  have hperp' (i) : g.inner tail.splitPoint tail.endpointVector (w i) = 0 := by
    rw [g.symm]
    exact hperp i
  obtain ⟨hρ, hρx, _, hspace, hgrad, hnorm, _⟩ :=
    calabi_support_of_tail_of_frame (I := I) g hEnorm tail w hwLI hperp'
  exact ⟨hρ, hρx, hspace, hgrad, hnorm⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem distance_upper_support_of_tail_joint_of_super_ricci_at
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J)
    (hSR : ∀ p (v : TangentSpace I p), -2 * ricciTensor (g t) p v v ≤
      deriv (fun s => (g s).inner p v v) t)
    (hEnorm : IsMetricNorm (I := I) (M := M) (g t))
    {O x : M} {r R a K : ℝ}
    (tail : CalabiTail (I := I) (g t) hEnorm O x r)
    (hr : r = (riemannianEDist I O x).toReal)
    (ha : 0 < a) (haell : a ≤ tail.terminalLength) (hreach : tail.initialLength + a < R)
    (hK : 0 ≤ K)
    (hRic : ∀ y : M, riemannianEDist I O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, ricciTensor (I := I) (g t) y v v ≤
        K * (g t).inner y v v) :
    ∃ ρ : ℝ → M → ℝ,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun z : ℝ × M => ρ z.1 z.2) (t, x) ∧
      ρ t x = r ∧
      (∀ s y, 0 ≤ ρ s y) ∧
      (∀ᶠ y in 𝓝 x, ∀ s : ℝ,
        riemannianEDistOf (I := I) (g s) O y ≤ ENNReal.ofReal (ρ s y)) ∧
      DifferentiableAt ℝ (fun s => ρ s x) t ∧
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (ρ t) x ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (ρ t) y) ∧
      MDiffAt (T% fun y : M => gradientFun (I := I) (g t) (ρ t) y) x ∧
      (g t).inner x (gradientFun (I := I) (g t) (ρ t) x)
        (gradientFun (I := I) (g t) (ρ t) x) = 1 ∧
      -((Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / a +
        K * (tail.initialLength + a)) ≤
        deriv (fun s => ρ s x) t - laplacian (I := I)
          (LeviCivita (I := I) (g t)) (g t) (ρ t) x := by
  classical
  have hleft_fin : riemannianEDist I O tail.splitPoint ≠ (⊤ : ENNReal) := by
    rw [tail.initial_edist]
    exact ENNReal.ofReal_ne_top
  obtain ⟨vLeft, hvLeft_exp, hvLeft_norm⟩ :=
    minExp_of_ne_top (I := I) (g t) hEnorm O tail.splitPoint hleft_fin
  have hvLeft_norm' : Real.sqrt ((g t).inner O vLeft vLeft) = tail.initialLength := by
    rw [hvLeft_norm, tail.initial_edist, ENNReal.toReal_ofReal tail.initialLength_nonneg]
  let eLeft : TangentSpace I O := tail.initialLength⁻¹ • vLeft
  let γ := intrinsicGeodesic (I := I) (g t) hEnorm O eLeft
  let e : TangentSpace I tail.splitPoint := tail.terminalLength⁻¹ • tail.endpointVector
  let δ : M → ℝ → M := fun y => intrinsicGeodesic (I := I) (g t) hEnorm tail.splitPoint
    (tail.terminalLength⁻¹ • (tangentSpaceModelContinuousLinearEquiv (I := I) tail.splitPoint).symm
      (tail.branch.inv y))
  let L₁ := fun s => arcLength (I := I) (g s) γ 0 tail.initialLength
  let L₂ := fun s y => arcLength (I := I) (g s) (δ y) 0 tail.terminalLength
  let ρ := fun s y => L₁ s + L₂ s y
  let ρ₀ := fun y => tail.initialLength + branchRadius (I := I) (g t) tail.branch y
  have hleft_sq : (g t).inner O vLeft vLeft = tail.initialLength ^ 2 := by
    rw [← Real.sq_sqrt (gInner_self_nonneg (I := I) (g t) O vLeft), hvLeft_norm']
  have heLeft : (g t).inner O eLeft eLeft = 1 := by
    dsimp only [eLeft]
    rw [gInner_smul_self, hleft_sq]
    field_simp [tail.initialLength_pos.ne']
  have hleft_scale : tail.initialLength • eLeft = vLeft := by
    dsimp only [eLeft]
    rw [smul_smul, mul_inv_cancel₀ tail.initialLength_pos.ne', one_smul]
  have hγzero : γ 0 = O := intrinsicGeodesic_zero (I := I) (g t) hEnorm O eLeft
  have hγend : γ tail.initialLength = tail.splitPoint := by
    dsimp only [γ]
    rw [← intrinsicGeodesic_smul (I := I) (g t) hEnorm O eLeft tail.initialLength,
      hleft_scale, ← expMapIntrinsic_def]
    exact hvLeft_exp
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := intrinsicGeodesic_contMDiff (I := I) (g t) hEnorm O eLeft
  have hδ (y : M) : ContMDiff 𝓘(ℝ, ℝ) I ∞ (δ y) := intrinsicGeodesic_contMDiff (I := I) (g t) hEnorm
    tail.splitPoint _
  have hδzero (y : M) : δ y 0 = tail.splitPoint := intrinsicGeodesic_zero (I := I) (g t) hEnorm
    tail.splitPoint _
  have hδend (y : M) (hy : y ∈ tail.branch.dom) : δ y tail.terminalLength = y := by
    dsimp only [δ]
    rw [← intrinsicGeodesic_smul, smul_smul, mul_inv_cancel₀ tail.terminalLength_pos.ne', one_smul,
      ← expMapIntrinsic_def]
    exact tail.branch.right_inv hy
  have hL₁ : L₁ t = tail.initialLength := by
    dsimp only [L₁, γ]
    rw [arcLength_radial, heLeft, Real.sqrt_one, sub_zero, mul_one]
  have hL₂ (y : M) : L₂ t y = branchRadius (I := I) (g t) tail.branch y := by
    dsimp only [L₂, δ]
    rw [arcLength_radial, sub_zero, gInner_smul_self,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_pos (inv_pos.mpr
        tail.terminalLength_pos),
      ← mul_assoc, mul_inv_cancel₀ tail.terminalLength_pos.ne', one_mul]
    rfl
  have hρslice : ρ t = ρ₀ := by
    funext y
    exact congrArg₂ (· + ·) hL₁ (hL₂ y)
  have hnonneg (s : ℝ) (y : M) : 0 ≤ ρ s y :=
    add_nonneg
      (intervalIntegral.integral_nonneg tail.initialLength_nonneg
        (fun _ _ => Real.sqrt_nonneg _))
      (intervalIntegral.integral_nonneg tail.terminalLength_pos.le
        (fun _ _ => Real.sqrt_nonneg _))
  have hupper : ∀ᶠ y in 𝓝 x, ∀ s : ℝ,
      riemannianEDistOf (I := I) (g s) O y ≤ ENNReal.ofReal (ρ s y) := by
    filter_upwards [tail.branch.hom.open_target.mem_nhds tail.target_mem] with y hy s
    have hed := edistOf_le_two_arcs (I := I) (g s) tail.initialLength_nonneg
      tail.terminalLength_pos.le
      (hγ.of_le (by simp)).contMDiffOn ((hδ y).of_le (by simp)).contMDiffOn
      (hγend.trans (hδzero y).symm)
    rw [hγzero, hδend y hy] at hed
    have hL₁n : 0 ≤ L₁ s := intervalIntegral.integral_nonneg tail.initialLength_nonneg (fun _ _ =>
      Real.sqrt_nonneg _)
    have hL₂n : 0 ≤ L₂ s y := intervalIntegral.integral_nonneg tail.terminalLength_pos.le (fun _ _
      => Real.sqrt_nonneg _)
    simpa only [ρ, L₁, L₂, ENNReal.ofReal_add hL₁n hL₂n] using hed
  have hγunit (q : ℝ) : (g t).inner (γ q)
      (curveVelocity (I := I) γ q) (curveVelocity (I := I) γ q) = 1 :=
    (intrinsicGeodesic_speedSq_eq (I := I) (g t) hEnorm O eLeft q).trans heLeft
  have hγvel (q : ℝ) : curveVelocity (I := I) γ q ≠ 0 := by
    intro hzero
    have h := hγunit q
    rw [hzero, map_zero] at h
    exact zero_ne_one h
  have hL₁joint : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => L₁ z.1) (t, x) := by
    have hlength : ContDiffAt ℝ ∞ L₁ t := by
      apply arcLength_contDiffAt_metricFamily g hJ hg (fun z : ℝ × ℝ => γ z.2)
        (hγ.comp contDiff_snd.contMDiff).contMDiffOn 0 tail.initialLength ht
      intro _ q _
      exact hγvel q
    exact hlength.comp_contMDiffAt (f := fun z : ℝ × M => z.1)
      (x := (t, x)) contMDiffAt_fst
  have hL₂joint : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => L₂ z.1 z.2) (t, x) :=
    tail.arcLength_contMDiffAt_metricFamily g hJ hg ht hEnorm
  have hjoint : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => ρ z.1 z.2) (t, x) := hL₁joint.add hL₂joint
  have hδxeq : δ x = intrinsicGeodesic (I := I) (g t) hEnorm tail.splitPoint e := by
    have hinv : tail.branch.inv x = (tail.endpointVector : E) := by
      have h := tail.branch.left_inv tail.source_mem
      have hexp : expMapIntrinsic (I := I) (g t) hEnorm tail.splitPoint
          ((tangentSpaceModelContinuousLinearEquiv (I := I) tail.splitPoint).symm
            (tail.endpointVector : E)) = x := by
        convert! tail.exp_eq using 1
      rw [hexp] at h
      exact h
    have hround : (tangentSpaceModelContinuousLinearEquiv (I := I) tail.splitPoint).symm
        (tail.endpointVector : E) = tail.endpointVector := by
      with_unfolding_all
        exact (tangentSpaceModelContinuousLinearEquiv (I := I) tail.splitPoint).symm_apply_apply
          tail.endpointVector
    dsimp only [δ, e]
    rw [hinv, hround]
  have he : (g t).inner tail.splitPoint e e = 1 :=
    tail.inner_normalized_tangent
  have hδunit (q : ℝ) : (g t).inner (δ x q)
      (curveVelocity (I := I) (δ x) q) (curveVelocity (I := I) (δ x) q) = 1 := by
    rw [hδxeq]
    exact (intrinsicGeodesic_speedSq_eq (I := I) (g t) hEnorm tail.splitPoint e q).trans he
  have hδvel (q : ℝ) : curveVelocity (I := I) (δ x) q ≠ 0 := by
    intro hzero
    have h := hδunit q
    rw [hzero, map_zero] at h
    exact zero_ne_one h
  have hR : 0 < R := (add_pos tail.initialLength_pos ha).trans hreach
  have hγball (q : ℝ) (hq : q ∈ Icc (0 : ℝ) tail.initialLength) :
      riemannianEDist I O (γ q) < ENNReal.ofReal R := by
    have hd := intrinsicGeodesic_riemannianEDist_le (I := I) (g t) hEnorm O eLeft hq.1
    rw [intrinsicGeodesic_zero, heLeft, Real.sqrt_one, sub_zero, one_mul] at hd
    have hqR : q < R := by linarith [hq.2]
    exact hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hqR)
  have hδball (q : ℝ) (hq : q ∈ Icc (0 : ℝ) a) :
      riemannianEDist I O (δ x q) < ENNReal.ofReal R := by
    have hd := intrinsicGeodesic_riemannianEDist_le (I := I) (g t) hEnorm tail.splitPoint e hq.1
    rw [intrinsicGeodesic_zero, he, Real.sqrt_one, sub_zero, one_mul] at hd
    rw [← hδxeq] at hd
    calc
      riemannianEDist I O (δ x q) ≤ riemannianEDist I O tail.splitPoint + riemannianEDist I
        tail.splitPoint (δ x q) := Manifold.riemannianEDist_triangle
      _ ≤ ENNReal.ofReal tail.initialLength + ENNReal.ofReal q := add_le_add tail.initial_edist.le
        hd
      _ = ENNReal.ofReal (tail.initialLength + q) := (ENNReal.ofReal_add tail.initialLength_nonneg
        hq.1).symm
      _ < ENNReal.ofReal R := (ENNReal.ofReal_lt_ofReal_iff hR).mpr (by linarith [hq.2])
  have hleftTime := hasDerivAt_arcLength_metricFamily g hJ hg γ
    hγ hγvel 0 tail.initialLength ht
  have hrightTime := hasDerivAt_arcLength_metricFamily g hJ hg (δ x)
    (hδ x) hδvel 0 tail.terminalLength ht
  have hL₁diff : DifferentiableAt ℝ L₁ t := hleftTime.differentiableAt
  have hL₂diff : DifferentiableAt ℝ (fun s => L₂ s x) t := hrightTime.differentiableAt
  have hL₁lower : -K * tail.initialLength ≤ deriv L₁ t := by
    have hi := deriv_arcLength_ge_of_unit_ricci_le_of_super_ricci_at g hJ hg γ hγ
      0 tail.initialLength ht hSR tail.initialLength_nonneg hγunit
      (fun q hq => by
        have hi := hRic (γ q) (hγball q hq) (curveVelocity (I := I) γ q)
        simpa only [hγunit, mul_one] using hi)
    simpa only [sub_zero] using hi
  have hend : intrinsicGeodesic (I := I) (g t) hEnorm tail.splitPoint e tail.terminalLength = x :=
    tail.intrinsicGeodesic_normalized_tangent_ell
  have hscale : tail.terminalLength • e = tail.endpointVector := by
    dsimp only [e]
    rw [smul_smul, mul_inv_cancel₀ tail.terminalLength_pos.ne', one_smul]
  have hsrc : tangentSpaceModelContinuousLinearEquiv (I := I) tail.splitPoint (tail.terminalLength •
    e) ∈ tail.branch.hom.source := by
    rw [hscale]
    with_unfolding_all exact tail.source_mem
  have hmin : ∀ η : ℝ → M,
      ContMDiffOn 𝓘(ℝ, ℝ) I 1 η (Icc 0 tail.terminalLength) →
      η 0 = tail.splitPoint → η tail.terminalLength = intrinsicGeodesic (I := I) (g t) hEnorm
        tail.splitPoint e tail.terminalLength →
      arcLength (I := I) (g t)
        (intrinsicGeodesic (I := I) (g t) hEnorm tail.splitPoint e) 0 tail.terminalLength ≤
        arcLength (I := I) (g t) η 0 tail.terminalLength := by
    intro η hη hη0 hηell
    exact tail.arcLength_normalized_tangent_le hr hη hη0 (hηell.trans hend)
  have hRicNear : ∀ q ∈ Icc (0 : ℝ) a,
      let σ := intrinsicGeodesic (I := I) (g t) hEnorm tail.splitPoint e;
      ricciTensor (I := I) (g t) (σ q)
        (curveVelocity (I := I) σ q) (curveVelocity (I := I) σ q) ≤ K := by
    intro q hq
    have h := hRic (δ x q) (hδball q hq) (curveVelocity (I := I) (δ x) q)
    rw [hδunit, mul_one] at h
    rw [hδxeq] at h
    exact h
  have hrightLower :=
    arcLength_deriv_sub_laplacian_branchRadius_ge_of_ricci_le_near_start_of_super_ricci_at
    (I := I) g hJ hg ht hSR hEnorm tail.splitPoint e ha haell hK he tail.branch hsrc hmin hRicNear
  dsimp only at hrightLower
  rw [hend, ← hδxeq] at hrightLower
  have hu : 0 < (g t).inner tail.splitPoint tail.endpointVector tail.endpointVector := by
    apply Real.sqrt_pos.mp
    rw [tail.endpointVector_norm]
    exact tail.terminalLength_pos
  obtain ⟨U, hUopen, hxU, hbrU⟩ := branchRadius_open (I := I) tail.branch tail.source_mem hu
  rw [tail.exp_eq] at hxU
  have hbrSpace : ∀ᶠ y in 𝓝 x,
      MDifferentiableAt I 𝓘(ℝ, ℝ) (branchRadius (I := I) (g t) tail.branch) y := by
    filter_upwards [hUopen.mem_nhds hxU] with y hy
    exact ((hbrU y hy).contMDiffAt (hUopen.mem_nhds hy)).mdifferentiableAt (by simp)
  have hbrGrad : MDiffAt (T% fun y : M => gradientFun (I := I) (g t)
      (branchRadius (I := I) (g t) tail.branch) y) x :=
    gradientFun_mdiffOn (I := I) (g t) hUopen hbrU hxU
  have hlap : laplacian (I := I) (LeviCivita (I := I) (g t))
      (g t) ρ₀ x = laplacian (I := I) (LeviCivita (I := I) (g t))
      (g t) (branchRadius (I := I) (g t) tail.branch) x :=
    laplacian_add_const (I := I) (LeviCivita (I := I) (g t))
      (g t) tail.initialLength hbrSpace hbrGrad
  obtain ⟨hρ₀smooth, hρ₀x, hρ₀space, hρ₀grad, hρ₀sq⟩ :=
    calabi_support_regularity (I := I) (g t) hEnorm tail
  refine ⟨ρ, hjoint, ?_, hnonneg, hupper, hL₁diff.add hL₂diff, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hρslice]
    exact hρ₀x
  · rw [hρslice]
    exact hρ₀smooth
  · rw [hρslice]
    exact hρ₀space
  · rw [hρslice]
    exact hρ₀grad
  · rw [hρslice]
    exact hρ₀sq
  · have hd : deriv (fun s => ρ s x) t = deriv L₁ t + deriv (fun s => L₂ s x) t :=
      hL₁diff.hasDerivAt.add hL₂diff.hasDerivAt |>.deriv
    rw [hd, hρslice, hlap]
    change -(_ + K * (tail.initialLength + a)) ≤ deriv L₁ t + deriv (fun s => L₂ s x) t - _
    change -(_ + K * a) ≤ deriv (fun s => L₂ s x) t - _ at hrightLower
    linarith

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem distance_upper_support_of_tail_joint
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J)
    (hEq : ∀ p (v : TangentSpace I p), deriv (fun s => (g s).inner p v v) t =
      -2 * ricciTensor (g t) p v v)
    (hEnorm : IsMetricNorm (I := I) (M := M) (g t))
    {O x : M} {r R a K : ℝ}
    (tail : CalabiTail (I := I) (g t) hEnorm O x r)
    (hr : r = (riemannianEDist I O x).toReal)
    (ha : 0 < a) (haell : a ≤ tail.terminalLength) (hreach : tail.initialLength + a < R)
    (hK : 0 ≤ K)
    (hRic : ∀ y : M, riemannianEDist I O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, ricciTensor (I := I) (g t) y v v ≤
        K * (g t).inner y v v) :
    ∃ ρ : ℝ → M → ℝ,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun z : ℝ × M => ρ z.1 z.2) (t, x) ∧
      ρ t x = r ∧
      (∀ s y, 0 ≤ ρ s y) ∧
      (∀ᶠ y in 𝓝 x, ∀ s : ℝ,
        riemannianEDistOf (I := I) (g s) O y ≤ ENNReal.ofReal (ρ s y)) ∧
      DifferentiableAt ℝ (fun s => ρ s x) t ∧
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (ρ t) x ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (ρ t) y) ∧
      MDiffAt (T% fun y : M => gradientFun (I := I) (g t) (ρ t) y) x ∧
      (g t).inner x (gradientFun (I := I) (g t) (ρ t) x)
        (gradientFun (I := I) (g t) (ρ t) x) = 1 ∧
      -((Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / a +
        K * (tail.initialLength + a)) ≤
        deriv (fun s => ρ s x) t - laplacian (I := I)
          (LeviCivita (I := I) (g t)) (g t) (ρ t) x := by
  exact distance_upper_support_of_tail_joint_of_super_ricci_at g hJ hg ht
    (fun p v => (hEq p v).ge) hEnorm tail hr ha haell hreach hK hRic


attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem distance_upper_support_of_tail
    [RiemannianBundle (fun y : M => TangentSpace I y)]
    [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
    [IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y)]
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J)
    (hEq : ∀ p (v : TangentSpace I p), deriv (fun s => (g s).inner p v v) t =
      -2 * ricciTensor (g t) p v v)
    (hEnorm : IsMetricNorm (I := I) (M := M) (g t))
    {O x : M} {r R a K : ℝ}
    (tail : CalabiTail (I := I) (g t) hEnorm O x r)
    (hr : r = (riemannianEDist I O x).toReal)
    (ha : 0 < a) (haell : a ≤ tail.terminalLength) (hreach : tail.initialLength + a < R)
    (hK : 0 ≤ K)
    (hRic : ∀ y : M, riemannianEDist I O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, ricciTensor (I := I) (g t) y v v ≤
        K * (g t).inner y v v) :
    ∃ ρ : ℝ → M → ℝ,
      ρ t x = r ∧
      (∀ s y, 0 ≤ ρ s y) ∧
      (∀ᶠ y in 𝓝 x, ∀ s : ℝ,
        riemannianEDistOf (I := I) (g s) O y ≤ ENNReal.ofReal (ρ s y)) ∧
      DifferentiableAt ℝ (fun s => ρ s x) t ∧
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (ρ t) x ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (ρ t) y) ∧
      MDiffAt (T% fun y : M => gradientFun (I := I) (g t) (ρ t) y) x ∧
      (g t).inner x (gradientFun (I := I) (g t) (ρ t) x)
        (gradientFun (I := I) (g t) (ρ t) x) = 1 ∧
      -((Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / a +
        K * (tail.initialLength + a)) ≤
        deriv (fun s => ρ s x) t - laplacian (I := I)
          (LeviCivita (I := I) (g t)) (g t) (ρ t) x := by
  obtain ⟨ρ, _, hrest⟩ := distance_upper_support_of_tail_joint
    (I := I) g hJ hg ht hEq hEnorm tail hr ha haell hreach hK hRic
  exact ⟨ρ, hrest⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_joint_distance_upper_support_of_ricci_le_on_ball_of_super_ricci_at
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J)
    (hSR : ∀ p (v : TangentSpace I p), -2 * ricciTensor (g t) p v v ≤
      deriv (fun s => (g s).inner p v v) t)
    {R K : ℝ}
    (hcomplete : RiemannianMetricComplete (I := I) (g t))
    (O : M) (hR : 0 < R) (hK : 0 ≤ K)
    (hRic : ∀ y : M, riemannianEDistOf (I := I) (g t) O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, ricciTensor (I := I) (g t) y v v ≤
        K * (g t).inner y v v)
    (x : M) (hx : R ≤ (riemannianEDistOf (I := I) (g t) O x).toReal) :
    ∃ ρ : ℝ → M → ℝ,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun z : ℝ × M => ρ z.1 z.2) (t, x) ∧
      ρ t x = (riemannianEDistOf (I := I) (g t) O x).toReal ∧
      (∀ s y, 0 ≤ ρ s y) ∧
      (∀ᶠ y in 𝓝 x, ∀ s : ℝ,
        riemannianEDistOf (I := I) (g s) O y ≤ ENNReal.ofReal (ρ s y)) ∧
      DifferentiableAt ℝ (fun s => ρ s x) t ∧
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (ρ t) x ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (ρ t) y) ∧
      MDiffAt (T% fun y : M => gradientFun (I := I) (g t) (ρ t) y) x ∧
      (g t).inner x (gradientFun (I := I) (g t) (ρ t) x)
        (gradientFun (I := I) (g t) (ρ t) x) = 1 ∧
      -(2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R + K * R) ≤
        deriv (fun s => ρ s x) t - laplacian (I := I)
          (LeviCivita (I := I) (g t)) (g t) (ρ t) x := by
  classical
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (fun y : M => TangentSpace I y) := ⟨(g t).toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun y : M => TangentSpace I y) :=
    ⟨⟨(g t).inner, (g t).contMDiff.continuous,
      by intro y v w; rfl⟩⟩
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) (M := M) (g t) := by
    intro y w
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    congr 2
  let r := (riemannianEDist I O x).toReal
  have hx' : R ≤ r := hx
  have hr : 0 < r := hR.trans_le hx'
  have hfin : riemannianEDist I O x ≠ (⊤ : ENNReal) := by
    intro htop
    have hz : r = 0 := by simp only [r, htop, ENNReal.toReal_top]
    linarith
  obtain ⟨v, hv_exp, hv_norm⟩ := minExp_of_ne_top (I := I) (g t) hEnorm O x hfin
  let s₀ := R / (4 * r)
  have hs₀ : s₀ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos hR (mul_pos (by norm_num) hr), ?_⟩
    apply (div_lt_one (mul_pos (by norm_num) hr)).mpr
    linarith
  have hs₀half : s₀ ≤ 1 / 2 := by
    apply (div_le_iff₀ (mul_pos (by norm_num) hr)).mpr
    linarith
  obtain ⟨tail, hleft, hell⟩ := exists_calabiTail_of_split (I := I) (g t) hEnorm (r := r) v hv_exp
    hv_norm hr rfl s₀ hs₀ hs₀half
  have hleft' : tail.initialLength = R / 4 := by
    rw [hleft]
    dsimp only [s₀]
    field_simp [hr.ne']
  have hell' : R / 2 ≤ tail.terminalLength := by
    linarith [tail.length_sum]
  have hreach : tail.initialLength + R / 2 < R := by rw [hleft']; linarith
  obtain ⟨ρ, hjoint, hρx, hnonneg, hupper, htime, hsmooth, hspace, hgrad, hnorm, hbound⟩ :=
    distance_upper_support_of_tail_joint_of_super_ricci_at (I := I) g hJ hg ht hSR
      hEnorm tail rfl (half_pos hR) hell' hreach hK hRic
  refine ⟨ρ, hjoint, hρx, hnonneg, hupper, htime, hsmooth, hspace, hgrad, hnorm, ?_⟩
  have hcoef : (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / (R / 2) =
      2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R := by ring
  rw [hcoef, hleft'] at hbound
  have hKpart : K * (R / 4 + R / 2) ≤ K * R := mul_le_mul_of_nonneg_left (by linarith) hK
  linarith

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_joint_distance_upper_support_of_ricci_le_on_ball
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J)
    (hEq : ∀ p (v : TangentSpace I p), deriv (fun s => (g s).inner p v v) t =
      -2 * ricciTensor (g t) p v v)
    {R K : ℝ}
    (hcomplete : RiemannianMetricComplete (I := I) (g t))
    (O : M) (hR : 0 < R) (hK : 0 ≤ K)
    (hRic : ∀ y : M, riemannianEDistOf (I := I) (g t) O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, ricciTensor (I := I) (g t) y v v ≤
        K * (g t).inner y v v)
    (x : M) (hx : R ≤ (riemannianEDistOf (I := I) (g t) O x).toReal) :
    ∃ ρ : ℝ → M → ℝ,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun z : ℝ × M => ρ z.1 z.2) (t, x) ∧
      ρ t x = (riemannianEDistOf (I := I) (g t) O x).toReal ∧
      (∀ s y, 0 ≤ ρ s y) ∧
      (∀ᶠ y in 𝓝 x, ∀ s : ℝ,
        riemannianEDistOf (I := I) (g s) O y ≤ ENNReal.ofReal (ρ s y)) ∧
      DifferentiableAt ℝ (fun s => ρ s x) t ∧
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (ρ t) x ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (ρ t) y) ∧
      MDiffAt (T% fun y : M => gradientFun (I := I) (g t) (ρ t) y) x ∧
      (g t).inner x (gradientFun (I := I) (g t) (ρ t) x)
        (gradientFun (I := I) (g t) (ρ t) x) = 1 ∧
      -(2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R + K * R) ≤
        deriv (fun s => ρ s x) t - laplacian (I := I)
          (LeviCivita (I := I) (g t)) (g t) (ρ t) x := by
  exact exists_joint_distance_upper_support_of_ricci_le_on_ball_of_super_ricci_at
    g hJ hg ht (fun p v => (hEq p v).ge) hcomplete O hR hK hRic x hx


attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem exists_distance_upper_support_of_ricci_le_on_ball
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J)
    (hEq : ∀ p (v : TangentSpace I p), deriv (fun s => (g s).inner p v v) t =
      -2 * ricciTensor (g t) p v v)
    {R K : ℝ}
    (hcomplete : RiemannianMetricComplete (I := I) (g t))
    (O : M) (hR : 0 < R) (hK : 0 ≤ K)
    (hRic : ∀ y : M, riemannianEDistOf (I := I) (g t) O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, ricciTensor (I := I) (g t) y v v ≤
        K * (g t).inner y v v)
    (x : M) (hx : R ≤ (riemannianEDistOf (I := I) (g t) O x).toReal) :
    ∃ ρ : ℝ → M → ℝ,
      ρ t x = (riemannianEDistOf (I := I) (g t) O x).toReal ∧
      (∀ s y, 0 ≤ ρ s y) ∧
      (∀ᶠ y in 𝓝 x, ∀ s : ℝ,
        riemannianEDistOf (I := I) (g s) O y ≤ ENNReal.ofReal (ρ s y)) ∧
      DifferentiableAt ℝ (fun s => ρ s x) t ∧
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (ρ t) x ∧
      (∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (ρ t) y) ∧
      MDiffAt (T% fun y : M => gradientFun (I := I) (g t) (ρ t) y) x ∧
      (g t).inner x (gradientFun (I := I) (g t) (ρ t) x)
        (gradientFun (I := I) (g t) (ρ t) x) = 1 ∧
      -(2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R + K * R) ≤
        deriv (fun s => ρ s x) t - laplacian (I := I)
          (LeviCivita (I := I) (g t)) (g t) (ρ t) x := by
  obtain ⟨ρ, _, hrest⟩ := exists_joint_distance_upper_support_of_ricci_le_on_ball
    (I := I) g hJ hg ht hEq hcomplete O hR hK hRic x hx
  exact ⟨ρ, hrest⟩

end DifferentialGeometry.Geometry.Riemannian.MetricFamily
