/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.HeatThirdEvolutionBounds
import RicciFlow.Bamler.MetricFlow.HeatThirdEvolution
import RicciFlow.Geometry.Operator.Hessian.ThirdCommutatorTime

/-!
# The tensor evolution of `∇³u` under Ricci flow

Let `B = ∇²u` and `T = ∇B = ∇³u`. Along a Ricci flow, at a time regular for the flow and for the
heat solution,

* `∂_t B = ΔB + Q(B)` (`hessTensorAt_hasDerivAt_lap_add_reaction`),
* `∂_t T = ∇(∂_t B) - Σ_i B(…, Γ̇(v_i, w), …)` (`flow_covStep_hasDerivAt_on`),
* `ΔT = ∇ΔB + [Δ, ∇]B` (`lapField_covStep`),

so `∂_t T - ΔT = ∇Q(B) - [Δ, ∇]B - Σ_i B(…, Γ̇, …)`. Each term is bounded by
`|Rm| |∇B| + |∇Rm| |B|` (the Leibniz rule for the Ricci identity, the Ricci identity for `∇B`,
and `Γ̇ = ∇Ric * g⁻¹`).

* `thirdTensorConst`: the constant `C₀(n)`.
* `thirdTensorEvolutionOn`: `ThirdTensorEvolutionOn 𝓘(ℝ, E) M (thirdTensorConst n)`.
* `thirdTensorEvolution`: `ThirdTensorEvolutionStatement`.
-/

set_option autoImplicit false

open Set Filter Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry.HeatGradient RicciFlow.Geometry.HessianEvolution
open RicciFlow.Geometry.ThirdCommutator
open scoped Manifold ContDiff Topology

noncomputable section

namespace Bamler.StdParabolic

/-- The constant `C₀(n)` of the tensor evolution of `∇³u`. -/
def thirdTensorConst (n : ℕ) : ℝ :=
  6 * Real.sqrt ((n : ℝ) ^ 5) * Real.sqrt ((n : ℝ) ^ 7) +
    3 * (n : ℝ) * Real.sqrt ((n : ℝ) ^ 5) ^ 2 + 6 * (n : ℝ) ^ 2 * Real.sqrt ((n : ℝ) ^ 3)

theorem thirdTensorConst_nonneg (n : ℕ) : 0 ≤ thirdTensorConst n := by
  unfold thirdTensorConst
  positivity

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

local notation "TF " k => Tensor0SField (𝕜 := ℝ) (E := E) (H := E) (I := 𝓘(ℝ, E)) (M := M)
  (n := (∞ : WithTop ℕ∞)) k

omit [T2Space M] in
theorem sqrt_normSq0S_sub_le' (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (x : M) (s : ℕ)
    (A B : Tensor0SSpace s 𝓘(ℝ, E) x) :
    Real.sqrt (normSq0S g x s (A - B)) ≤
      Real.sqrt (normSq0S g x s A) + Real.sqrt (normSq0S g x s B) := by
  rw [sub_eq_add_neg]
  refine (sqrt_normSq0S_add_le g x s A (-B)).trans_eq ?_
  rw [normSq0S_neg]

/-- **The pointwise defect bound.** If `G` is bounded by `6 n² n^(3/2) |∇Rm| |B|`, then
`|∇(ΔB + Q(B)) - G - Δ∇B| ≤ C₀(n) (|Rm| |∇B| + |∇Rm| |B|)`. -/
theorem sqrt_normSq_thirdDefect_le (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (B : TF 2) (x : M)
    (G : Tensor0SSpace 3 𝓘(ℝ, E) x)
    (hG : Real.sqrt (normSq0S g x 3 G) ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 3) *
        (2 * (Module.finrank ℝ E : ℝ) * ((3 * (Module.finrank ℝ E : ℝ) * curvDerivNorm 1 g x) *
          Real.sqrt (normSq0S g x 2 (B x))))) :
    Real.sqrt (normSq0S g x 3
        (covStep g 2 (lapField g 2 B + hessReactionField g B) x - G -
          lapField g 3 (covStep g 2 B) x)) ≤
      thirdTensorConst (Module.finrank ℝ E) *
        (curvDerivNorm 0 g x * Real.sqrt (normSq0S g x 3 (covStep g 2 B x)) +
          curvDerivNorm 1 g x * Real.sqrt (normSq0S g x 2 (B x))) := by
  have heq : covStep g 2 (lapField g 2 B + hessReactionField g B) x - G -
      lapField g 3 (covStep g 2 B) x =
      (covStep g 2 (hessReactionField g B) x - lapCommField g 2 B x) - G := by
    rw [covStep_add, lapField_covStep, ContMDiffSection.coe_add, Pi.add_apply,
      ContMDiffSection.coe_add, Pi.add_apply]
    abel
  rw [heq]
  set n : ℝ := (Module.finrank ℝ E : ℝ)
  set R0 := curvDerivNorm 0 g x
  set R1 := curvDerivNorm 1 g x
  set b2 := Real.sqrt (normSq0S g x 2 (B x))
  set b3 := Real.sqrt (normSq0S g x 3 (covStep g 2 B x))
  set X := Real.sqrt (normSq0S g x 5 (covStep g 4 (ricciSwapField g 2 B) x))
  set Y := Real.sqrt (normSq0S g x 5 (ricciSwapField g 3 (covStep g 2 B) x))
  set P := Real.sqrt (n ^ 5)
  set Q := Real.sqrt (n ^ 7)
  set S3 := Real.sqrt (n ^ 3)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hR0 : 0 ≤ R0 := Real.sqrt_nonneg _
  have hR1 : 0 ≤ R1 := Real.sqrt_nonneg _
  have hb2 : 0 ≤ b2 := Real.sqrt_nonneg _
  have hb3 : 0 ≤ b3 := Real.sqrt_nonneg _
  have hP : 0 ≤ P := Real.sqrt_nonneg _
  have hS3 : 0 ≤ S3 := Real.sqrt_nonneg _
  have hX : X ≤ 2 * Q * (R1 * b2 + R0 * b3) := sqrt_normSq_covStep_ricciSwapField_two_le g B x
  have hY : Y ≤ P * (3 * n * (R0 * b3)) := by
    have h := sqrt_normSq_ricciSwapField_le g (covStep g 2 B) x
    push_cast at h
    exact h
  have hQB : Real.sqrt (normSq0S g x 3 (covStep g 2 (hessReactionField g B) x)) ≤ 2 * P * X :=
    sqrt_normSq_covStep_hessReaction_le g B x
  have hLC : Real.sqrt (normSq0S g x 3 (lapCommField g 2 B x)) ≤ P * (X + Y) :=
    sqrt_normSq_lapCommField_two_le g B x
  have h1 := sqrt_normSq0S_sub_le' g x 3
    (covStep g 2 (hessReactionField g B) x - lapCommField g 2 B x) G
  have h2 := sqrt_normSq0S_sub_le' g x 3 (covStep g 2 (hessReactionField g B) x)
    (lapCommField g 2 B x)
  have hX3 : 3 * P * X ≤ 3 * P * (2 * Q * (R1 * b2 + R0 * b3)) :=
    mul_le_mul_of_nonneg_left hX (by positivity)
  have hY1 : P * Y ≤ P * (P * (3 * n * (R0 * b3))) := mul_le_mul_of_nonneg_left hY hP
  have hd1 : 0 ≤ 3 * n * P ^ 2 * (R1 * b2) := by positivity
  have hd2 : 0 ≤ 6 * n ^ 2 * S3 * (R0 * b3) := by positivity
  unfold thirdTensorConst
  nlinarith [h1, h2, hQB, hLC, hG, hX3, hY1, hd1, hd2]

end Pointwise

section Flow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]

local notation "TF " k => Tensor0SField (𝕜 := ℝ) (E := E) (H := E) (I := 𝓘(ℝ, E)) (M := M)
  (n := (∞ : WithTop ℕ∞)) k

omit [SigmaCompactSpace M] in
theorem hessianSec_congr (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {f f' : M → ℝ} (h : f = f')
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f) (hf' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ f') :
    hessianSec (metricCov g) (metricCov_smooth g) f hf =
      hessianSec (metricCov g) (metricCov_smooth g) f' hf' := by
  subst h
  rfl

/-- **The tensor evolution of `∇³u`**, on every manifold modelled on a finite-dimensional inner
product space, with the constant `thirdTensorConst n`. -/
theorem thirdTensorEvolutionOn :
    ThirdTensorEvolutionOn 𝓘(ℝ, E) M (thirdTensorConst (Module.finrank ℝ E)) := by
  classical
  intro D S hS Du u hu t htD htu x
  set g := S.base.metric t with hgdef
  have hut : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (u t) := hu.sliceSmooth t (Du.regular_subset htu)
  set B := hessianSec (metricCov g) (metricCov_smooth g) (u t) hut with hBdef
  -- a globally smooth replacement of `u s`
  set v : ℝ → M → ℝ := fun s => if ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (u s) then u s else 0 with hvdef
  have hv : ∀ s, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (v s) := by
    intro s
    simp only [hvdef]
    split_ifs with h
    · exact h
    · exact contMDiff_const
  have hvu : ∀ s ∈ Du.regular, v s = u s := fun s hs => by
    simp [hvdef, hu.sliceSmooth s (Du.regular_subset hs)]
  set A : ℝ → TF 2 := fun s => hessianSec (metricCov (S.base.metric s))
    (metricCov_smooth (S.base.metric s)) (v s) (hv s) with hAdef
  set J := D.regular ∩ Du.regular with hJdef
  have hJo : IsOpen J := D.regular_isOpen.inter Du.regular_isOpen
  have htJ : t ∈ J := ⟨htD, htu⟩
  -- joint smoothness of `A`
  have hg := hS.smoothMetric.metricCLMSection_contMDiffOn (J := J) inter_subset_left
  have hgram := chartGramMatrix_joint_contMDiffOn S.base.metric J hg
  have hu' : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => u p.1 p.2)
      (J ×ˢ univ) := hu.jointSmooth.mono (prod_mono inter_subset_right subset_rfl)
  let A1 : ℝ → TF 1 := fun s => duSec (v s) (hv s)
  have hbase : ∀ (x₀ : M) (n : Fin 1 → CoordinateIdx (𝕜 := ℝ) E),
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => frameComp0S (A1 p.1) (coordinateFrameAt (I := 𝓘(ℝ, E)) x₀) p.2 n)
        (J ×ˢ chartLeviCivitaGoodSet (I := 𝓘(ℝ, E)) x₀) := by
    intro x₀ n p hp
    have hx : p.2 ∈ coordinateFrameSet (I := 𝓘(ℝ, E)) x₀ :=
      chartLeviCivitaGoodSet_mem_baseSet hp.2
    have hF : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => u q.1 q.2) p :=
      hu'.contMDiffAt ((hJo.prod isOpen_univ).mem_nhds ⟨hp.1, mem_univ _⟩)
    have hX := (coordinateFrameAt_isLocalFrame (I := 𝓘(ℝ, E)) x₀).contMDiffAt
      (coordinateFrameSet_open (I := 𝓘(ℝ, E)) x₀) hx (n 0)
    have hd := contMDiffAt_partial_mvfderiv_apply_infty (F := fun q : ℝ × M => u q.1 q.2)
      (t := p.1) (x := p.2) hF hX
    refine (hd.contMDiffWithinAt).congr (fun q hq => ?_) ?_
    · simp only [frameComp0S_apply, A1, duSec_apply, hvu q.1 hq.1.2]
      rw [← differential1FormFun_apply_eq_mvfderiv]
      congr 1
      funext a
      rw [Subsingleton.elim a 0]
    · simp only [frameComp0S_apply, A1, duSec_apply, hvu p.1 hp.1.2]
      rw [← differential1FormFun_apply_eq_mvfderiv]
      congr 1
      funext a
      rw [Subsingleton.elim a 0]
  have hC := iterCov_family_components_jointSmooth S.base.metric J hJo.uniqueDiffOn hgram A1
  have hA : ∀ V : Fin 2 → ContMDiffSection 𝓘(ℝ, E) E (∞ : WithTop ℕ∞)
      (TangentSpace 𝓘(ℝ, E) : M → Type _),
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => A p.1 p.2 (fun i => V i p.2)) (J ×ˢ univ) := by
    intro V
    refine family_apply_sections_contMDiffOn' A (fun x₀ n => ?_) V
    refine (hC x₀ (hbase x₀) 1 n).congr fun p _ => ?_
    simp only [hAdef]
    rw [hessianSec_eq_covStep_duSec]
    rfl
  -- the time derivative of `A`
  set Ad := lapField g 2 B + hessReactionField g B with hAddef
  have hAy : ∀ s ∈ Du.regular, ∀ y, A s y = hessTensorAt (S.base.metric s) (u s) y := by
    intro s hs y
    simp only [hAdef]
    rw [hessianSec_eq_hessTensorAt, hvu s hs]
  have hAd : ∀ y (w : Fin 2 → TangentSpace 𝓘(ℝ, E) y),
      HasDerivAt (fun s => A s y w) (Ad y w) t := by
    intro y w
    refine (hessTensorAt_hasDerivAt_lap_add_reaction S hS hu htD htu hut y w).congr_of_eventuallyEq
      ?_
    filter_upwards [Du.regular_isOpen.mem_nhds htu] with s hs
    rw [hAy s hs y]
  have hAt : A t = B := hessianSec_congr g (hvu t htu) _ _
  -- the time derivative of `T = ∇³u`
  have hd : ∀ w : Fin 3 → TangentSpace 𝓘(ℝ, E) x,
      HasDerivAt (fun s => thirdCovTensor (S.base.metric s) (u s) x w)
        (covStep g 2 Ad x w - ∑ i, B x (Function.update (Fin.tail w) i
          (leviCivitaVariation S.base.metric t x (Fin.tail w i) (w 0)))) t := by
    intro w
    have h := flow_covStep_hasDerivAt_on S hS A Ad hJo hA htJ htD hAd x (w 0) (Fin.tail w)
    rw [Fin.cons_self_tail, hAt] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Du.regular_isOpen.mem_nhds htu] with s hs
    rw [thirdCovTensor_of_smooth _ (hu.sliceSmooth s (Du.regular_subset hs)),
      hessianSec_congr (S.base.metric s) (hvu s hs).symm _ (hv s)]
    rfl
  obtain ⟨Tdot, hTdot⟩ := exists_tensor0S_of_hasDerivAt
    (fun s => thirdCovTensor (S.base.metric s) (u s) x) _ hd
  refine ⟨Tdot, fun w => by rw [hTdot]; exact hd w, ?_⟩
  intro b horth
  have hinv : MetricInverseInBasis g x b (identityInvMetric (Idx := Fin _)) :=
    metricInverseInBasis_identity_of_orthonormal g b horth
  -- the connection-variation tensor
  set G := covStep g 2 Ad x - Tdot with hGdef
  have hG : ∀ w : Fin 3 → TangentSpace 𝓘(ℝ, E) x, G w = ∑ i : Fin 2, B x
      (Function.update (Fin.tail w) i
        (leviCivitaVariation S.base.metric t x (Fin.tail w i) (w 0))) := by
    intro w
    rw [hGdef, sub_apply, hTdot]
    ring
  have hTd : Tdot = covStep g 2 Ad x - G := by
    rw [hGdef]
    abel
  have hL : ∀ p w l, |g.inner x (leviCivitaVariation S.base.metric t x (b p) (b w)) (b l)| ≤
      3 * (Module.finrank ℝ E : ℝ) * curvDerivNorm 1 g x := by
    intro p w l
    have hLV := leviCivita_variation_pair_eq_neg_ricci_cov_deriv S hS ⟨t, htD⟩ x (b w) (b p)
      (b l)
    have hLV' : g.inner x (leviCivitaVariation S.base.metric t x (b p) (b w)) (b l) =
        -totalNabla0SFun 2 (metricCov g) (metricRicci g) x (Fin.cons (b w) (vec2 (b p) (b l))) -
          totalNabla0SFun 2 (metricCov g) (metricRicci g) x (Fin.cons (b p) (vec2 (b w) (b l))) +
          totalNabla0SFun 2 (metricCov g) (metricRicci g) x
            (Fin.cons (b l) (vec2 (b w) (b p))) := hLV
    rw [hLV']
    have e1 := abs_nablaRicci_basis_le g x b horth w p l
    have e2 := abs_nablaRicci_basis_le g x b horth p w l
    have e3 := abs_nablaRicci_basis_le g x b horth l w p
    have hcard : ((Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) : ℕ) : ℝ) =
        (Module.finrank ℝ E : ℝ) := rfl
    rw [hcard] at e1 e2 e3
    have habs := abs_add_three
      (-totalNabla0SFun 2 (metricCov g) (metricRicci g) x (Fin.cons (b w) (vec2 (b p) (b l))))
      (-totalNabla0SFun 2 (metricCov g) (metricRicci g) x (Fin.cons (b p) (vec2 (b w) (b l))))
      (totalNabla0SFun 2 (metricCov g) (metricRicci g) x (Fin.cons (b l) (vec2 (b w) (b p))))
    rw [abs_neg, abs_neg] at habs
    rw [sub_eq_add_neg]
    linarith
  have hGb := sqrt_normSq_gammaTerm_le g B x b horth (leviCivitaVariation S.base.metric t x) G hG
    (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) hL
  have hlap : metricTrace0S2TensorInBasis b identityInvMetric
      (covStep g 4 (covStep g 3 (thirdCovTensor g (u t))) x) = lapField g 3 (covStep g 2 B) x := by
    rw [thirdCovTensor_of_smooth g hut]
    exact lapField_eq_metricTrace0S2TensorInBasis g (covStep g 2 B) x b identityInvMetric hinv
  rw [hlap, hTd, hess3NormSq_eq g hut x, hessNormSq_eq g hut x]
  exact sqrt_normSq_thirdDefect_le g B x G hGb

end Flow

universe u uE

/-- **The tensor evolution of `∇³u` under Ricci flow** (`ThirdTensorEvolutionStatement`), with
`C₀(n) = thirdTensorConst n`. -/
theorem thirdTensorEvolution : ThirdTensorEvolutionStatement.{u, uE} := by
  intro n
  refine ⟨thirdTensorConst n, thirdTensorConst_nonneg n, ?_⟩
  intro E _ _ _ hE M _ _ _ _ _
  have h := thirdTensorEvolutionOn (E := E) (M := M)
  rwa [hE] at h

end Bamler.StdParabolic
