/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.FlatIsometricActionGeneratorChildren
import RicciFlow.Bamler.Structure.FlatIsometricActionOrbitChildren
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-! # (β1a-1c) and (β1a-1d) over the flat chart and local Mazur–Ulam

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, line 7138.
The children (β1a-1c) `FlatIsometricActionOrbitDifferentiableStatement` and (β1a-1d)
`FlatIsometricActionVelocitySmoothStatement` of `FlatIsometricActionGeneratorChildren.lean` are
proved over the two route children (β1a-1a) `FlatChartDistanceStatement` and (β1a-1b)
`LocalMazurUlamStatement` (owned by Lane A, taken as hypotheses):

* `flatIsometricActionOrbitDifferentiable_of_flatChart_mazurUlam`;
* `flatIsometricActionVelocitySmooth_of_flatChart_mazurUlam`.

*Route.* At `x₀` take a flat chart `Ψ` ((β1a-1a)) and a ball `B ∋ Ψ x₀` in its target with
`Φ(Ψ⁻¹ B × {‖w‖ < ε}) ⊆ Ψ.source`. On `B`, `p ↦ Ψ (Φ (Ψ⁻¹ p, w))` preserves distances, so equals an
affine isometry `A w` ((β1a-1b)). For `|s|, |t| < δ`, `A ((s + t) v) = A (s v) ∘ A (t v)` on an
open set, hence everywhere; `s ↦ A (s v) p` is continuous. The analytic leaf
`FlatIsoOrbit.flatIsoOrbit_affineFamily_hasDerivAt` (`FlatIsometricActionOrbitChildren.lean`)
gives `(d/dt)|₀ A (t v) p = D p + b`. Near `x₀` the orbit is `Ψ⁻¹ ∘ (t ↦ A (t v) (Ψ y))`, so it is
differentiable and its velocity is `(DΨ)⁻¹ (D (Ψ y) + b)`, the pullback by `Ψ` of a smooth
(affine) vector field, which is smooth (`ContMDiffAt.mpullback_vectorField_preimage`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u
namespace RicciFlow.Bamler.Structure
namespace FlatIsoOrbit

section PartialDiffeo

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H₁ : Type*} [TopologicalSpace H₁] {H₂ : Type*} [TopologicalSpace H₂]
  {I : ModelWithCorners 𝕜 E H₁} {J : ModelWithCorners 𝕜 F H₂}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H₁ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H₂ N] {n : WithTop ℕ∞}

private theorem pd_left (Ψ : PartialDiffeomorph I J M N n) {y : M} (hy : y ∈ Ψ.source) :
    Ψ.symm (Ψ y) = y :=
  Ψ.left_inv hy

private theorem pd_right (Ψ : PartialDiffeomorph I J M N n) {p : N} (hp : p ∈ Ψ.target) :
    Ψ (Ψ.symm p) = p :=
  Ψ.right_inv hp

private theorem pd_map_source (Ψ : PartialDiffeomorph I J M N n) {y : M} (hy : y ∈ Ψ.source) :
    Ψ y ∈ Ψ.target :=
  Ψ.map_source hy

private theorem pd_map_target (Ψ : PartialDiffeomorph I J M N n) {p : N} (hp : p ∈ Ψ.target) :
    Ψ.symm p ∈ Ψ.source :=
  Ψ.map_target hp

private theorem pd_continuousOn (Ψ : PartialDiffeomorph I J M N n) :
    ContinuousOn Ψ Ψ.source :=
  Ψ.contMDiffOn.continuousOn

private theorem pd_symm_continuousOn (Ψ : PartialDiffeomorph I J M N n) :
    ContinuousOn Ψ.symm Ψ.target :=
  Ψ.symm.contMDiffOn.continuousOn

/-- The differential of a partial diffeomorphism is invertible, with inverse the differential of
the inverse map. -/
private theorem pd_mfderiv_inverse [IsManifold I 1 M] [IsManifold J 1 N]
    (Ψ : PartialDiffeomorph I J M N n) (hn : n ≠ 0) {y : M} (hy : y ∈ Ψ.source) :
    (mfderiv I J Ψ y).IsInvertible ∧
      (mfderiv I J Ψ y).inverse = mfderiv J I Ψ.symm (Ψ y) := by
  have hΨd : MDifferentiableAt I J Ψ y := Ψ.mdifferentiableAt hn hy
  have hΨsd : MDifferentiableAt J I Ψ.symm (Ψ y) :=
    Ψ.symm.mdifferentiableAt hn (pd_map_source Ψ hy)
  have hΨd' : MDifferentiableAt I J Ψ (Ψ.symm (Ψ y)) := by
    rw [pd_left Ψ hy]
    exact hΨd
  have e1 : (Ψ.symm ∘ Ψ) =ᶠ[𝓝 y] id := by
    filter_upwards [Ψ.open_source.mem_nhds hy] with z hz
    exact pd_left Ψ hz
  have e2 : (Ψ ∘ Ψ.symm) =ᶠ[𝓝 (Ψ y)] id := by
    filter_upwards [Ψ.open_target.mem_nhds (pd_map_source Ψ hy)] with z hz
    exact pd_right Ψ hz
  have h1 := ((hΨsd.comp y hΨd).hasMFDerivAt.congr_of_eventuallyEq_abuse e1.symm).mfderiv
  rw [mfderiv_comp y hΨsd hΨd, mfderiv_id] at h1
  have h2 := ((hΨd'.comp (Ψ y) hΨsd).hasMFDerivAt.congr_of_eventuallyEq_abuse e2.symm).mfderiv
  rw [mfderiv_comp (Ψ y) hΨd' hΨsd, mfderiv_id] at h2
  let Q : TangentSpace J (Ψ y) →L[𝕜] TangentSpace I y := mfderiv J I Ψ.symm (Ψ y)
  let P' : TangentSpace I y →L[𝕜] TangentSpace J (Ψ y) := mfderiv I J Ψ (Ψ.symm (Ψ y))
  have hP' : P' = mfderiv I J Ψ y := by
    simp only [P']
    rw [pd_left Ψ hy]
  have hl : Function.LeftInverse Q (mfderiv I J Ψ y) := fun u =>
    (DFunLike.congr_fun h1 u).symm
  have hr : Function.RightInverse Q (mfderiv I J Ψ y) := by
    intro u
    rw [← hP']
    exact (DFunLike.congr_fun h2 u).symm
  let e := ContinuousLinearEquiv.equivOfInverse (mfderiv I J Ψ y) Q hl hr
  have he : (e : TangentSpace I y →L[𝕜] TangentSpace J (Ψ y)) = mfderiv I J Ψ y := rfl
  refine ⟨⟨e, he⟩, ?_⟩
  rw [← he, ContinuousLinearMap.inverse_equiv]
  rfl

end PartialDiffeo

/-- An affine isometry is determined on a line through `q` by its values at `q` and one other
point. -/
private theorem affineIsometry_eq_of_ne {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) (p q : EuclideanSpace ℝ (Fin d))
    {η : ℝ} (hη : η ≠ 0) : f p = f q + η⁻¹ • (f (q + η • (p - q)) - f q) := by
  have h1 : f (q + η • (p - q)) - f q = η • (f p - f q) := by
    rw [← vsub_eq_sub (f (q + η • (p - q))) (f q), ← f.map_vsub, vsub_eq_sub,
      add_sub_cancel_left, map_smul, ← vsub_eq_sub p q, f.map_vsub, vsub_eq_sub]
  rw [h1, smul_smul, inv_mul_cancel₀ hη, one_smul, add_sub_cancel]

/-- `|t| < c` holds near `0`. -/
private theorem eventually_abs_lt' {c : ℝ} (hc : 0 < c) : ∀ᶠ t : ℝ in 𝓝 0, |t| < c := by
  filter_upwards [(isOpen_Ioo (a := -c) (b := c)).mem_nhds ⟨by linarith, hc⟩] with t ht
  exact abs_lt.mpr ht

/-- **The local affine model of the action in a flat chart.** -/
private theorem exists_flatChart_affineFamily (hD : FlatChartDistanceStatement.{u})
    (hM : LocalMazurUlamStatement) {d : ℕ}
    [NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))] {M : Type u}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] (g : SmoothRiemannianMetric (𝓡 d) M)
    (hflat : ∀ x, metricRm04At g x = 0)
    (Φ : M × EuclideanSpace ℝ (Fin 2) → M) (hΦ : Continuous Φ) (h0 : ∀ x, Φ (x, 0) = x)
    (hadd : ∀ x v w, Φ (Φ (x, v), w) = Φ (x, v + w))
    (hiso : ∀ x x' v, riemannianEDistOf g (Φ (x, v)) (Φ (x', v)) = riemannianEDistOf g x x')
    (x₀ : M) (v : EuclideanSpace ℝ (Fin 2)) :
    ∃ (Ψ : PartialDiffeomorph (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) M
        (EuclideanSpace ℝ (Fin d)) ∞) (B : Set (EuclideanSpace ℝ (Fin d)))
      (A : ℝ → EuclideanSpace ℝ (Fin d) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d)) (δ : ℝ),
      x₀ ∈ Ψ.source ∧ IsOpen B ∧ Ψ x₀ ∈ B ∧ B ⊆ Ψ.target ∧ 0 < δ ∧
      (∀ p, A 0 p = p) ∧
      (∀ s t, |s| < δ → |t| < δ → ∀ p, A (s + t) p = A s (A t p)) ∧
      (∀ p, ContinuousOn (fun s => A s p) (Ioo (-δ) δ)) ∧
      ∀ p ∈ B, ∀ t : ℝ, |t| < δ →
        Φ (Ψ.symm p, t • v) ∈ Ψ.source ∧ A t p = Ψ (Φ (Ψ.symm p, t • v)) := by
  obtain ⟨Ψ, hx₀, -, hdist⟩ := hD d M g hflat x₀
  have hp₀ : Ψ x₀ ∈ Ψ.target := pd_map_source Ψ hx₀
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.1 Ψ.open_target _ hp₀
  have hO : IsOpen (Ψ.source ∩ Ψ ⁻¹' Metric.ball (Ψ x₀) r) :=
    (pd_continuousOn Ψ).isOpen_inter_preimage Ψ.open_source Metric.isOpen_ball
  have hΦO : Φ ⁻¹' (Ψ.source ∩ Ψ ⁻¹' Metric.ball (Ψ x₀) r) ∈ 𝓝 (x₀, 0) := by
    refine hΦ.continuousAt.preimage_mem_nhds ?_
    rw [h0]
    exact hO.mem_nhds ⟨hx₀, Metric.mem_ball_self hr⟩
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hΦO
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  have hsymm : ContinuousAt Ψ.symm (Ψ x₀) :=
    (pd_symm_continuousOn Ψ).continuousAt (Ψ.open_target.mem_nhds hp₀)
  have hU' : Ψ.symm ⁻¹' U ∈ 𝓝 (Ψ x₀) := by
    refine hsymm.preimage_mem_nhds ?_
    rw [pd_left Ψ hx₀]
    exact hU
  obtain ⟨r', hr', hr'U⟩ := Metric.mem_nhds_iff.1 hU'
  obtain ⟨B, hBo, hBc, hp₀B, hBt, hBU⟩ : ∃ B : Set (EuclideanSpace ℝ (Fin d)), IsOpen B ∧
      Convex ℝ B ∧ Ψ x₀ ∈ B ∧ B ⊆ Ψ.target ∧ ∀ p ∈ B, Ψ.symm p ∈ U :=
    ⟨Metric.ball (Ψ x₀) (min r r'), Metric.isOpen_ball, convex_ball _ _,
      Metric.mem_ball_self (lt_min hr hr'),
      (Metric.ball_subset_ball (min_le_left _ _)).trans hrB,
      fun p hp => hr'U (Metric.ball_subset_ball (min_le_right _ _) hp)⟩
  have hmaps : ∀ p ∈ B, ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ < ε →
      Φ (Ψ.symm p, w) ∈ Ψ.source := by
    intro p hp w hw
    have hw' : w ∈ V := hεV (by simpa using hw)
    exact (hUV (mk_mem_prod (hBU p hp) hw')).1
  have hsrc : ∀ p ∈ B, Ψ.symm p ∈ Ψ.source := fun p hp => pd_map_target Ψ (hBt hp)
  have hdistF : ∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ < ε → ∀ p ∈ B, ∀ p' ∈ B,
      dist (Ψ (Φ (Ψ.symm p, w))) (Ψ (Φ (Ψ.symm p', w))) = dist p p' := by
    intro w hw p hp p' hp'
    have h1 := hdist _ (hmaps p hp w hw) _ (hmaps p' hp' w hw)
    rw [hiso, hdist _ (hsrc p hp) _ (hsrc p' hp'), pd_right Ψ (hBt hp),
      pd_right Ψ (hBt hp')] at h1
    rw [dist_edist, dist_edist, ← h1]
  have hAex : ∀ w : EuclideanSpace ℝ (Fin 2),
      ∃ Aw : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d),
        ‖w‖ < ε → EqOn (fun p => Ψ (Φ (Ψ.symm p, w))) Aw B := by
    intro w
    by_cases hw : ‖w‖ < ε
    · obtain ⟨Aw, hAw⟩ := hM d B (fun p => Ψ (Φ (Ψ.symm p, w))) hBo hBc (hdistF w hw)
      exact ⟨Aw, fun _ => hAw⟩
    · exact ⟨AffineIsometryEquiv.refl ℝ _, fun h => absurd h hw⟩
  choose Aw hAw using hAex
  let A : ℝ → EuclideanSpace ℝ (Fin d) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun t => (Aw (t • v)).toAffineIsometry
  have hAB : ∀ t : ℝ, ‖t • v‖ < ε → ∀ p ∈ B, A t p = Ψ (Φ (Ψ.symm p, t • v)) :=
    fun t ht p hp => (hAw (t • v) ht hp).symm
  -- the time window
  have hc1 : Continuous fun t : ℝ => Φ (x₀, t • v) :=
    hΦ.comp (continuous_const.prodMk (continuous_id.smul continuous_const))
  have hcont0 : ContinuousAt (fun t : ℝ => Ψ (Φ (x₀, t • v))) 0 := by
    have hΨc : ContinuousAt Ψ (Φ (x₀, (0 : ℝ) • v)) := by
      rw [zero_smul, h0]
      exact (pd_continuousOn Ψ).continuousAt (Ψ.open_source.mem_nhds hx₀)
    exact ContinuousAt.comp (g := Ψ) (f := fun t : ℝ => Φ (x₀, t • v)) hΨc hc1.continuousAt
  have hnorm : ContinuousAt (fun t : ℝ => ‖t • v‖) 0 :=
    (continuous_id.smul continuous_const).norm.continuousAt
  have hev : ∀ᶠ t : ℝ in 𝓝 0, Ψ (Φ (x₀, t • v)) ∈ B ∧ ‖t • v‖ < ε / 2 := by
    have e1 : ∀ᶠ t : ℝ in 𝓝 0, Ψ (Φ (x₀, t • v)) ∈ B := hcont0.eventually_mem (by
      simp only [zero_smul, h0]
      exact hBo.mem_nhds hp₀B)
    have e2 : ∀ᶠ t : ℝ in 𝓝 0, ‖t • v‖ ∈ Iio (ε / 2) := hnorm.eventually_mem (by
      simp only [zero_smul, norm_zero]
      exact Iio_mem_nhds (half_pos hε))
    filter_upwards [e1, e2] with t h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1 hev
  have hδP' : ∀ t : ℝ, |t| < δ → Ψ (Φ (x₀, t • v)) ∈ B ∧ ‖t • v‖ < ε / 2 :=
    fun t ht => hδP (by rwa [Real.dist_eq, sub_zero])
  have hδε : ∀ t : ℝ, |t| < δ → ‖t • v‖ < ε := fun t ht => by
    linarith [(hδP' t ht).2]
  -- affine isometries agreeing on an open set agree
  have hext : ∀ (f₁ f₂ : EuclideanSpace ℝ (Fin d) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
      (S : Set (EuclideanSpace ℝ (Fin d))), IsOpen S → S.Nonempty → EqOn f₁ f₂ S →
      ∀ p, f₁ p = f₂ p := by
    intro f₁ f₂ S hS hne h p
    have := AffineMap.ext_on (hS.affineSpan_eq_top hne) (f := f₁.toAffineMap)
      (g := f₂.toAffineMap) h
    exact congrArg (fun f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) => f p) this
  refine ⟨Ψ, B, A, δ, hx₀, hBo, hp₀B, hBt, hδ, ?_, ?_, ?_, ?_⟩
  · -- `A 0 = id`
    intro p
    refine hext (A 0) (AffineIsometry.id) B hBo ⟨_, hp₀B⟩ (fun q hq => ?_) p
    rw [AffineIsometry.id_apply, hAB 0 (by simpa using hε) q hq, zero_smul, h0,
      pd_right Ψ (hBt hq)]
  · -- the local group law
    intro s t hs ht p
    have hst : ‖(s + t) • v‖ < ε := by
      rw [add_smul]
      linarith [norm_add_le (s • v) (t • v), (hδP' s hs).2, (hδP' t ht).2]
    have hAt : A t (Ψ x₀) ∈ B := by
      rw [hAB t (hδε t ht) (Ψ x₀) hp₀B, pd_left Ψ hx₀]
      exact (hδP' t ht).1
    refine hext (A (s + t)) ((A s).comp (A t)) (B ∩ A t ⁻¹' B)
      (hBo.inter (hBo.preimage (A t).continuous)) ⟨Ψ x₀, hp₀B, hAt⟩ (fun q hq => ?_) p
    rw [AffineIsometry.coe_comp, Function.comp_apply, hAB s (hδε s hs) (A t q) hq.2,
      hAB t (hδε t ht) q hq.1, hAB (s + t) hst q hq.1,
      pd_left Ψ (hmaps q hq.1 _ (hδε t ht)), hadd, add_smul, add_comm (t • v)]
  · -- continuity of the orbits of `A`
    have hcB : ∀ q ∈ B, ContinuousOn (fun s => A s q) (Ioo (-δ) δ) := by
      intro q hq
      have hin : ∀ s ∈ Ioo (-δ) δ, ‖s • v‖ < ε := fun s hs => hδε s (abs_lt.mpr hs)
      refine ContinuousOn.congr ?_ (fun s hs => hAB s (hin s hs) q hq)
      refine (pd_continuousOn Ψ).comp
        (hΦ.comp (continuous_const.prodMk (continuous_id.smul continuous_const))).continuousOn
        (fun s hs => hmaps q hq _ (hin s hs))
    intro p
    have htend : Tendsto (fun η : ℝ => Ψ x₀ + η • (p - Ψ x₀)) (𝓝[≠] 0) (𝓝 (Ψ x₀)) := by
      have hcη : Continuous fun η : ℝ => Ψ x₀ + η • (p - Ψ x₀) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have := (hcη.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
      simpa using this
    obtain ⟨η, hηB, hη⟩ :=
      ((htend.eventually (hBo.mem_nhds hp₀B)).and self_mem_nhdsWithin).exists
    have hq : ContinuousOn (fun s => A s (Ψ x₀ + η • (p - Ψ x₀))) (Ioo (-δ) δ) := hcB _ hηB
    have h₀ : ContinuousOn (fun s => A s (Ψ x₀)) (Ioo (-δ) δ) := hcB _ hp₀B
    refine ContinuousOn.congr (h₀.add ((hq.sub h₀).const_smul η⁻¹)) (fun s _ => ?_)
    exact affineIsometry_eq_of_ne (A s) p (Ψ x₀) hη
  · -- the chart formula
    intro p hp t ht
    exact ⟨hmaps p hp _ (hδε t ht), hAB t (hδε t ht) p hp⟩

end FlatIsoOrbit

open FlatIsoOrbit

/-- **(β1a-1c) over (β1a-1a) and (β1a-1b).** Orbits of a jointly continuous isometric
`ℝ²`-action on a flat manifold are differentiable at `t = 0`. -/
theorem flatIsometricActionOrbitDifferentiable_of_flatChart_mazurUlam
    (hD : FlatChartDistanceStatement.{u}) (hM : LocalMazurUlamStatement) :
    FlatIsometricActionOrbitDifferentiableStatement.{u} := by
  intro d _ M _ _ _ _ g hflat Φ hΦ h0 hadd hiso x v
  obtain ⟨Ψ, B, A, δ, hx, -, hxB, -, hδ, hA0, hAmul, hAc, hAB⟩ :=
    exists_flatChart_affineFamily hD hM g hflat Φ hΦ h0 hadd hiso x v
  obtain ⟨D, b, hDb⟩ := flatIsoOrbit_affineFamily_hasDerivAt A hδ hA0 hAmul hAc
  have hev : (fun t : ℝ => Φ (x, t • v)) =ᶠ[𝓝 0] (Ψ.symm ∘ fun t => A t (Ψ x)) := by
    filter_upwards [eventually_abs_lt' hδ] with t ht
    obtain ⟨hsrc, heq⟩ := hAB (Ψ x) hxB t ht
    rw [pd_left Ψ hx] at hsrc heq
    rw [Function.comp_apply, heq, pd_left Ψ hsrc]
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (fun t => A t (Ψ x)) 0 :=
    (hDb (Ψ x)).differentiableAt.mdifferentiableAt
  have hs : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) Ψ.symm (A 0 (Ψ x)) := by
    rw [hA0]
    exact Ψ.symm.mdifferentiableAt (by simp) (pd_map_source Ψ hx)
  exact (MDifferentiableAt.comp (f := fun t => A t (Ψ x)) 0 hs hγ).congr_of_eventuallyEq hev

/-- **(β1a-1d) over (β1a-1a) and (β1a-1b).** The orbit velocity of a jointly continuous
isometric `ℝ²`-action on a flat manifold is a smooth section of the tangent bundle. -/
theorem flatIsometricActionVelocitySmooth_of_flatChart_mazurUlam
    (hD : FlatChartDistanceStatement.{u}) (hM : LocalMazurUlamStatement) :
    FlatIsometricActionVelocitySmoothStatement.{u} := by
  intro d _ M _ _ _ _ g hflat Φ hΦ h0 hadd hiso v
  refine fun x₀ => ?_
  obtain ⟨Ψ, B, A, δ, hx, hBo, hxB, -, hδ, hA0, hAmul, hAc, hAB⟩ :=
    exists_flatChart_affineFamily hD hM g hflat Φ hΦ h0 hadd hiso x₀ v
  obtain ⟨D, b, hDb⟩ := flatIsoOrbit_affineFamily_hasDerivAt A hδ hA0 hAmul hAc
  let W : (p : EuclideanSpace ℝ (Fin d)) → TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) p :=
    fun p => D p + b
  have hinv := fun y (hy : y ∈ Ψ.source) => pd_mfderiv_inverse Ψ (by simp) hy
  -- the velocity in the chart
  have hvel : ∀ y ∈ Ψ.source, Ψ y ∈ B →
      flatIsometricActionVelocity Φ v y =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) Ψ.symm (Ψ y) (W (Ψ y)) := by
    intro y hy hyB
    have hev : (fun t : ℝ => Φ (y, t • v)) =ᶠ[𝓝 0] (Ψ.symm ∘ fun t => A t (Ψ y)) := by
      filter_upwards [eventually_abs_lt' hδ] with t ht
      obtain ⟨hsrc, heq⟩ := hAB (Ψ y) hyB t ht
      rw [pd_left Ψ hy] at hsrc heq
      rw [Function.comp_apply, heq, pd_left Ψ hsrc]
    have hγ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (fun t => A t (Ψ y)) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (W (Ψ y))) :=
      (hDb (Ψ y)).hasFDerivAt.hasMFDerivAt
    have hs : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) Ψ.symm (A 0 (Ψ y))
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) Ψ.symm (Ψ y)) := by
      rw [hA0]
      exact (Ψ.symm.mdifferentiableAt (by simp) (pd_map_source Ψ hy)).hasMFDerivAt
    have hcomp := (HasMFDerivAt.comp (f := fun t => A t (Ψ y)) 0 hs hγ).congr_of_eventuallyEq_abuse
      hev
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 d) (fun t : ℝ => Φ (y, t • v)) 0 1 = _
    rw [hcomp.mfderiv]
    exact congrArg (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 d) Ψ.symm (Ψ y))
      (one_smul ℝ (W (Ψ y)))
  -- smoothness of the pulled-back field
  have hW : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin d))).tangent ∞
      (fun p => (⟨p, W p⟩ : TangentBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d)))) (Ψ x₀) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.2 (D.contDiff.add contDiff_const).contDiffAt
  have hΨs : ContMDiffAt (𝓡 d) 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ Ψ x₀ :=
    Ψ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds hx)
  have hpull := ContMDiffAt.mpullback_vectorField_preimage hW hΨs (hinv x₀ hx).1 (by simp)
  refine hpull.congr_of_eventuallyEq ?_
  have hnb : Ψ.source ∩ Ψ ⁻¹' B ∈ 𝓝 x₀ :=
    ((pd_continuousOn Ψ).isOpen_inter_preimage Ψ.open_source hBo).mem_nhds ⟨hx, hxB⟩
  filter_upwards [hnb] with y hy
  have h := hvel y hy.1 hy.2
  rw [← (hinv y hy.1).2] at h
  exact congrArg (Bundle.TotalSpace.mk y) h

end RicciFlow.Bamler.Structure
