/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.ParametricInverse
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Persistence of nondegenerate critical points

The differential and Hessian below are the actual first and second derivatives
of a scalar function. Nondegeneracy in a Banach space means that the Hessian
is a continuous linear equivalence to the continuous dual. It does not assert
that the critical point is a maximum or minimum.
-/

noncomputable section
open Set Metric Filter Topology
open scoped NNReal ContDiff

namespace CriticalPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem normalized_differential_hasFDerivAt
    (f : E → ℝ) (A : E ≃L[ℝ] (E →L[ℝ] ℝ)) {x : E}
    (hf : ContDiffAt ℝ 2 f x) :
    HasFDerivAt (fun z => A.symm (fderiv ℝ f z))
      (A.symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x)) x := by
  exact A.symm.hasFDerivAt.comp x
    ((hf.fderiv_right (show (1 : ℕ∞ω) + 1 ≤ 2 by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt

variable [CompleteSpace E]

/-- A controlled actual scalar Hessian and small differential residual produce a
unique critical point in the controlled ball, together with a location estimate.
Every actual Hessian on that ball remains invertible. -/
theorem exists_unique_of_hessian_bounds
    (f : E → ℝ) (A : E ≃L[ℝ] (E →L[ℝ] ℝ)) (a : E) {r : ℝ} (hr : 0 < r)
    (θ : ℝ≥0) (hθ : θ < 1)
    (hf : ∀ x ∈ closedBall a r, ContDiffAt ℝ 2 f x)
    (hH : ∀ x ∈ closedBall a r,
      ‖ContinuousLinearMap.id ℝ E -
        A.symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ f) x)‖ ≤ θ)
    (ha : ‖A.symm (fderiv ℝ f a)‖ < (1 - θ) * r) :
    ∃ z ∈ closedBall a r, fderiv ℝ f z = 0 ∧
      (∀ x ∈ closedBall a r, fderiv ℝ f x = 0 → x = z) ∧
      (∀ x ∈ closedBall a r, ‖z - x‖ ≤ ‖A.symm (fderiv ℝ f x)‖ / (1 - θ)) ∧
      (∀ x ∈ closedBall a r, (fderiv ℝ (fderiv ℝ f) x).IsInvertible) := by
  let G : E → E := fun x => A.symm (fderiv ℝ f x)
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.refl ℝ E
  have hd (x : E) (hx : x ∈ closedBall a r) :=
    normalized_differential_hasFDerivAt f A (hf x hx)
  have hbound (x : E) (hx : x ∈ closedBall a r) :
      ‖ContinuousLinearMap.id ℝ E - L.symm.toContinuousLinearMap.comp (fderiv ℝ G x)‖ ≤ θ := by
    change ‖ContinuousLinearMap.id ℝ E -
      fderiv ℝ (fun z => A.symm (fderiv ℝ f z)) x‖ ≤ θ
    rw [(hd x hx).fderiv]
    exact hH x hx
  have hres : ‖L.symm (G a - 0)‖ < (1 - θ) * r := by
    simpa only [L, G, sub_zero, ContinuousLinearEquiv.refl_symm,
      ContinuousLinearEquiv.refl_apply] using ha
  obtain ⟨hz, hzero, hlocation⟩ := QuantitativeInverse.inverse_spec G L a hr θ hθ
    (fun x hx => (hd x hx).differentiableAt) hbound 0 hres
  let z := QuantitativeInverse.inverse G a r 0
  have hzcrit : fderiv ℝ f z = 0 := A.symm.injective (by simpa [G, z] using hzero)
  refine ⟨z, hz, hzcrit, ?_, ?_, ?_⟩
  · intro x hx hcrit
    exact (QuantitativeInverse.inverse_unique G L a hr θ hθ
      (fun x hx => (hd x hx).differentiableAt) hbound hres hx
      (by simp [G, hcrit])).symm
  · intro x hx
    simpa only [L, G, sub_zero, ContinuousLinearEquiv.refl_symm,
      ContinuousLinearEquiv.refl_apply] using hlocation x hx
  · intro x hx
    have hi := (QuantitativeInverse.inverse_derivative_bound L (fderiv ℝ G x)
      θ hθ (hbound x hx)).1
    rw [(hd x hx).fderiv] at hi
    exact ContinuousLinearMap.isInvertible_equiv_comp.mp hi

variable {P : Type*} [TopologicalSpace P]

/-- A scalar family that is spatially `C²`, with jointly continuous actual
differentials and Hessians, has one continuous local branch through a strongly
nondegenerate critical point. The parameter space is only topological.

The same neighborhood controls uniqueness, the location residual, and
nondegeneracy of every Hessian in a larger closed ball. -/
theorem exists_continuous_family
    (f : P → E → ℝ) {Ω : Set E} (hΩ : IsOpen Ω) {a : E} (ha : a ∈ Ω) (p₀ : P)
    (hf : ∀ p, ContDiffOn ℝ 2 (f p) Ω)
    (hdf : ContinuousOn (fun q : P × E => fderiv ℝ (f q.1) q.2) (univ ×ˢ Ω))
    (hH : ContinuousOn (fun q : P × E => fderiv ℝ (fderiv ℝ (f q.1)) q.2)
      (univ ×ˢ Ω))
    (hcrit : fderiv ℝ (f p₀) a = 0)
    (A : E ≃L[ℝ] (E →L[ℝ] ℝ))
    (hA : fderiv ℝ (fderiv ℝ (f p₀)) a = A.toContinuousLinearMap) :
    ∃ r > 0, ∃ U : Set P, IsOpen U ∧ p₀ ∈ U ∧ closedBall a (2 * r) ⊆ Ω ∧
      ∃ c : P → E, ContinuousOn c U ∧ c p₀ = a ∧
        (∀ p ∈ U, c p ∈ ball a (r / 2) ∧ fderiv ℝ (f p) (c p) = 0) ∧
        (∀ p ∈ U, ∀ x ∈ closedBall a r, fderiv ℝ (f p) x = 0 → x = c p) ∧
        (∀ p ∈ U, ∀ x ∈ closedBall a (2 * r),
          (fderiv ℝ (fderiv ℝ (f p)) x).IsInvertible) ∧
        (∀ p ∈ U, ∀ x ∈ closedBall a r,
          ‖c p - x‖ ≤ 2 * ‖A.symm (fderiv ℝ (f p) x)‖) := by
  let G : P → E → E := fun p x => A.symm (fderiv ℝ (f p) x)
  let L : E ≃L[ℝ] E := ContinuousLinearEquiv.refl ℝ E
  have hd (p : P) (x : E) (hx : x ∈ Ω) :=
    normalized_differential_hasFDerivAt (f p) A
      ((hf p).contDiffAt (hΩ.mem_nhds hx))
  have hGc : ContinuousOn (Function.uncurry G) (univ ×ˢ Ω) :=
    A.symm.continuous.comp_continuousOn hdf
  have hDGc : ContinuousOn (fun q : P × E => fderiv ℝ (G q.1) q.2)
      (univ ×ˢ Ω) := by
    have hcomp : ContinuousOn (fun q : P × E =>
        A.symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ (f q.1)) q.2))
        (univ ×ˢ Ω) := continuousOn_const.clm_comp hH
    exact hcomp.congr (fun q hq => (hd q.1 q.2 hq.2).fderiv)
  have hGa : fderiv ℝ (G p₀) a = L.toContinuousLinearMap := by
    rw [(hd p₀ a ha).fderiv, hA]
    ext x
    exact A.symm_apply_apply x
  have hGzero : G p₀ a = 0 := by simp [G, hcrit]
  obtain ⟨r, hr, U, hU, hp₀, hball, _, htarget, hcenter, hbound,
    H, hHc, hspec, _, _, hinv⟩ := ParametricInverse.exists_common_inverse G hΩ ha p₀
      (fun p x hx => (hd p x hx).differentiableAt) hGc hDGc L hGa
  have hzero : (0 : E) ∈ ParametricInverse.target L (G p₀ a) r := by
    simpa only [hGzero] using htarget
  let c : P → E := fun p => H p 0
  have hc (p : P) (hp : p ∈ U) :
      c p ∈ ball a (r / 2) ∧ fderiv ℝ (f p) (c p) = 0 := by
    refine ⟨(hspec p hp 0 hzero).1, ?_⟩
    apply A.symm.injective
    simpa only [map_zero] using (hspec p hp 0 hzero).2.1
  have huniq (p : P) (hp : p ∈ U) (x : E) (hx : x ∈ closedBall a r)
      (hcritx : fderiv ℝ (f p) x = 0) : x = c p :=
    ((hspec p hp 0 hzero).2.2 x hx (by simp [G, hcritx])).symm
  have hsub : closedBall a r ⊆ closedBall a (2 * r) :=
    closedBall_subset_closedBall (by linarith)
  have hHb (p : P) (hp : p ∈ U) (x : E) (hx : x ∈ closedBall a (2 * r)) :
      ‖ContinuousLinearMap.id ℝ E -
        A.symm.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ (f p)) x)‖ ≤
          (1 / 2 : ℝ≥0) := by
    have h := hbound p hp x hx
    change ‖ContinuousLinearMap.id ℝ E - fderiv ℝ (G p) x‖ ≤ (1 / 2 : ℝ) at h
    rw [(hd p x (hball hx)).fderiv] at h
    exact h
  refine ⟨r, hr, U, hU, hp₀, hball, c, ?_, ?_, hc, huniq, ?_, ?_⟩
  · exact hHc.comp (continuousOn_id.prodMk continuousOn_const)
      (fun p hp => ⟨hp, hzero⟩)
  · exact (huniq p₀ hp₀ a (mem_closedBall_self hr.le) hcrit).symm
  · intro p hp x hx
    have h := (hinv p hp x hx).1
    rw [(hd p x (hball hx)).fderiv] at h
    exact ContinuousLinearMap.isInvertible_equiv_comp.mp h
  · intro p hp x hx
    have hres : ‖A.symm (fderiv ℝ (f p) a)‖ < (1 - ((1 / 2 : ℝ≥0) : ℝ)) * r := by
      have h := hcenter p hp
      simp only [L, ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply,
        hGzero, sub_zero, G] at h
      norm_num at h ⊢
      linarith
    obtain ⟨z, hz, hzcrit, _, hloc, _⟩ := exists_unique_of_hessian_bounds (f p) A a hr
      (1 / 2) (by norm_num)
      (fun y hy => (hf p).contDiffAt (hΩ.mem_nhds (hball (hsub hy))))
      (fun y hy => hHb p hp y (hsub hy)) hres
    have he : z = c p := huniq p hp z hz hzcrit
    have h := hloc x hx
    rw [he] at h
    norm_num at h ⊢
    linarith

section SmoothParameters

variable {Q F : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [CompleteSpace E] in
private theorem spatial_fderiv_eq
    (f : Q → E → F) {p : Q} {x : E}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (p, x)) :
    fderiv ℝ (f p) x = (fderiv ℝ (Function.uncurry f) (p, x)).comp
      (ContinuousLinearMap.inr ℝ Q E) := by
  have h := hf.hasFDerivAt.comp x
    ((hasFDerivAt_const p x).prodMk (hasFDerivAt_id x))
  exact h.fderiv

omit [CompleteSpace E] in
private theorem contDiffOn_spatial_fderiv
    (f : Q → E → F) {D : Set (Q × E)} (hD : IsOpen D)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) D) :
    ContDiffOn ℝ ∞ (fun q : Q × E => fderiv ℝ (f q.1) q.2) D := by
  apply ((hf.fderiv_of_isOpen hD (m := ∞) (by simp)).clm_comp
    (contDiffOn_const (c := ContinuousLinearMap.inr ℝ Q E))).congr
  intro q hq
  exact spatial_fderiv_eq f (((hf.contDiffAt (hD.mem_nhds hq)).differentiableAt
    (by simp)))

variable [CompleteSpace Q]

/-- A continuous branch of actual nondegenerate scalar critical points is smooth
whenever the scalar family is jointly smooth in genuine normed parameters.
This applies to the same branch produced by `exists_continuous_family`. -/
theorem contDiffOn_of_critical_family
    (f : Q → E → ℝ) {U : Set Q} {Ω : Set E} (hU : IsOpen U) (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (U ×ˢ Ω))
    {c : Q → E} (hc : ContinuousOn c U) (hcΩ : MapsTo c U Ω)
    (hcrit : ∀ p ∈ U, fderiv ℝ (f p) (c p) = 0)
    (hH : ∀ p ∈ U, (fderiv ℝ (fderiv ℝ (f p)) (c p)).IsInvertible) :
    ContDiffOn ℝ ∞ c U := by
  let G : Q → E → (E →L[ℝ] ℝ) := fun p x => fderiv ℝ (f p) x
  have hGs : ContDiffOn ℝ ∞ (Function.uncurry G) (U ×ˢ Ω) :=
    contDiffOn_spatial_fderiv f (hU.prod hΩ) hf
  intro p hp
  have hpΩ : (p, c p) ∈ U ×ˢ Ω := ⟨hp, hcΩ hp⟩
  have hGa : ContDiffAt ℝ ∞ (Function.uncurry G) (p, c p) :=
    hGs.contDiffAt ((hU.prod hΩ).mem_nhds hpΩ)
  have hpartial := spatial_fderiv_eq G (hGa.differentiableAt (by simp))
  have hGi : ((fderiv ℝ (Function.uncurry G) (p, c p)).comp
      (ContinuousLinearMap.inr ℝ Q E)).IsInvertible := by
    rw [← hpartial]
    exact hH p hp
  let ψ := hGa.implicitFunction (by simp) hGi
  have hψ : ContDiffAt ℝ ∞ ψ p := hGa.contDiffAt_implicitFunction (by simp) hGi
  have heq : c =ᶠ[𝓝 p] ψ := by
    have hgraph : Tendsto (fun q => (q, c q)) (𝓝 p) (𝓝 (p, c p)) :=
      continuousAt_id.prodMk ((hc p hp).continuousAt (hU.mem_nhds hp))
    have he := hgraph.eventually (hGa.eventually_apply_eq_iff_implicitFunction
      (by simp) hGi)
    filter_upwards [he, hU.mem_nhds hp] with q hq hqU
    apply (hq.mp ?_).symm
    change fderiv ℝ (f q) (c q) = fderiv ℝ (f p) (c p)
    rw [hcrit q hqU, hcrit p hp]
  exact (hψ.congr_of_eventuallyEq heq).contDiffWithinAt

/-- Jointly smooth scalar families have a smooth local critical-point branch,
with the same uniqueness, Hessian nondegeneracy and location bounds as the
topological-parameter theorem. -/
theorem exists_smooth_family
    (f : Q → E → ℝ) {Ω : Set E} (hΩ : IsOpen Ω) {a : E} (ha : a ∈ Ω) (p₀ : Q)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (univ ×ˢ Ω))
    (hcrit : fderiv ℝ (f p₀) a = 0)
    (A : E ≃L[ℝ] (E →L[ℝ] ℝ))
    (hA : fderiv ℝ (fderiv ℝ (f p₀)) a = A.toContinuousLinearMap) :
    ∃ r > 0, ∃ U : Set Q, IsOpen U ∧ p₀ ∈ U ∧ closedBall a (2 * r) ⊆ Ω ∧
      ∃ c : Q → E, ContDiffOn ℝ ∞ c U ∧ c p₀ = a ∧
        (∀ p ∈ U, c p ∈ ball a (r / 2) ∧ fderiv ℝ (f p) (c p) = 0) ∧
        (∀ p ∈ U, ∀ x ∈ closedBall a r, fderiv ℝ (f p) x = 0 → x = c p) ∧
        (∀ p ∈ U, ∀ x ∈ closedBall a (2 * r),
          (fderiv ℝ (fderiv ℝ (f p)) x).IsInvertible) ∧
        (∀ p ∈ U, ∀ x ∈ closedBall a r,
          ‖c p - x‖ ≤ 2 * ‖A.symm (fderiv ℝ (f p) x)‖) := by
  have hdf := contDiffOn_spatial_fderiv f (isOpen_univ.prod hΩ) hf
  have hH := contDiffOn_spatial_fderiv (fun p => fderiv ℝ (f p))
    (isOpen_univ.prod hΩ) hdf
  have hs (p : Q) : ContDiffOn ℝ 2 (f p) Ω := by
    have h := hf.comp (contDiffOn_const.prodMk contDiffOn_id)
      (fun x hx => ⟨mem_univ p, hx⟩)
    exact h.of_le (by simp)
  obtain ⟨r, hr, U, hU, hp₀, hball, c, hc, hca, hcritc, huniq, hinv, hloc⟩ :=
    exists_continuous_family f hΩ ha p₀ hs hdf.continuousOn hH.continuousOn hcrit A hA
  have hsmall (p : Q) (hp : p ∈ U) : c p ∈ closedBall a (2 * r) :=
    (closedBall_subset_closedBall (by linarith : r / 2 ≤ 2 * r))
      (ball_subset_closedBall (hcritc p hp).1)
  refine ⟨r, hr, U, hU, hp₀, hball, c, ?_, hca, hcritc, huniq, hinv, hloc⟩
  exact contDiffOn_of_critical_family f hU hΩ
    (hf.mono (prod_mono (subset_univ U) Subset.rfl)) hc
    (fun p hp => hball (hsmall p hp)) (fun p hp => (hcritc p hp).2)
    (fun p hp => hinv p hp (c p) (hsmall p hp))

end SmoothParameters

end CriticalPoint
