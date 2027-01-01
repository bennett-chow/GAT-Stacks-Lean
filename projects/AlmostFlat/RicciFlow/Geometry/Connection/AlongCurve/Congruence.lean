/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.ParallelTransport.VectorBundle

/-! # Covariant derivatives along curves that agree on an interval

Smooth extensions of a lifted path need only project to the prescribed path on
the closed interval. These congruence lemmas retain that distinction, including
the one-sided derivatives at the endpoints.
-/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- Covariant differentiation within a set depends only on the base curve and
field on that set, together with their values at the evaluation point. -/
theorem derivAlongWithin_congr_curve
    (cov : CovariantDerivative I E (TangentSpace I))
    {γ δ : ℝ → M} {Z : ∀ s, TangentSpace I (γ s)}
    {W : ∀ s, TangentSpace I (δ s)} {J : Set ℝ} {t : ℝ}
    (hγ : EqOn γ δ J) (hZ : ∀ s ∈ J, (show E from Z s) = W s)
    (hγt : γ t = δ t) (hZt : (show E from Z t) = W t) :
    tangentSpaceCast I (γ t) (δ t) (cov.derivAlongWithin γ Z J t) =
      cov.derivAlongWithin δ W J t := by
  let e := trivializationAt E (TangentSpace I) (δ t)
  have hz : (fun s => e.continuousLinearMapAt ℝ (γ s) (Z s)) =ᶠ[𝓝[J] t]
      (fun s => e.continuousLinearMapAt ℝ (δ s) (W s)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    change e.continuousLinearMapAt ℝ (γ s) (show E from Z s) =
      e.continuousLinearMapAt ℝ (δ s) (show E from W s)
    rw [hγ hs, hZ s hs]
  have hzt : e.continuousLinearMapAt ℝ (γ t) (Z t) =
      e.continuousLinearMapAt ℝ (δ t) (W t) := by
    change e.continuousLinearMapAt ℝ (γ t) (show E from Z t) =
      e.continuousLinearMapAt ℝ (δ t) (show E from W t)
    rw [hγt, hZt]
  have hd : (show ℝ →L[ℝ] E from mfderivWithin 𝓘(ℝ, ℝ) I γ J t) =
      mfderivWithin 𝓘(ℝ, ℝ) I δ J t :=
    mfderivWithin_congr hγ hγt
  change (show E from cov.derivAlongWithin γ Z J t) =
    cov.derivAlongWithin δ W J t
  dsimp only [derivAlongWithin]
  simp only [hγt]
  change (e.symmL ℝ (γ t) : E →L[ℝ] E)
      (derivWithin (fun s => e.continuousLinearMapAt ℝ (γ s) (Z s)) J t +
        (cov.connectionForm e (γ t) : E →L[ℝ] E →L[ℝ] E)
          ((show ℝ →L[ℝ] E from mfderivWithin 𝓘(ℝ, ℝ) I γ J t) 1)
          ((e.continuousLinearMapAt ℝ (γ t) : E →L[ℝ] E) (show E from Z t))) =
    (e.symmL ℝ (δ t) : E →L[ℝ] E)
      (derivWithin (fun s => e.continuousLinearMapAt ℝ (δ s) (W s)) J t +
        (cov.connectionForm e (δ t) : E →L[ℝ] E →L[ℝ] E)
          ((show ℝ →L[ℝ] E from mfderivWithin 𝓘(ℝ, ℝ) I δ J t) 1)
          ((e.continuousLinearMapAt ℝ (δ t) : E →L[ℝ] E) (show E from W t)))
  rw [hz.derivWithin_eq hzt, hd, hγt, hZt]

/-- Parallel uniqueness remains valid when the two globally defined curves
agree only on the interval under consideration. -/
theorem parallel_section_eq_on_interval_of_eqOn_curve
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I))
    (hcov : ContMDiffCovariantDerivative cov ∞)
    {γ δ : ℝ → M} {Z : ∀ s, TangentSpace I (γ s)}
    {W : ∀ s, TangentSpace I (δ s)} {J : Set ℝ} {t₀ : ℝ}
    (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J) (heq : EqOn γ δ J)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ J)
    (hZ : MDifferentiableOn 𝓘(ℝ, ℝ) I.tangent
      (fun t => (⟨γ t, Z t⟩ : TangentBundle I M)) J)
    (hW : MDifferentiableOn 𝓘(ℝ, ℝ) I.tangent
      (fun t => (⟨δ t, W t⟩ : TangentBundle I M)) J)
    (hZp : ∀ t ∈ J, cov.derivAlongWithin γ Z J t = 0)
    (hWp : ∀ t ∈ J, cov.derivAlongWithin δ W J t = 0)
    (hinit : (show E from Z t₀) = W t₀) :
    ∀ t ∈ J, tangentSpaceCast I (γ t) (δ t) (Z t) = W t := by
  let W' : ∀ s, TangentSpace I (γ s) := fun s => (show E from W s)
  have hpair (t : ℝ) (ht : t ∈ J) :
      (⟨γ t, W' t⟩ : TangentBundle I M) = ⟨δ t, W t⟩ := by
    change (⟨γ t, (show E from W t)⟩ : TangentBundle I M) = ⟨δ t, W t⟩
    rw [heq ht]
  have hW' : MDifferentiableOn 𝓘(ℝ, ℝ) I.tangent
      (fun t => (⟨γ t, W' t⟩ : TangentBundle I M)) J :=
    hW.congr hpair
  have hWp' (t : ℝ) (ht : t ∈ J) : cov.derivAlongWithin γ W' J t = 0 := by
    have hh := cov.derivAlongWithin_congr_curve heq
      (Z := W') (W := W) (fun _ _ => rfl) (heq ht) rfl
    exact hh.trans (hWp t ht)
  intro t ht
  exact cov.parallel_section_eq_on_interval hcov (γ := γ) (Z := Z) (W := W')
    hJ ht₀ hγ hZ hW' hZp hWp' hinit t ht

end CovariantDerivative
