import Continuation.SignatureJacobiEquation.All
/-! Consumers retain the original equation, curvature sign, time domain and degenerate cases. -/
noncomputable section
open Bundle Filter Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open Exponential VolumeComparison CovariantDerivativeAlong
open scoped Manifold ContDiff Topology
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

example (g : SmoothRiemannianMetric I M) (p : M) (x w : E) {t : ℝ}
    (ht : (show TangentSpace I p from t • x) ∈ expDomain g p) :
    covDerivAlong g (radialCurve g p x)
      (fun s => covDerivAlong g (radialCurve g p x) (radialJacobiField g p x w) s) t =
      -riemannOp (LeviCivita g) (radialCurve g p x t) (radialJacobiField g p x w t)
        (Variation.curveVelocity (radialCurve g p x) t)
        (Variation.curveVelocity (radialCurve g p x) t) :=
  eq_neg_iff_add_eq_zero.mpr (isJacobiAt_radialJacobiField g p x w ht)

example (g : SmoothRiemannianMetric I M) (p : M) (x w : E) :
    covDerivAlong g (radialCurve g p x)
      (fun s => covDerivAlong g (radialCurve g p x) (radialJacobiField g p x w) s) 0 = 0 := by
  have h : Variation.IsJacobiAt g (radialCurve g p x) (radialJacobiField g p x w) 0 :=
    mem_of_mem_nhds (radialJacobiField_eventually_isJacobiAt g p x w)
  let y := radialCurve g p x 0
  let v : TangentSpace I y := Variation.curveVelocity (radialCurve g p x) 0
  have hr : riemannOp (LeviCivita g) y (0 : TangentSpace I y) v v = 0 := by
    rw [map_zero]
    rfl
  have hc := congrArg (fun z : TangentSpace I y => riemannOp (LeviCivita g) y z v v)
    (radialJacobiField_zero g p x w)
  change _ + riemannOp (LeviCivita g) y (radialJacobiField g p x w 0) v v = 0 at h
  rw [hc.trans hr, add_zero] at h
  exact h

example (g : SmoothRiemannianMetric I M) (p : M) (x w : E) (hw : w ≠ 0) :
    (∀ᶠ t in 𝓝 (0 : ℝ), Variation.IsJacobiAt g (radialCurve g p x)
      (radialJacobiField g p x w) t) ∧
      (covDerivAlong g (radialCurve g p x) (radialJacobiField g p x w) 0 : E) ≠ 0 := by
  refine ⟨radialJacobiField_eventually_isJacobiAt g p x w, ?_⟩
  have h := covDerivAlong_radialJacobiField_zero g p x w
  exact fun hz => hw (h.symm.trans hz)

example (g : SmoothRiemannianMetric I M) (p : M) (x w : E)
    (hx : (show TangentSpace I p from -x) ∈ expDomain g p) :
    Variation.IsJacobiAt g (radialCurve g p x) (radialJacobiField g p x w) (-1) := by
  apply isJacobiAt_radialJacobiField g p x w
  simpa only [neg_one_smul] using hx

example (g : SmoothRiemannianMetric I M) {f : ℝ × ℝ → M} {u t : ℝ}
    (hf : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ f (u, t))
    (hacc : ∀ᶠ s in 𝓝 u, covDerivAlong g (fun r => f (s, r))
      (Variation.curveVelocity (fun r => f (s, r))) t = 0) :
    Variation.IsJacobiAt g (fun r => f (u, r))
      (fun r => Variation.curveVelocity (fun s => f (s, r)) u) t :=
  Variation.isJacobiAt_variationField_of_eventually_covDerivAlong_velocity_eq_zero
    g (f := f) (p := (u, t)) hf hacc

example (g : SmoothRiemannianMetric I M) {γ η : ℝ → M}
    {J : ∀ t, TangentSpace I (γ t)} {K : ∀ t, TangentSpace I (η t)} {t : ℝ}
    (h : Variation.IsJacobiAt g γ J t)
    (hgerm : (fun s => (⟨γ s, J s⟩ : TangentBundle I M)) =ᶠ[𝓝 t]
      (fun s => (⟨η s, K s⟩ : TangentBundle I M))) : Variation.IsJacobiAt g η K t :=
  h.congr_of_eventuallyEq hgerm
end

example (g : SmoothRiemannianMetric 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ))
    (p x w : Fin 0 → ℝ) :
    Variation.IsJacobiAlong g (radialCurve g p x) (radialJacobiField g p x w) := by
  intro t
  apply isJacobiAt_radialJacobiField g p x w
  have hz : t • x = (0 : Fin 0 → ℝ) := Subsingleton.elim _ _
  simpa only [hz] using! zero_mem_expDomain g p
