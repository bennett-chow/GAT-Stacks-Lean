/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.LimitComparison
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Cylinder.StationaryCompactness

/-! # Extraction and normalization of sequences of outer-dominant annuli -/

noncomputable section
open Manifold Filter Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open BryantBlueprint
namespace BryantLaw
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M] [T3Space M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2

/-- To prove an implication at every sufficiently large real radius, it suffices
to prove its conclusion somewhere along each escaping sequence satisfying the hypothesis. -/
theorem eventually_imp_of_escaping_sequences (a : ℝ) (P Q : ℝ → Prop)
    (h : ∀ s : ℕ → ℝ, Tendsto s atTop atTop → (∀ i, a ≤ s i) → (∀ i, P (s i)) → ∃ i, Q (s i)) :
    ∀ᶠ r : ℝ in atTop, P r → Q r := by
  by_contra he
  have hf : ∃ᶠ r in atTop, ¬(P r → Q r) := not_eventually.mp he
  choose s hs hbad using fun i : ℕ => frequently_atTop.mp hf (max (i : ℝ) a)
  have hlim : Tendsto s atTop atTop := tendsto_atTop_mono
    (fun i => (le_max_left (i : ℝ) a).trans (hs i)) tendsto_natCast_atTop_atTop
  have hp (i : ℕ) : P (s i) ∧ ¬Q (s i) := by simpa only [Classical.not_imp] using hbad i
  obtain ⟨i,hi⟩ := h s hlim (fun i => (le_max_right _ _).trans (hs i)) (fun i => (hp i).1)
  exact (hp i).2 hi

/-- The spatial domain of a time slice is precisely the punctured polar chart throughout
the interior time interval. -/
theorem smooth_punctured_of_interior {U : ℝ → Cart → CartesianBilinear}
    (h : ∀ t, ContDiffOn ℝ ∞ (U t) {x | (t,x) ∈ polarSpacetime}) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ContDiffOn ℝ ∞ (U t) (puncturedBlowdown : Set Cart) :=
  (h t).mono fun _ hx => ⟨ht,hx⟩

/-- Correcting a symmetric tensor by a Ricci multiple preserves its symmetry at every point. -/
theorem correctedStrain_symmetric (g : SmoothRiemannianMetric I₄ M) (H : Two) (c : ℝ)
    (h : ∀ x u v, H x (vec2 (I := I₄) u v) = H x (vec2 (I := I₄) v u)) :
    ∀ x u v, correctedStrain g H c x (vec2 (I := I₄) u v) =
      correctedStrain g H c x (vec2 (I := I₄) v u) := by
  intro x u v
  change H x _ - c * metricRicciAt g x (vec2 (I := I₄) u v) =
    H x _ - c * metricRicciAt g x (vec2 (I := I₄) v u)
  rw [h x u v,metricRicciAt_apply_eq_ricciTensor,metricRicciAt_apply_eq_ricciTensor,
    ricciTensor_symm]

/-- The elementary and compactness portions of the two-level argument, with
the limit geometry supplied at its natural interface on the actual cylinder. -/
theorem level_improvement_on_convergent_subsequence (C : NormalEndChart g f) (H : Two)
    (hrd : C.UniformRoundLimit) (hscalar : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x))
      (comap (norm : Cart → ℝ) atTop) (𝓝 (3 / 2 : ℝ)))
    (n : ℕ) {a : ℝ} (ha : C.start < a)
    (hmax : ∀ s ≥ a, ∀ c : ℝ, ∀ r ∈ Icc a s,
      r ^ n * ‖onLevel C H r - c • onLevel C (metricRicci g) r‖ ≤
        max (a ^ n * ‖onLevel C H a - c • onLevel C (metricRicci g) a‖)
          (s ^ n * ‖onLevel C H s - c • onLevel C (metricRicci g) s‖))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hRa : ∀ i, a ≤ R i)
    (hout : ∀ i, let c := bestCoefficient (onLevel C H (R i)) (onLevel C (metricRicci g) (R i))
      a ^ n * ‖onLevel C H a - c • onLevel C (metricRicci g) a‖ <
        R i ^ n * modeError (onLevel C H (R i)) (onLevel C (metricRicci g) (R i)))
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1 / 2) (U : ℝ → Cart → CartesianBilinear)
    (hs : ∀ t, ContDiffOn ℝ ∞ (U t) {x | (t,x) ∈ polarSpacetime})
    (hv : ∀ p ∈ polarSpacetime, Tendsto (fun q : ℕ × (ℝ × Cart) =>
      let r := R q.1
      let c := bestCoefficient (onLevel C H r) (onLevel C (metricRicci g) r)
      let d := modeError (onLevel C H r) (onLevel C (metricRicci g) r)
      normalMovingForm C r (r*d)⁻¹ q.2.1 (correctedStrain g H c) q.2.2)
      (atTop ×ˢ 𝓝 p) (𝓝 (U p.1 p.2)))
    (hric : ∀ θ : RoundLink, Tendsto (fun q : ℕ × RoundLink =>
      normalMovingForm C (R q.1) 1 (1-τ) (metricRicci g) q.2) (atTop ×ˢ 𝓝 θ)
      (𝓝 (polarCylinderRicciForm (1-τ) (by linarith) (logPolarCylinderDiffeomorph (θ,0)))))
    (hsol : SolvesShrinkingCylinderLichnerowicz
      (fun t => fromPuncturedTensor (puncturedTensorAt U t)) (1/2) (1-τ))
    (hcont : tensor0SFamilyContinuousOnSet (I := ModelWithCorners.prod (𝓡 3) 𝓘(ℝ)) 2
      (Icc (1/2) (1-τ)) (fun t x => fromPuncturedTensor (puncturedTensorAt U t) x))
    (hax : ∀ t ∈ Icc (1/2) (1-τ), AxiallyInvariant (fromPuncturedTensor (puncturedTensorAt U t))) :
    ∀ᶠ i in atTop, modeError (onLevel C H (τ*R i)) (onLevel C (metricRicci g) (τ*R i)) ≤
      (roundEstimateConstant * (2 : ℝ)^n * τ ^ (-1/4 : ℝ) + 1) *
        modeError (onLevel C H (R i)) (onLevel C (metricRicci g) (R i)) := by
  let c i := bestCoefficient (onLevel C H (R i)) (onLevel C (metricRicci g) (R i))
  let d i := modeError (onLevel C H (R i)) (onLevel C (metricRicci g) (R i))
  have hd i : 0 < d i := (outer_dominant_point_bound C H n ha (hRa i) (hmax _ (hRa i)) (hout i)).1
  have hm (t : ℝ) (ht : t ∈ Ioo 0 1) (θ : RoundLink) :=
    (hv (t,(θ : Cart))
      ⟨ht,norm_ne_zero_iff.mp ((norm_eq_of_mem_sphere θ).trans_ne one_ne_zero)⟩).comp
      (tendsto_unit_slice_map t θ)
  have ht : 1-τ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith,by linarith⟩
  apply level_comparison_of_product_solution C H hrd hscalar hR hd hτ hτ' U
    (smooth_punctured_of_interior hs ht) (c := c) (hm _ ht) hric n hsol hcont hax
  exact limit_half_time_bound C H hrd hscalar n ha hmax hR U
    (smooth_punctured_of_interior hs (by constructor <;> norm_num)) hout
    (fun θ => (hm _ (by constructor <;> norm_num) θ).comp (tendsto_id.prodMk tendsto_const_nhds))

end BryantLaw
