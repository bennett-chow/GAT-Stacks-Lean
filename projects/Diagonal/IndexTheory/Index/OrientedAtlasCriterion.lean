import IndexTheory.Index.SmoothHomologicalOrientation
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Tactic.Linter

/-!
# The oriented-atlas criterion for a locally constant tangent orientation

Let `M` be a `C¹` manifold modelled on a finite-dimensional real space `E`. Give each point a sign
`ε x : Bool` that chooses, in the chart at `x`, either a fixed orientation `ω` of `E` or `-ω`.
Give each point `p` an open neighbourhood `U p` inside the source of the chart at `p`.

Suppose that, for `x ∈ U p`, the chart transition has determinant with the matching sign:
- positive where `ε x = ε p`;
- negative where they differ.

Here the transition is Mathlib's `tangentCoordChange`, the derivative of
`extChartAt p ∘ (extChartAt x).symm` at `x`. Then the field `x ↦ ±ω` is a locally constant tangent
orientation (`SmoothHomologicalOrientation.IsLocallyConstantOrientation`). Conversely, every locally
constant orientation arises this way (`exists_coordChange_sign_of_isLocallyConstantOrientation`).

The localization to `U p` is essential. Requiring the sign condition on the whole (possibly
disconnected) chart source would be strictly stronger than orientability.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.OrientedAtlasCriterion
open Set Topology Bundle
open scoped Manifold
open IndexTheory.Index.SmoothHomologicalOrientation

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]

omit [FiniteDimensional ℝ E] in
/-- The tangent trivialization at `p`, evaluated at `x`, is the coordinate change. -/
theorem trivializationAt_apply_eq_coordChange {p x : M} (hx : x ∈ (chartAt E p).source) (v : E) :
    ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
        (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)) v =
      tangentCoordChange 𝓘(ℝ, E) x p x v := by
  have h1 := congrFun (Trivialization.coe_continuousLinearEquivAt_eq (R := ℝ)
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p)
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)) v
  exact h1.trans (congrArg (fun T : E →L[ℝ] E => T v)
    (TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (𝕜 := ℝ) (I := 𝓘(ℝ, E)) hx))

/-- **Oriented-atlas criterion (local form).** Matching determinant signs of the chart
transitions near every point give a locally constant tangent orientation. -/
theorem isLocallyConstantOrientation_of_coordChange_sign
    (ω : Orientation ℝ E (Fin (Module.finrank ℝ E))) (ε : M → Bool) (U : M → Set M)
    (hUo : ∀ p, IsOpen (U p)) (hUp : ∀ p, p ∈ U p) (hUs : ∀ p, U p ⊆ (chartAt E p).source)
    (hpos : ∀ p x, x ∈ U p → ε x = ε p →
      0 < LinearMap.det ((tangentCoordChange 𝓘(ℝ, E) x p x : E →L[ℝ] E) : E →ₗ[ℝ] E))
    (hneg : ∀ p x, x ∈ U p → ε x ≠ ε p →
      LinearMap.det ((tangentCoordChange 𝓘(ℝ, E) x p x : E →L[ℝ] E) : E →ₗ[ℝ] E) < 0) :
    IsLocallyConstantOrientation (E := E) (M := M)
      (fun x => (if ε x then ω else -ω : Orientation ℝ E (Fin (Module.finrank ℝ E)))) := by
  intro p
  refine ⟨U p, hUs p, hUo p, hUp p, fun x hx => ?_⟩
  have hxs : x ∈ (chartAt E p).source := hUs p hx
  have hcard : Fintype.card (Fin (Module.finrank ℝ E)) = Module.finrank ℝ E := Fintype.card_fin _
  let g : E ≃ₗ[ℝ] E := ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
    (by simpa only [TangentBundle.trivializationAt_baseSet] using hxs)).toLinearEquiv
  let g' : E ≃ₗ[ℝ] E := ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ p
    (by simpa only [TangentBundle.trivializationAt_baseSet] using (mem_chart_source E p))).toLinearEquiv
  have hg' : g' = LinearEquiv.refl ℝ E := by
    apply LinearEquiv.ext
    intro v
    exact (trivializationAt_apply_eq_coordChange (mem_chart_source E p) v).trans
      (tangentCoordChange_self (by rw [extChartAt_source]; exact mem_chart_source E p))
  have hdet : LinearMap.det (g : E →ₗ[ℝ] E) =
      LinearMap.det ((tangentCoordChange 𝓘(ℝ, E) x p x : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
    congr 1
  show Orientation.map (Fin (Module.finrank ℝ E)) g (if ε x then ω else -ω) =
    Orientation.map (Fin (Module.finrank ℝ E)) g' (if ε p then ω else -ω)
  rw [hg', Orientation.map_refl, Equiv.refl_apply]
  by_cases he : ε x = ε p
  · have hp := hpos p x hx he
    rw [← hdet] at hp
    have hm := (Orientation.map_eq_iff_det_pos ω g hcard).mpr hp
    rw [he]
    cases ε p
    · simp only [Bool.false_eq_true, ↓reduceIte, Orientation.map_neg, hm]
    · simp only [↓reduceIte, hm]
  · have hn := hneg p x hx he
    rw [← hdet] at hn
    have hm := (Orientation.map_eq_neg_iff_det_neg ω g hcard).mpr hn
    cases hx' : ε x <;> cases hp' : ε p
    · exact absurd (hx'.trans hp'.symm) he
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Orientation.map_neg, hm]
      exact neg_neg ω
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact hm
    · exact absurd (hx'.trans hp'.symm) he

/-- **Converse.** Every locally constant tangent orientation satisfies the local sign condition,
with `ε x` recording whether `o x` is `ω`. -/
theorem exists_coordChange_sign_of_isLocallyConstantOrientation
    (ω : Orientation ℝ E (Fin (Module.finrank ℝ E)))
    (o : ∀ x : M, Orientation ℝ (TangentSpace 𝓘(ℝ, E) x) (Fin (Module.finrank ℝ E)))
    (ho : IsLocallyConstantOrientation o) :
    ∃ (ε : M → Bool) (U : M → Set M), (∀ p, IsOpen (U p)) ∧ (∀ p, p ∈ U p) ∧
      (∀ p, U p ⊆ (chartAt E p).source) ∧
      (∀ p x, x ∈ U p → ε x = ε p →
        0 < LinearMap.det ((tangentCoordChange 𝓘(ℝ, E) x p x : E →L[ℝ] E) : E →ₗ[ℝ] E)) ∧
      (∀ p x, x ∈ U p → ε x ≠ ε p →
        LinearMap.det ((tangentCoordChange 𝓘(ℝ, E) x p x : E →L[ℝ] E) : E →ₗ[ℝ] E) < 0) := by
  classical
  have hcard : Fintype.card (Fin (Module.finrank ℝ E)) = Module.finrank ℝ E := Fintype.card_fin _
  choose U hUs hUo hUp hmap using ho
  let oE : M → Orientation ℝ E (Fin (Module.finrank ℝ E)) := fun x => o x
  let ε : M → Bool := fun x => decide (oE x = ω)
  have hε : ∀ x, (ε x = true ↔ oE x = ω) := fun x => decide_eq_true_iff
  have hpm : ∀ x, oE x = ω ∨ oE x = -ω := fun x => Orientation.eq_or_eq_neg (oE x) ω hcard
  -- the transported orientation at `x` is the one at `p`, through the coordinate change
  have key : ∀ p x, x ∈ U p → ∃ g : E ≃ₗ[ℝ] E,
      LinearMap.det (g : E →ₗ[ℝ] E) =
        LinearMap.det ((tangentCoordChange 𝓘(ℝ, E) x p x : E →L[ℝ] E) : E →ₗ[ℝ] E) ∧
      Orientation.map (Fin (Module.finrank ℝ E)) g (oE x) = oE p := by
    intro p x hx
    have hxs : x ∈ (chartAt E p).source := hUs p hx
    let g : E ≃ₗ[ℝ] E := ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ x
      (by simpa only [TangentBundle.trivializationAt_baseSet] using hxs)).toLinearEquiv
    let g' : E ≃ₗ[ℝ] E := ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) p).continuousLinearEquivAt ℝ p
      (by simpa only [TangentBundle.trivializationAt_baseSet] using (mem_chart_source E p))).toLinearEquiv
    have hg' : g' = LinearEquiv.refl ℝ E := by
      apply LinearEquiv.ext
      intro v
      exact (trivializationAt_apply_eq_coordChange (mem_chart_source E p) v).trans
        (tangentCoordChange_self (by rw [extChartAt_source]; exact mem_chart_source E p))
    have h' : Orientation.map (Fin (Module.finrank ℝ E)) g (oE x) =
        Orientation.map (Fin (Module.finrank ℝ E)) g' (oE p) := hmap p x hx
    rw [hg', Orientation.map_refl, Equiv.refl_apply] at h'
    refine ⟨g, ?_, h'⟩
    congr 1
  refine ⟨ε, U, hUo, hUp, hUs, fun p x hx he => ?_, fun p x hx he => ?_⟩
  · -- same sign: `oE x = oE p`
    have hsame : oE x = oE p := by
      rcases hpm x with hx' | hx' <;> rcases hpm p with hp' | hp'
      · rw [hx', hp']
      · exfalso
        have h1 : ε x = true := (hε x).mpr hx'
        have h2 : ε p = false := by
          rw [Bool.eq_false_iff]
          intro h; have := (hε p).mp h; rw [hp'] at this; exact Module.Ray.ne_neg_self ω this.symm
        rw [he, h2] at h1; exact Bool.false_ne_true h1
      · exfalso
        have h1 : ε p = true := (hε p).mpr hp'
        have h2 : ε x = false := by
          rw [Bool.eq_false_iff]
          intro h; have := (hε x).mp h; rw [hx'] at this; exact Module.Ray.ne_neg_self ω this.symm
        rw [← he, h2] at h1; exact Bool.false_ne_true h1
      · rw [hx', hp']
    obtain ⟨g, hgd, hk⟩ := key p x hx
    rw [← hsame] at hk
    rw [← hgd]
    exact (Orientation.map_eq_iff_det_pos (oE x) g hcard).mp hk
  · -- opposite signs: `oE p = - oE x`
    have hopp : oE p = -oE x := by
      rcases hpm x with hx' | hx' <;> rcases hpm p with hp' | hp'
      · exact absurd (((hε x).mpr hx').trans ((hε p).mpr hp').symm) he
      · rw [hx', hp']
      · rw [hx', hp']
        exact (neg_neg ω).symm
      · exfalso
        apply he
        have h1 : ε x = false := by
          rw [Bool.eq_false_iff]
          intro h; have := (hε x).mp h; rw [hx'] at this; exact Module.Ray.ne_neg_self ω this.symm
        have h2 : ε p = false := by
          rw [Bool.eq_false_iff]
          intro h; have := (hε p).mp h; rw [hp'] at this; exact Module.Ray.ne_neg_self ω this.symm
        rw [h1, h2]
    obtain ⟨g, hgd, hk⟩ := key p x hx
    rw [hopp] at hk
    rw [← hgd]
    exact (Orientation.map_eq_neg_iff_det_neg (oE x) g hcard).mp hk

end IndexTheory.Index.OrientedAtlasCriterion
#lint- only unusedArguments simpNF checkType synTaut
