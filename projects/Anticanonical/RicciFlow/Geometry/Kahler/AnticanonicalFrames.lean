/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Kahler.AnticanonicalBundle
import RicciFlow.Geometry.Kahler.Basic

/-! # The transition function of an anticanonical frame -/
noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Kahler
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The coefficient of a multivector is its evaluation on the coordinate volume form.
For a wedge of vectors this is the determinant of their coordinate columns. -/
def anticanonicalComponent (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E)
    (p x : M) (s : AnticanonicalBundle E M x) : ℂ :=
  s ((continuousBasisDet E b).compContinuousLinearMap
    ((trivializationAt E (TangentSpace 𝓘(ℂ, E)) p).continuousLinearMapAt ℂ x))

/-- The coefficient is computed by the genuine bundle trivialization on its chart. -/
theorem anticanonicalComponent_eq_trivialization
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) (p x : M)
    (hx : x ∈ (chartAt E p).source) (s : AnticanonicalBundle E M x) :
    anticanonicalComponent b p x s =
      anticanonicalBasisEquiv E b ((anticanonicalTrivialization E M p ⟨x, s⟩).2) := by
  let t := trivializationAt E (TangentSpace 𝓘(ℂ, E)) p
  let c := canonicalTrivialization E M p
  have ht : x ∈ t.baseSet := by simpa [t] using hx
  have hc : x ∈ c.baseSet := by simpa [c, canonicalTrivialization] using hx
  change s ((continuousBasisDet E b).compContinuousLinearMap (t.continuousLinearMapAt ℂ x)) =
    ((trivializationAt ℂ (Bundle.Trivial M ℂ) p).continuousLinearMapAt ℂ x)
      (s (c.symmL ℂ x (continuousBasisDet E b)))
  rw [(trivializationAt ℂ (Bundle.Trivial M ℂ) p).continuousLinearMapAt_apply_of_mem ℂ (by simp)]
  change s _ = s (c.symmL ℂ x (continuousBasisDet E b))
  congr 1
  apply (c.continuousLinearEquivAt ℂ x hc).injective
  simp only [Trivialization.coe_continuousLinearEquivAt_eq _ hc]
  rw [c.continuousLinearMapAt_symmL hc, c.continuousLinearMapAt_apply_of_mem ℂ hc,
    canonicalTrivialization_apply]
  ext v
  change (continuousBasisDet E b) (fun i => t.continuousLinearMapAt ℂ x (t.symmL ℂ x (v i))) = _
  simp [t.continuousLinearMapAt_symmL ht]

/-- Transition from the second tangent chart to the first. -/
def complexTangentTransition (q p x : M) : E ≃L[ℂ] E :=
  (trivializationAt E (TangentSpace 𝓘(ℂ, E)) q).coordChangeL ℂ
    (trivializationAt E (TangentSpace 𝓘(ℂ, E)) p) x

/-- The determinant, with its sign and order fixed by the induced atlas, changes
anticanonical coefficients between tangent charts. -/
theorem anticanonicalComponent_change
    (b : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E) (p q x : M)
    (hp : x ∈ (chartAt E p).source) (hq : x ∈ (chartAt E q).source)
    (s : AnticanonicalBundle E M x) :
    anticanonicalComponent b p x s =
      LinearMap.det (complexTangentTransition (E := E) q p x).toLinearEquiv.toLinearMap *
        anticanonicalComponent b q x s := by
  let ep := trivializationAt E (TangentSpace 𝓘(ℂ, E)) p
  let eqv := trivializationAt E (TangentSpace 𝓘(ℂ, E)) q
  have hbp : x ∈ ep.baseSet := by simpa [ep] using hp
  have hbq : x ∈ eqv.baseSet := by simpa [eqv] using hq
  let P := complexTangentTransition (E := E) q p x
  have hP (v : TangentSpace 𝓘(ℂ, E) x) :
      P (eqv.continuousLinearMapAt ℂ x v) = ep.continuousLinearMapAt ℂ x v := by
    change eqv.coordChangeL ℂ ep x _ = _
    rw [eqv.coordChangeL_apply ep ⟨hbq, hbp⟩,
      eqv.continuousLinearMapAt_apply_of_mem ℂ hbq, eqv.symm_apply_apply_mk hbq,
      ep.continuousLinearMapAt_apply_of_mem ℂ hbp]
  have hforms :
      (continuousBasisDet E b).compContinuousLinearMap (ep.continuousLinearMapAt ℂ x) =
      LinearMap.det P.toLinearEquiv.toLinearMap •
        (continuousBasisDet E b).compContinuousLinearMap (eqv.continuousLinearMapAt ℂ x) := by
    ext v
    change b.det (fun i => ep.continuousLinearMapAt ℂ x (v i)) =
      LinearMap.det P.toLinearEquiv.toLinearMap *
        b.det (fun i => eqv.continuousLinearMapAt ℂ x (v i))
    simp_rw [← hP]
    exact b.det_comp P.toLinearEquiv.toLinearMap _
  change s ((continuousBasisDet E b).compContinuousLinearMap (ep.continuousLinearMapAt ℂ x)) = _
  rw [hforms, map_smul]
  rfl

attribute [local instance] IsManifold.complexToReal

omit [FiniteDimensional ℂ E] in
/-- On a holomorphic chart the real tangent coordinate map is exactly the
underlying real map of the complex tangent coordinate map. -/
theorem tangentChart_real_eq_complex (p : M) {x : M} (hx : x ∈ (chartAt E p).source) (v : E) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p ⟨x, v⟩).2 =
      (trivializationAt E (TangentSpace 𝓘(ℂ, E)) p ⟨x, v⟩).2 := by
  simp only [TangentBundle.trivializationAt_apply, range_id, modelWithCornersSelf_coe,
    fderivWithin_univ, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp]
  have hc := (𝓘(ℂ, E)).contDiffWithinAt_extendCoordChange' (n := ∞)
    (IsManifold.subset_maximalAtlas (chart_mem_atlas E x))
    (IsManifold.subset_maximalAtlas (chart_mem_atlas E p))
    (mem_chart_source E x) hx
  simp only [ModelWithCorners.extendCoordChange, modelWithCornersSelf_coe, range_id,
    contDiffWithinAt_univ, PartialEquiv.coe_trans, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp] at hc
  rw [((hc.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

omit [FiniteDimensional ℂ E] in
theorem tangentTransition_real_eq_complex (p q : M) {x : M}
    (hp : x ∈ (chartAt E p).source) (hq : x ∈ (chartAt E q).source) (v : E) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) q).coordChangeL ℝ
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) p) x v =
      complexTangentTransition (E := E) q p x v := by
  let rq := trivializationAt E (TangentSpace 𝓘(ℝ, E)) q
  let rp := trivializationAt E (TangentSpace 𝓘(ℝ, E)) p
  let cq := trivializationAt E (TangentSpace 𝓘(ℂ, E)) q
  let cp := trivializationAt E (TangentSpace 𝓘(ℂ, E)) p
  have hrq : x ∈ rq.baseSet := by simpa [rq] using hq
  have hcq : x ∈ cq.baseSet := by simpa [cq] using hq
  let w : E := rq.symm x v
  have hr : (rq ⟨x, w⟩).2 = v := congrArg Prod.snd (rq.apply_mk_symm hrq v)
  have hc : (cq ⟨x, w⟩).2 = v := (tangentChart_real_eq_complex q hq w).symm.trans hr
  have hw : cq.symm x v = w := (congrArg (cq.symm x) hc.symm).trans (cq.symm_apply_apply_mk hcq w)
  change rq.coordChangeL ℝ rp x v = cq.coordChangeL ℂ cp x v
  rw [rq.coordChangeL_apply rp ⟨hrq, by simpa [rp] using hp⟩,
    cq.coordChangeL_apply cp ⟨hcq, by simpa [cp] using hp⟩, hw]
  exact tangentChart_real_eq_complex p hp w

end RicciFlow.Geometry.Kahler
