import IndexTheory.Index.EquivariantImplicitGraph
import IndexTheory.Donaldson.ComplexProjectiveLink
import Mathlib.Topology.Homeomorph.Quotient
import Mathlib.Tactic.Linter

/-!
A genuine local zero-set link cut out by the norm of the actual derivative-kernel
projection. Ordinary IFT constructs its parametrization; the link is not an
ambient Euclidean sphere and no global boundary or SW specialization is claimed.
-/
noncomputable section
namespace IndexTheory.Index.EquivariantRadialLink
open Set Metric Topology
open SplitSubmersionLevelSet EquivariantImplicitGraph
open scoped ContDiff
variable {E F K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- The actual local zero set at fixed kernel radius, within the IFT recovery ball. -/
def radialLink (f : E → F) (P : E →L[ℝ] K) (δ r : ℝ) : Set E :=
  {x | x ∈ ball 0 δ ∧ f x = 0 ∧ ‖P x‖ = r}

/-- Restrict an actual IFT parametrization to the kernel sphere. -/
def parametrizedLinkHomeomorph (f : E → F) (P : E →L[ℝ] K)
    {ε δ r : ℝ} (hrε : r < ε) (φ : K → E)
    (hφ : ContinuousOn φ (ball 0 ε))
    (hval : ∀ v ∈ ball 0 ε, φ v ∈ ball 0 δ ∧ f (φ v) = 0 ∧ P (φ v) = v)
    (hrec : ∀ x ∈ ball 0 δ, f x = 0 → φ (P x) = x) :
    sphere (0 : K) r ≃ₜ radialLink f P δ r where
  toFun v := ⟨φ v, by
    have hv : (v : K) ∈ ball 0 ε := by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp v.property]
      exact hrε
    exact ⟨(hval v hv).1, (hval v hv).2.1,
      (congrArg norm (hval v hv).2.2).trans (mem_sphere_zero_iff_norm.mp v.property)⟩⟩
  invFun x := ⟨P x, mem_sphere_zero_iff_norm.mpr x.property.2.2⟩
  left_inv v := by
    apply Subtype.ext
    exact (hval v (by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp v.property]
      exact hrε)).2.2
  right_inv x := Subtype.ext (hrec x x.property.1 x.property.2.1)
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply hφ.comp_continuous continuous_subtype_val
    intro v
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp v.property]
    exact hrε
  continuous_invFun := (P.continuous.comp continuous_subtype_val).subtype_mk _

/-- IFT produces links of the actual nonlinear zero set at every sufficiently
small positive kernel radius. Their inverse is the original bounded projection. -/
theorem exists_radialLink_homeomorph [CompleteSpace E]
    {f : E → F} {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (h0 : (0 : E) ∈ s) (hf0 : f 0 = 0)
    (R : F →L[ℝ] E)
    (hR : (fderiv ℝ f 0).comp R = ContinuousLinearMap.id ℝ F)
    (U : Circle →* E ≃ₗᵢ[ℝ] E) (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (heq : ∀ z x, f (U z x) = V z (f x))
    (hReq : ∀ z y, R (V z y) = U z (R y)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ r : ℝ, 0 < r → r < ε →
    ∃ e : sphere (0 : (fderiv ℝ f 0).ker) r ≃ₜ
      radialLink f (kernelProjection (fderiv ℝ f 0) R hR) δ r,
      (∀ v, kernelProjection (fderiv ℝ f 0) R hR (e v) = (v : (fderiv ℝ f 0).ker)) ∧
      (∀ z v, U z (e v) ∈ radialLink f (kernelProjection (fderiv ℝ f 0) R hR) δ r) ∧
      (∀ z v, e.symm ⟨U z (e v), by
        have hD := fderiv_equivariant_at_zero
          ((hf.contDiffAt (hs.mem_nhds h0)).differentiableAt (by simp)) U V heq
        refine ⟨?_, ?_, ?_⟩
        · simpa only [mem_ball_zero_iff, (U z).norm_map] using (e v).property.1
        · rw [heq, (e v).property.2.1, map_zero]
        · rw [kernelProjection_equivariant _ R hR U V hD hReq,
            (kernelAction _ U V hD z).norm_map]
          exact (e v).property.2.2⟩ =
        ⟨kernelProjection (fderiv ℝ f 0) R hR (U z (v : (fderiv ℝ f 0).ker)), by
          rw [mem_sphere_zero_iff_norm, kernelProjection_action_norm _ R hR U V
            (fderiv_equivariant_at_zero
              ((hf.contDiffAt (hs.mem_nhds h0)).differentiableAt (by simp)) U V heq)]
          exact mem_sphere_zero_iff_norm.mp v.property⟩) := by
  obtain ⟨ε,hε,δ,hδ,φ,hsm,_,_,hval,hrec,_⟩ :=
    exists_equivariant_parametrization hs hf h0 hf0 R hR U V heq hReq
  let D := fderiv ℝ f 0
  let P := kernelProjection D R hR
  have hD : ∀ z x, D (U z x) = V z (D x) := fderiv_equivariant_at_zero
    ((hf.contDiffAt (hs.mem_nhds h0)).differentiableAt (by simp)) U V heq
  refine ⟨ε,hε,δ,hδ,fun r _ hrε => ?_⟩
  let e := parametrizedLinkHomeomorph f P hrε φ hsm.continuousOn hval hrec
  refine ⟨e,?_,?_,?_⟩
  · intro v
    exact (hval v (by rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp v.property]; exact hrε)).2.2
  · intro z v
    refine ⟨?_,?_,?_⟩
    · simpa only [mem_ball_zero_iff, (U z).norm_map] using (e v).property.1
    · rw [heq, (e v).property.2.1, map_zero]
    · rw [kernelProjection_equivariant D R hR U V hD hReq,
        (kernelAction D U V hD z).norm_map]
      exact (e v).property.2.2
  · intro z v
    apply Subtype.ext
    change P (U z (e v)) = P (U z (v : D.ker))
    rw [kernelProjection_equivariant D R hR U V hD hReq,
      kernelProjection_equivariant D R hR U V hD hReq]
    have hv : P (e v) = (v : D.ker) :=
      (hval v (by rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp v.property]; exact hrε)).2.2
    rw [hv, kernelProjection_apply_ker]

/-- Real isometric kernel coordinates and positive radial scaling identify the
actual kernel sphere with the unit sphere of the complex kernel model. -/
def kernelSphereCoordinates {W K : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (eK : W ≃ₗᵢ[ℝ] K) {r : ℝ} (hr : 0 < r) :
    sphere (0 : W) 1 ≃ₜ sphere (0 : K) r where
  toFun v := ⟨r • eK v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      eK.norm_map, mem_sphere_zero_iff_norm.mp v.property, mul_one]⟩
  invFun v := ⟨r⁻¹ • eK.symm v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
      eK.symm.norm_map, mem_sphere_zero_iff_norm.mp v.property, inv_mul_cancel₀ hr.ne']⟩
  left_inv v := by
    apply Subtype.ext
    simp only [map_smul, eK.symm_apply_apply, inv_smul_smul₀ hr.ne']
  right_inv v := by
    apply Subtype.ext
    simp only [map_smul, eK.apply_symm_apply, smul_inv_smul₀ hr.ne']
  continuous_toFun := ((eK.continuous.comp continuous_subtype_val).const_smul r).subtype_mk _
  continuous_invFun := ((eK.symm.continuous.comp continuous_subtype_val).const_smul r⁻¹).subtype_mk _

/-- A genuine weight-one complex identification of the actual derivative kernel
turns the produced local link into an equivariant unit sphere. The equation,
right inverse and isometric kernel identification are explicit inputs; a graph
or cone is not. -/
theorem exists_weightOne_radialLink [CompleteSpace E]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    {f : E → F} {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (h0 : (0 : E) ∈ s) (hf0 : f 0 = 0)
    (R : F →L[ℝ] E)
    (hR : (fderiv ℝ f 0).comp R = ContinuousLinearMap.id ℝ F)
    (U : Circle →* E ≃ₗᵢ[ℝ] E) (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (heq : ∀ z x, f (U z x) = V z (f x))
    (hReq : ∀ z y, R (V z y) = U z (R y))
    (eK : W ≃ₗᵢ[ℝ] (fderiv ℝ f 0).ker)
    (hweight : ∀ (z : Circle) (v : W), (eK (z • v) : E) = U z (eK v)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ r : ℝ, 0 < r → r < ε →
    ∃ e : sphere (0 : W) 1 ≃ₜ
      radialLink f (kernelProjection (fderiv ℝ f 0) R hR) δ r,
      (∀ v, kernelProjection (fderiv ℝ f 0) R hR (e v) = r • eK v) ∧
      (∀ (z : Circle) (v : sphere (0 : W) 1), (e (z • v) : E) = U z (e v)) := by
  obtain ⟨ε,hε,δ,hδ,φ,hsm,_,_,hval,hrec,hequiv⟩ :=
    exists_equivariant_parametrization hs hf h0 hf0 R hR U V heq hReq
  let D := fderiv ℝ f 0
  let P := kernelProjection D R hR
  refine ⟨ε,hε,δ,hδ,fun r hr hrε => ?_⟩
  let eS := kernelSphereCoordinates eK hr
  let e := eS.trans (parametrizedLinkHomeomorph f P hrε φ hsm.continuousOn hval hrec)
  have hsmall (v : sphere (0 : W) 1) : r • eK v ∈ ball 0 ε := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      eK.norm_map, mem_sphere_zero_iff_norm.mp v.property, mul_one]
    exact hrε
  refine ⟨e,?_,?_⟩
  · intro v
    exact (hval _ (hsmall v)).2.2
  · intro z v
    change φ (r • eK (z • (v : W))) = U z (φ (r • eK v))
    have hp : P (U z ((r • eK v : D.ker) : E)) = r • eK (z • (v : W)) := by
      have hh : U z ((r • eK v : D.ker) : E) = ((r • eK (z • (v : W)) : D.ker) : E) := by
        change U z (r • (eK v : E)) = r • (eK (z • (v : W)) : E)
        rw [map_smul, hweight]
      rw [hh, kernelProjection_apply_ker]
    have hh := hequiv z (r • eK v) (hsmall v)
    change φ (P (U z ((r • eK v : D.ker) : E))) = _ at hh
    rw [hp] at hh
    exact hh

/-- The actual ambient Circle orbit relation restricted to a subset. -/
def ambientOrbitSetoid (U : Circle →* E ≃ₗᵢ[ℝ] E) (S : Set E) : Setoid S where
  r x y := ∃ z : Circle, U z (y : E) = (x : E)
  iseqv := by
    constructor
    · intro x
      exact ⟨1, by simp⟩
    · intro x y h
      obtain ⟨z,hz⟩ := h
      exact ⟨z⁻¹, by rw [← hz]; simp⟩
    · intro x y z hxy hyz
      obtain ⟨a,ha⟩ := hxy
      obtain ⟨b,hb⟩ := hyz
      exact ⟨a*b, by rw [map_mul]; change U a (U b z) = x; rw [hb,ha]⟩

/-- On an invariant subset this relation is literally the usual orbit relation
of the restricted ambient action. -/
@[instance_reducible] def ambientCircleAction (U : Circle →* E ≃ₗᵢ[ℝ] E) (S : Set E)
    (hS : ∀ z x, x ∈ S → U z x ∈ S) : MulAction Circle S where
  smul z x := ⟨U z x, hS z x x.property⟩
  one_smul x := Subtype.ext (by change U 1 x = x; simp)
  mul_smul z w x := Subtype.ext (by change U (z*w) x = U z (U w x); rw [map_mul]; rfl)

theorem ambientOrbitSetoid_eq_orbitRel (U : Circle →* E ≃ₗᵢ[ℝ] E) (S : Set E)
    (hS : ∀ z x, x ∈ S → U z x ∈ S) :
    letI := ambientCircleAction U S hS
    ambientOrbitSetoid U S = MulAction.orbitRel Circle S := by
  let _ := ambientCircleAction U S hS
  apply Setoid.ext
  intro x y
  change (∃ z, U z (y : E) = (x : E)) ↔ ∃ z : Circle, z • y = x
  apply exists_congr
  intro z
  constructor
  · intro h
    apply Subtype.ext
    exact h
  · intro h
    exact congrArg Subtype.val h

/-- The produced weight-one parametrization implies invariance of the actual
link, without an invariant-subset hypothesis. -/
theorem invariant_of_weightOne_homeomorph
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (U : Circle →* E ≃ₗᵢ[ℝ] E) (S : Set E)
    (e : sphere (0 : W) 1 ≃ₜ S)
    (he : ∀ (z : Circle) (v : sphere (0 : W) 1), (e (z • v) : E) = U z (e v)) :
    ∀ z x, x ∈ S → U z x ∈ S := by
  intro z x hx
  have hh := he z (e.symm ⟨x,hx⟩)
  rw [e.apply_symm_apply] at hh
  exact hh ▸ (e (z • e.symm ⟨x,hx⟩)).property

/-- The actual restricted ambient action is continuous because it is conjugate
to weight-one multiplication on the complex unit sphere. -/
theorem continuous_action_of_weightOne_homeomorph
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (U : Circle →* E ≃ₗᵢ[ℝ] E) (S : Set E)
    (e : sphere (0 : W) 1 ≃ₜ S)
    (he : ∀ (z : Circle) (v : sphere (0 : W) 1), (e (z • v) : E) = U z (e v)) :
    Continuous (fun p : Circle × S => (U p.1 (p.2 : E))) := by
  have hc : Continuous (fun p : Circle × S => ((e (p.1 • e.symm p.2)) : E)) :=
    (continuous_subtype_val.comp e.continuous).comp
      (continuous_fst.smul (e.symm.continuous.comp continuous_snd))
  convert hc using 1
  funext p
  simpa only [e.apply_symm_apply] using (he p.1 (e.symm p.2)).symm

/-- The actual link action is free, with circle weight one. -/
theorem free_of_weightOne_homeomorph
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (U : Circle →* E ≃ₗᵢ[ℝ] E) (S : Set E)
    (e : sphere (0 : W) 1 ≃ₜ S)
    (he : ∀ (z : Circle) (v : sphere (0 : W) 1), (e (z • v) : E) = U z (e v))
    (z : Circle) (x : S) (hx : U z x = (x : E)) : z = 1 := by
  apply Donaldson.ComplexProjectiveLink.weightOne_free z (e.symm x)
  apply e.injective
  apply Subtype.ext
  rw [he, e.apply_symm_apply, hx]

omit [NormedSpace ℝ E] in
/-- Finite-dimensional actual kernel coordinates give a compact local link. -/
theorem compactSpace_of_kernelSphere
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {S : Set E} (e : sphere (0 : W) 1 ≃ₜ S) : CompactSpace S :=
  e.surjective.compactSpace e.continuous

/-- An actual weight-one equivariant homeomorphism identifies the actual ambient
orbit quotient with existing complex projectivization, including complex rank one. -/
def weightOneQuotientHomeomorph
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (U : Circle →* E ≃ₗᵢ[ℝ] E) (S : Set E)
    (e : sphere (0 : W) 1 ≃ₜ S)
    (he : ∀ (z : Circle) (v : sphere (0 : W) 1), (e (z • v) : E) = U z (e v)) :
    Quotient (ambientOrbitSetoid U S) ≃ₜ Projectivization ℂ W := by
  have hrel : ∀ v w : sphere (0 : W) 1,
      MulAction.orbitRel Circle (sphere (0 : W) 1) v w ↔ ambientOrbitSetoid U S (e v) (e w) := by
    intro v w
    change (∃ z : Circle, z • w = v) ↔ ∃ z : Circle, U z (e w) = (e v : E)
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨z, (he z w).symm.trans (congrArg (fun x => (e x : E)) hz)⟩
    · rintro ⟨z,hz⟩
      exact ⟨z, e.injective (Subtype.ext ((he z w).trans hz))⟩
  exact (Homeomorph.Quotient.congr e hrel).symm.trans
    (Donaldson.ComplexProjectiveLink.quotientHomeomorph (E := W))

/-- End-to-end local projective-link construction from the actual nonlinear
map and its split derivative. The quotient is the literal ambient circle orbit
relation on the produced kernel-radius link, not an abstract supplied projective
model. No compact moduli space or boundary fundamental class is constructed. -/
theorem exists_projective_radialLink [CompleteSpace E]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    {f : E → F} {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (h0 : (0 : E) ∈ s) (hf0 : f 0 = 0)
    (R : F →L[ℝ] E)
    (hR : (fderiv ℝ f 0).comp R = ContinuousLinearMap.id ℝ F)
    (U : Circle →* E ≃ₗᵢ[ℝ] E) (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (heq : ∀ z x, f (U z x) = V z (f x))
    (hReq : ∀ z y, R (V z y) = U z (R y))
    (eK : W ≃ₗᵢ[ℝ] (fderiv ℝ f 0).ker)
    (hweight : ∀ (z : Circle) (v : W), (eK (z • v) : E) = U z (eK v)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ r : ℝ, 0 < r → r < ε →
    Nonempty (Quotient (ambientOrbitSetoid U
      (radialLink f (kernelProjection (fderiv ℝ f 0) R hR) δ r)) ≃ₜ
      Projectivization ℂ W) := by
  obtain ⟨ε,hε,δ,hδ,h⟩ := exists_weightOne_radialLink hs hf h0 hf0 R hR U V heq hReq eK hweight
  refine ⟨ε,hε,δ,hδ,fun r hr hrε => ?_⟩
  obtain ⟨e,_,he⟩ := h r hr hrε
  exact ⟨weightOneQuotientHomeomorph U _ e he⟩

end IndexTheory.Index.EquivariantRadialLink
