import IndexTheory.Hodge.CylindricalEndPairing
import IndexTheory.DeRham.BoundarySignatureDeRham
import IndexTheory.Topology.SingularRelativeFiniteDimension

/-!
# The boundary signature from `L²` harmonic two-forms (E7, given E6)

Let `K` be a compact oriented 4-manifold with boundary and let `int K` carry a metric with a
cylindrical end `C` (`CylindricalEnd`).

* `HasL2HarmonicReps g o` (the E6 property): every compactly supported closed two-form is
  cohomologous to an `L²` harmonic two-form.
* `CylindricalEnd.l2HarmonicToImage`: the class map from `L²` harmonic two-forms into
  `compactSupportImage K = image(H²_c(int K) → H²(int K))`; it is injective
  (`l2HarmonicToImage_injective`, from E5) and carries the `L²` wedge pairing to the de Rham
  wedge pairing (`wedgeForm_l2HarmonicToImage`, from E4).
* `finiteDimensional_compactSupportImage`, `CylindricalEnd.finiteDimensional_l2Harmonic`: both
  spaces are finite-dimensional (unconditionally).
* `CylindricalEnd.boundarySig_eq_l2Harmonic` (E7): under `HasL2HarmonicReps`, the boundary
  signature of `K` is the signature of the `L²` wedge pairing on `L²` harmonic two-forms.
* `HasWeakL2HarmonicReps`, `CylindricalEnd.hasL2HarmonicReps_of_weak`: it suffices that every
  compactly supported closed `α` has an `L²` harmonic `w` with `∫ w ∧ ζ = ∫ α ∧ ζ` for all
  compactly supported closed `ζ` (nondegeneracy of the image cup pairing);
  `CylindricalEnd.boundarySig_eq_of_weakReps` is E7 under this weaker hypothesis.
-/

noncomputable section

open CategoryTheory
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open DifferentialGeometry.Topology.SingularPair
open scoped Manifold ContDiff _root_.Topology

namespace IndexTheory

section E6Statement

open DeRham

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U] [T2Space U] [SigmaCompactSpace U]

/-- **The E6 property**: every compactly supported closed two-form `α` is cohomologous to an
`L²` harmonic two-form, `w = α + dβ` for a smooth one-form `β`. -/
def HasL2HarmonicReps (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U)
    (o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4) : Prop :=
  ∀ α : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2,
    DifferentialForm.exteriorDerivative α = 0 → IsCompact (closure {x | α x ≠ 0}) →
    ∃ w ∈ l2HarmonicTwoForms g o, ∃ β : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1,
      w = α + DifferentialForm.exteriorDerivative β

omit [T2Space U] [SigmaCompactSpace U] in
/-- `d(w - dθ) = 0` for a closed two-form `w`. -/
theorem exteriorDerivative_sub_d_eq_zero
    {w : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2}
    (hw : DifferentialForm.exteriorDerivative w = 0)
    (θ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1) :
    DifferentialForm.exteriorDerivative (w - DifferentialForm.exteriorDerivative θ) = 0 := by
  have := (DifferentialForm.exteriorDerivativeLinearMap
    (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) 2).map_sub w
    (DifferentialForm.exteriorDerivative θ)
  change DifferentialForm.exteriorDerivative (w - DifferentialForm.exteriorDerivative θ) =
    DifferentialForm.exteriorDerivative w -
      DifferentialForm.exteriorDerivative (DifferentialForm.exteriorDerivative θ) at this
  rw [this, hw, DifferentialForm.exteriorDerivative_sq, sub_zero]

omit [T2Space U] [SigmaCompactSpace U] in
theorem mem_cycles_of_closed {w : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2}
    (hw : DifferentialForm.exteriorDerivative w = 0) :
    w ∈ cocomplexCycles (deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U)) 2 := by
  show ((deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U)).d 2 (2 + 1)).hom w = 0
  rw [deRhamCochainComplex_d]
  exact hw

omit [T2Space U] [SigmaCompactSpace U] in
theorem closed_of_mem_cycles {w : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2}
    (hw : w ∈ cocomplexCycles (deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (M := U)) 2) :
    DifferentialForm.exteriorDerivative w = 0 := by
  have h : ((deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U)).d 2
    (2 + 1)).hom w = 0 := hw
  rw [deRhamCochainComplex_d] at h
  exact h

omit [T2Space U] [SigmaCompactSpace U] in
/-- Closed two-forms differing by an exact form have the same class. -/
theorem cycleClass_eq_of_sub_eq_d {α₁ α₂ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2}
    (h₁ : α₁ ∈ cocomplexCycles (deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (M := U)) 2)
    (h₂ : α₂ ∈ cocomplexCycles (deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (M := U)) 2)
    (θ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1)
    (h : α₁ - α₂ = DifferentialForm.exteriorDerivative θ) :
    cocomplexCycleClass (deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U)) 2 ⟨α₁, h₁⟩ = cocomplexCycleClass (deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U)) 2 ⟨α₂, h₂⟩ := by
  rw [← sub_eq_zero, ← map_sub]
  refine (cocomplexCycleClass_eq_zero_iff_succ (deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U)) 1 (⟨α₁, h₁⟩ - ⟨α₂, h₂⟩)).mpr ?_
  rw [deRhamCochainComplex_d]
  refine ⟨θ, ?_⟩
  change DifferentialForm.exteriorDerivative θ = α₁ - α₂
  exact h.symm

omit [T2Space U] [SigmaCompactSpace U] in
/-- A closed two-form with zero class is exact. -/
theorem exists_eq_d_of_cycleClass_eq_zero
    {α : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2}
    (hα : α ∈ cocomplexCycles (deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (M := U)) 2) (hz : cocomplexCycleClass (deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U)) 2 ⟨α, hα⟩ = 0) :
    ∃ β : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1,
      α = DifferentialForm.exteriorDerivative β := by
  have h := (cocomplexCycleClass_eq_zero_iff_succ (deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U)) 1 ⟨α, hα⟩).mp hz
  rw [deRhamCochainComplex_d] at h
  obtain ⟨β, hβ⟩ := h
  exact ⟨β, hβ.symm⟩


/-- **The weak E6 property**: every compactly supported closed two-form `α` has an `L²` harmonic
two-form `w` with the same wedge pairings against all compactly supported closed two-forms. -/
def HasWeakL2HarmonicReps (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U)
    (o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4) : Prop :=
  ∀ α : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2, DifferentialForm.exteriorDerivative α = 0 → IsCompact (closure {x | α x ≠ 0}) →
    ∃ w ∈ l2HarmonicTwoForms g o, ∀ ζ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2, DifferentialForm.exteriorDerivative ζ = 0 →
      IsCompact (closure {x | ζ x ≠ 0}) →
      integralTopForm g o (DifferentialForm.wedge (k := 2) (l := 2) w ζ) =
        integralTopForm g o (DifferentialForm.wedge (k := 2) (l := 2) α ζ)

/-- Stokes: `∫ dθ ∧ ζ = 0` for a compactly supported closed two-form `ζ`. -/
theorem integral_d_wedge_eq_zero (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U)
    (o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4) (θ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1) {ζ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2}
    (hζ : DifferentialForm.exteriorDerivative ζ = 0) (hζc : IsCompact (closure {x | ζ x ≠ 0})) :
    integralTopForm g o (DifferentialForm.wedge (k := 2) (l := 2)
      (DifferentialForm.exteriorDerivative θ) ζ) = 0 := by
  have hc : IsCompact (closure {x | DifferentialForm.wedge (k := 1) (l := 2) θ ζ x ≠ 0}) :=
    hζc.of_isClosed_subset isClosed_closure (closure_mono fun x hx h0 =>
      hx (wedge_apply_eq_zero_of_right θ _ h0))
  have hst := integralTopForm_d_eq_zero_of_isCompact (n := 3) g o _ hc
  have hd := DifferentialForm.exteriorDerivative_wedge θ ζ
  have h₁ : finCongr (Nat.add_assoc 1 2 1) = Equiv.refl (Fin 4) := by ext i; rfl
  have h₂ : Fin.finAddFlipAssoc (m := 1) (p := 1) (n := 2) = Equiv.refl (Fin 4) := by
    ext i; rfl
  have hz : DifferentialForm.wedge (k := 1) (l := 2 + 1) θ (0 : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U (2 + 1)) = 0 := by
    have h0 := DifferentialForm.wedge_smul (0 : ℝ) θ (0 : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U (2 + 1))
    rw [zero_smul, zero_smul] at h0
    exact h0
  simp only [h₁, h₂, DifferentialForm.reindex_refl, hζ, hz, smul_zero, add_zero] at hd
  rw [hd] at hst
  exact hst

/-- `∫ (w - dθ) ∧ ζ = ∫ w ∧ ζ - ∫ dθ ∧ ζ` for a compactly supported `ζ`. -/
theorem integral_sub_d_wedge (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U)
    (o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4) (w : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2) (θ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1)
    {ζ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2} (hζc : IsCompact (closure {x | ζ x ≠ 0})) :
    integralTopForm g o (DifferentialForm.wedge (k := 2) (l := 2)
        (w - DifferentialForm.exteriorDerivative θ) ζ) =
      integralTopForm g o (DifferentialForm.wedge (k := 2) (l := 2) w ζ) -
        integralTopForm g o (DifferentialForm.wedge (k := 2) (l := 2)
          (DifferentialForm.exteriorDerivative θ) ζ) := by
  have he : w - DifferentialForm.exteriorDerivative θ =
      w + (-1 : ℝ) • DifferentialForm.exteriorDerivative θ := by
    rw [neg_one_smul, sub_eq_add_neg]
  have hneg : MeasureTheory.Integrable (topFormDensity g o (DifferentialForm.wedge (k := 2) (l := 2)
      ((-1 : ℝ) • DifferentialForm.exteriorDerivative θ) ζ))
      (DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g) :=
    integrable_density_wedge_of_isCompact (g := g) (o := o) _ hζc
  rw [he, DifferentialForm.add_wedge, integralTopForm_add g o _ _
    (integrable_density_wedge_of_isCompact (g := g) (o := o) w hζc) hneg,
    DifferentialForm.smul_wedge, integralTopForm_smul]
  ring

end E6Statement

section SignatureEnd

open DeRham IndexTheory.Topology

attribute [local instance] interiorOpensChartedSpace DeRham.interiorOpens_isManifoldSig
  DeRham.interiorOpens_sigmaCompactSig

variable {K : Type} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 4) K]
  [IsManifold (𝓡∂ 4) ∞ K] [T2Space K] [CompactSpace K]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K))}
  {o : ManifoldOrientation (𝓡∂ 4) K 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

variable (g o) in
/-- The de Rham class of an `L²` harmonic two-form on `int K`. -/
def l2HarmonicToDeRham :
    l2HarmonicTwoForms g (interiorOrientation o) →ₗ[ℝ]
      deRhamCohomology (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
        (M := interiorOpens (n := 3) (M := K)) 2 :=
  (cocomplexCycleClass (deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
    (M := interiorOpens (n := 3) (M := K))) 2).comp
    (Submodule.inclusion fun _ hw => mem_cycles_of_closed hw.1)

theorem l2HarmonicToDeRham_eq (w : l2HarmonicTwoForms g (interiorOrientation o))
    (θ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K)) 1) :
    l2HarmonicToDeRham g o w = cocomplexCycleClass (deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := interiorOpens (n := 3) (M := K))) 2
      ⟨(w : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K)) 2) - DifferentialForm.exteriorDerivative θ,
        mem_cycles_of_closed (exteriorDerivative_sub_d_eq_zero w.2.1 θ)⟩ :=
  cycleClass_eq_of_sub_eq_d (mem_cycles_of_closed w.2.1)
    (mem_cycles_of_closed (exteriorDerivative_sub_d_eq_zero w.2.1 θ)) θ (sub_sub_cancel _ _)

/-- The image `image(H²_c(int K) → H²(int K))` is finite-dimensional. -/
theorem finiteDimensional_compactSupportImage : FiniteDimensional ℝ (compactSupportImage K) := by
  have := DifferentialGeometry.Homology.finiteDimensional_singularRelativeCohomologyImage_boundary
    (n := 4) (M := K) 2
  exact LinearEquiv.finiteDimensional (compactSupportImageEquiv K).symm

namespace CylindricalEnd

theorem l2HarmonicToDeRham_mem
    (C : CylindricalEnd (interiorOpens (n := 3) (M := K)) Y g (interiorOrientation o) h oY)
    (w : l2HarmonicTwoForms g (interiorOrientation o)) :
    l2HarmonicToDeRham g o w ∈ compactSupportImage K := by
  obtain ⟨θ, hθ⟩ := C.compactSupport_of_l2Harmonic w.2
  rw [l2HarmonicToDeRham_eq w θ]
  exact mem_compactSupportImage_of_compact _ _ hθ

/-- The map from `L²` harmonic two-forms to `image(H²_c(int K) → H²(int K))`. -/
def l2HarmonicToImage
    (C : CylindricalEnd (interiorOpens (n := 3) (M := K)) Y g (interiorOrientation o) h oY) :
    l2HarmonicTwoForms g (interiorOrientation o) →ₗ[ℝ] compactSupportImage K :=
  LinearMap.codRestrict (compactSupportImage K) (l2HarmonicToDeRham g o) C.l2HarmonicToDeRham_mem

/-- **The map is injective** (E5). -/
theorem l2HarmonicToImage_injective
    (C : CylindricalEnd (interiorOpens (n := 3) (M := K)) Y g (interiorOrientation o) h oY) :
    Function.Injective C.l2HarmonicToImage := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have h0 : l2HarmonicToDeRham g o w = 0 := congrArg Subtype.val hw
  obtain ⟨β, hβ⟩ := exists_eq_d_of_cycleClass_eq_zero (mem_cycles_of_closed w.2.1) h0
  exact Subtype.ext (C.l2Harmonic_eq_zero_of_exact w.2 hβ)

/-- **The map preserves the pairings** (E4): the wedge pairing of the classes is the `L²`
wedge pairing. -/
theorem wedgeForm_l2HarmonicToImage
    (C : CylindricalEnd (interiorOpens (n := 3) (M := K)) Y g (interiorOrientation o) h oY)
    (w η : l2HarmonicTwoForms g (interiorOrientation o)) :
    deRhamWedgeForm o (C.l2HarmonicToImage w) (C.l2HarmonicToImage η) =
      l2HarmonicWedgePairing g (interiorOrientation o) w η := by
  obtain ⟨θ, hθ⟩ := C.compactSupport_of_l2Harmonic w.2
  obtain ⟨θ', hθ'⟩ := C.compactSupport_of_l2Harmonic η.2
  have e1 : C.l2HarmonicToImage w = ⟨_, mem_compactSupportImage_of_compact _
      (mem_cycles_of_closed (exteriorDerivative_sub_d_eq_zero w.2.1 θ)) hθ⟩ :=
    Subtype.ext (l2HarmonicToDeRham_eq w θ)
  have e2 : C.l2HarmonicToImage η = ⟨_, mem_compactSupportImage_of_compact _
      (mem_cycles_of_closed (exteriorDerivative_sub_d_eq_zero η.2.1 θ')) hθ'⟩ :=
    Subtype.ext (l2HarmonicToDeRham_eq η θ')
  have hp : l2HarmonicWedgePairing g (interiorOrientation o) w η =
      integralTopForm g (interiorOrientation o) (DifferentialForm.wedge (k := 2) (l := 2)
        (w : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K)) 2) (η : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K)) 2)) :=
    l2HarmonicWedgePairing_apply g (interiorOrientation o) w η
  rw [e1, e2, deRhamWedgeForm_apply o g _ _ _ _ hθ hθ', hp,
    C.integral_wedge_eq_of_cpt w.2 η.2 hθ']

/-- **`L²` harmonic two-forms on `int K` with a cylindrical end form a finite-dimensional
space** (they inject into `image(H²_c → H²)`). -/
theorem finiteDimensional_l2Harmonic
    (C : CylindricalEnd (interiorOpens (n := 3) (M := K)) Y g (interiorOrientation o) h oY) :
    FiniteDimensional ℝ (l2HarmonicTwoForms g (interiorOrientation o)) := by
  have := IndexTheory.finiteDimensional_compactSupportImage (K := K)
  exact FiniteDimensional.of_injective C.l2HarmonicToImage C.l2HarmonicToImage_injective

/-- **E7 (given E6).** If every compactly supported closed two-form on `int K` is cohomologous to
an `L²` harmonic form, then the boundary signature of `K` is the signature of the `L²` wedge
pairing on `L²` harmonic two-forms. -/
theorem boundarySig_eq_l2Harmonic
    (C : CylindricalEnd (interiorOpens (n := 3) (M := K)) Y g (interiorOrientation o) h oY)
    (hE6 : HasL2HarmonicReps g (interiorOrientation o)) :
    boundarySignature o =
      (sigPos (LinearMap.BilinMap.toQuadraticMap
        (l2HarmonicWedgePairing g (interiorOrientation o))) : ℤ) -
        sigNeg (LinearMap.BilinMap.toQuadraticMap
          (l2HarmonicWedgePairing g (interiorOrientation o))) := by
  have hsurj : Function.Surjective C.l2HarmonicToImage := by
    rintro ⟨c, hc⟩
    obtain ⟨α, hα, hαc, rfl⟩ := (mem_compactSupportImage_iff c).mp hc
    obtain ⟨w, hw, β, hβ⟩ := hE6 α (closed_of_mem_cycles hα) hαc
    refine ⟨⟨w, hw⟩, Subtype.ext ?_⟩
    exact cycleClass_eq_of_sub_eq_d (mem_cycles_of_closed hw.1) hα β
      (by rw [hβ, add_sub_cancel_left])
  let e := LinearEquiv.ofBijective C.l2HarmonicToImage ⟨C.l2HarmonicToImage_injective, hsurj⟩
  have he : QuadraticMap.Equivalent
      (LinearMap.BilinMap.toQuadraticMap (l2HarmonicWedgePairing g (interiorOrientation o)))
      (LinearMap.BilinMap.toQuadraticMap (deRhamWedgeForm o)) :=
    ⟨{ toLinearEquiv := e
       map_app' := fun w => C.wedgeForm_l2HarmonicToImage w w }⟩
  rw [boundarySignature_eq_deRhamWedgeForm, ← he.sigPos_eq, ← he.sigNeg_eq]

/-- **Weak E6 implies E6** on `int K` with a cylindrical end: matching the wedge pairings against
compactly supported closed forms already forces `w - α` to be exact (nondegeneracy of the image
cup pairing). -/
theorem hasL2HarmonicReps_of_weak
    (C : CylindricalEnd (interiorOpens (n := 3) (M := K)) Y g (interiorOrientation o) h oY)
    (hweak : HasWeakL2HarmonicReps g (interiorOrientation o)) :
    HasL2HarmonicReps g (interiorOrientation o) := by
  intro α hα hαc
  obtain ⟨w, hw, hp⟩ := hweak α hα hαc
  obtain ⟨θ, hθ⟩ := C.compactSupport_of_l2Harmonic hw
  have h1 := mem_cycles_of_closed (exteriorDerivative_sub_d_eq_zero hw.1 θ)
  have h2 := mem_cycles_of_closed hα
  let a : compactSupportImage K := ⟨_, mem_compactSupportImage_of_compact _ h1 hθ⟩
  let b : compactSupportImage K := ⟨_, mem_compactSupportImage_of_compact α h2 hαc⟩
  have hab : a = b := by
    rw [← sub_eq_zero]
    refine (compactSupportImageEquiv K).map_eq_zero_iff.mp
      ((DeRham.boundaryImageCupPairing_two_nondegenerate o).2.2.1 _ fun y => ?_)
    obtain ⟨z, rfl⟩ := (compactSupportImageEquiv K).surjective y
    change deRhamWedgeForm o (a - b) z = 0
    obtain ⟨ζ, hζ, hζc, hz⟩ := (mem_compactSupportImage_iff z.1).mp z.2
    have hzz : z = ⟨_, mem_compactSupportImage_of_compact ζ hζ hζc⟩ := Subtype.ext hz.symm
    rw [hzz, map_sub, LinearMap.sub_apply, deRhamWedgeForm_apply o g _ _ _ _ hθ hζc,
      deRhamWedgeForm_apply o g _ _ _ _ hαc hζc, integral_sub_d_wedge g _ _ θ hζc,
      integral_d_wedge_eq_zero g _ θ (closed_of_mem_cycles hζ) hζc, sub_zero,
      hp ζ (closed_of_mem_cycles hζ) hζc, sub_self]
  have h0 : cocomplexCycleClass (deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := interiorOpens (n := 3) (M := K))) 2 ⟨_, Submodule.sub_mem _ h1 h2⟩ = 0 := by
    change cocomplexCycleClass (deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := interiorOpens (n := 3) (M := K))) 2 (⟨_, h1⟩ - ⟨_, h2⟩) = 0
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val hab
  obtain ⟨β, hβ⟩ := exists_eq_d_of_cycleClass_eq_zero _ h0
  refine ⟨w, hw, θ + β, ?_⟩
  rw [DifferentialForm.exteriorDerivative_add, ← hβ]
  abel

/-- **E7 (given weak E6).** -/
theorem boundarySig_eq_of_weakReps
    (C : CylindricalEnd (interiorOpens (n := 3) (M := K)) Y g (interiorOrientation o) h oY)
    (hweak : HasWeakL2HarmonicReps g (interiorOrientation o)) :
    boundarySignature o =
      (sigPos (LinearMap.BilinMap.toQuadraticMap
        (l2HarmonicWedgePairing g (interiorOrientation o))) : ℤ) -
        sigNeg (LinearMap.BilinMap.toQuadraticMap
          (l2HarmonicWedgePairing g (interiorOrientation o))) :=
  C.boundarySig_eq_l2Harmonic (C.hasL2HarmonicReps_of_weak hweak)

end CylindricalEnd

end SignatureEnd

end IndexTheory
