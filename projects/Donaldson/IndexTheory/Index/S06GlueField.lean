import IndexTheory.Index.S06GlueTransition
import Mathlib.Tactic.Linter

/-!
# S06 glue, step C′: the chart field and its transport along quotient transitions

Fix a positive phase chart `A : Data f g u ψ a` and a continuous kernel-orientation field `oK`
over `O ∩ equationFiber f g η`. At a parameter `v` of the chart whose representative
`x = parametrization A.chart ((0,0),η) v` lies in `O`, `chartField` is the orientation of the
chart's kernel `(derivative f g u ψ a).ker` obtained by
1. cancelling the orbit direction from `oK x` (Codex's `OrbitPhaseOrientation.orientation`,
   with the phase functional of `ψ`), which orients the phase kernel at `x`;
2. pulling back along Codex's tangent coordinates
   `PhaseFiberTangentCoordinates.tangentCoordinates` of the chart.

The basis of the phase kernel used in step 1 is the image of a fixed basis `bV` of the chart
kernel; the result does not depend on it (`orbitPhaseOrientation_basis_independent`).

Step C′ identifies the orientations in Codex's transition consumer (step A) with `chartField`:
- `source_eq_chartField`: the source orientation `c₁⁻¹ ox`;
- `target_eq_chartField`: the target orientation `c₂⁻¹ oy`, through the retarget cast of
  `targetCoordinates`.

`chartField_transition` combines A and C′: the derivative of the quotient chart transition
`eA.symm.trans eB` carries the field of `eA` to the field of `eB`.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.Index.S06GlueField
open Set Topology Bundle Module
open GivenKernelOrientationSection ContinuousPhysicalKernelOrientation
attribute [local instance] DifferentialGeometry.VectorBundle.orientationTopology
open scoped ContDiff
open RegularFiberQuotientPatch RegularFiberQuotientCompatibility PositivePhaseChartData
open SplitSubmersionLevelSet UniversalPhaseSlice4 RegularPhaseSlice CirclePhaseSlice
open PhaseEquationKernelOrder PhaseFiberTangentCoordinates PhaseFiberKernelTransport
open PhysicalNormalizationTransport PhysicalEquivariantDerivative

variable {P E F Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

section Generic
omit [CompleteSpace P] [InnerProductSpace ℂ E] [CompleteSpace E] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Codex's orbit-phase orientation does not depend on the basis of the phase kernel. -/
theorem orbitPhaseOrientation_basis_independent {X F' : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (A : X →L[ℝ] F') (L : X →L[ℝ] ℝ) (w : X) (hw : A w = 0) (hLw : L w ≠ 0)
    {ιK ιA : Type*} [Fintype ιK] [DecidableEq ιK] [Fintype ιA] [DecidableEq ιA]
    (b b' : Module.Basis ιK ℝ (A.prod L).ker) (σ : Fin 1 ⊕ ιK ≃ ιA)
    (o : Orientation ℝ A.ker ιA) :
    OrbitPhaseOrientation.orientation A L w hw hLw b σ o =
      OrbitPhaseOrientation.orientation A L w hw hLw b' σ o :=
  DifferentialGeometry.Topology.Manifold.splitInducedOrientation_basis_independent _ b b' σ _ o

end Generic

section Chart
omit [CompleteSpace P] [CompleteSpace E] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [CompleteSpace F]

variable {f : P × E → F} {g : P × E → Z} {u ψ : E} {a : P × E}

omit [IsScalarTower ℝ ℂ E] in
/-- Parametrized points of a positive phase chart solve the joined equation. -/
theorem joined_parametrization (A : Data f g u ψ a) (η : Z)
    {v : (derivative f g u ψ a).ker} (hv : v ∈ parameterDomain A.chart ((0,0),η)) :
    joined f g η (parametrization A.chart ((0,0),η) v) = 0 := by
  have h := parametrization_equation A.chart A.chart_eq ((0,0),η) hv
  exact Prod.ext (congrArg (fun y => y.1.1) h) (sub_eq_zero.mpr (congrArg Prod.snd h))

omit [IsScalarTower ℝ ℂ E] in
/-- Parametrized points of a positive phase chart lie on the `η`-fibre. -/
theorem parametrization_mem_fiber (A : Data f g u ψ a) (η : Z)
    {v : (derivative f g u ψ a).ker} (hv : v ∈ parameterDomain A.chart ((0,0),η)) :
    parametrization A.chart ((0,0),η) v ∈ equationFiber f g η := by
  have h := parametrization_equation A.chart A.chart_eq ((0,0),η) hv
  exact ⟨congrArg (fun y => y.1.1) h, congrArg Prod.snd h⟩

/-- The orbit vector at a parametrized point is transverse to the phase slice. -/
theorem phase_orbitVector_ne (A : Data f g u ψ a) (η : Z)
    {v : (derivative f g u ψ a).ker} (hv : v ∈ parameterDomain A.chart ((0,0),η)) :
    phaseFunctional (innerSL ℂ ψ)
      (orbitVector ((parametrization A.chart ((0,0),η) v).1,
        u + (parametrization A.chart ((0,0),η) v).2)) ≠ 0 := by
  rw [phaseFunctional_orbitVector]
  exact ne_of_gt (A.source_positive (A.chart.map_target hv))

/-- **The chart field.** The orientation of the kernel of the chart `A` at the parameter `v`,
induced from the kernel orientation `oK` at the representative `x_v ∈ O` by cancelling the
orbit direction and pulling back along Codex's tangent coordinates. -/
def chartField (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (A : Data f g u ψ a) (η : Z)
    (U : Circle →* (F × Z) ≃ₗᵢ[ℝ] (F × Z))
    (heq : ∀ (z : Circle) (x : P × E),
      joined f g η (UniversalCircle4.shiftCircle u z x) = U z (joined f g η x))
    (O : Set (P × E)) {n : ℕ}
    (oK : ∀ x : ↥(O ∩ equationFiber f g η),
      Orientation ℝ (fderiv ℝ (joined f g η) x.val).ker (Fin n))
    {ιK : Type*} [Fintype ιK] [DecidableEq ιK]
    (bV : Module.Basis ιK ℝ (derivative f g u ψ a).ker) (σ : Fin 1 ⊕ ιK ≃ Fin n)
    (v : (derivative f g u ψ a).ker) (hv : v ∈ parameterDomain A.chart ((0,0),η))
    (hxO : parametrization A.chart ((0,0),η) v ∈ O) :
    Orientation ℝ (derivative f g u ψ a).ker ιK :=
  Orientation.map ιK
    (tangentCoordinates f g hf hg u (innerSL ℂ ψ) A.chart A.chart_eq A.inverse_smooth η
      hv).symm.toLinearEquiv
    (OrbitPhaseOrientation.orientation
      (fderiv ℝ (joined f g η) (parametrization A.chart ((0,0),η) v))
      (phaseFunctional (innerSL ℂ ψ))
      (orbitVector ((parametrization A.chart ((0,0),η) v).1,
        u + (parametrization A.chart ((0,0),η) v).2))
      (orbit_tangent (joined f g η) u
        ((joined_contDiff f g hf hg η).differentiable (by simp) _)
        (joined_parametrization A η hv) U heq)
      (phase_orbitVector_ne A η hv)
      (bV.map (tangentCoordinates f g hf hg u (innerSL ℂ ψ) A.chart A.chart_eq A.inverse_smooth
        η hv).toLinearEquiv) σ
      (oK ⟨parametrization A.chart ((0,0),η) v, hxO, parametrization_mem_fiber A η hv⟩))

/-- The chart field depends only on the parameter. -/
theorem chartField_congr (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (A : Data f g u ψ a)
    (η : Z) (U : Circle →* (F × Z) ≃ₗᵢ[ℝ] (F × Z))
    (heq : ∀ (z : Circle) (x : P × E),
      joined f g η (UniversalCircle4.shiftCircle u z x) = U z (joined f g η x))
    (O : Set (P × E)) {n : ℕ}
    (oK : ∀ x : ↥(O ∩ equationFiber f g η),
      Orientation ℝ (fderiv ℝ (joined f g η) x.val).ker (Fin n))
    {ιK : Type*} [Fintype ιK] [DecidableEq ιK]
    (bV : Module.Basis ιK ℝ (derivative f g u ψ a).ker) (σ : Fin 1 ⊕ ιK ≃ Fin n)
    {v v' : (derivative f g u ψ a).ker} (h : v = v')
    (hv : v ∈ parameterDomain A.chart ((0,0),η)) (hxO : parametrization A.chart ((0,0),η) v ∈ O)
    (hv' : v' ∈ parameterDomain A.chart ((0,0),η))
    (hxO' : parametrization A.chart ((0,0),η) v' ∈ O) :
    chartField hf hg A η U heq O oK bV σ v hv hxO = chartField hf hg A η U heq O oK bV σ v' hv' hxO' := by
  subst h
  rfl

/-- **C′, source.** The source orientation `c₁⁻¹ ox` of Codex's transition consumer is the
chart field, for any basis of the phase kernel. -/
theorem source_eq_chartField (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (A : Data f g u ψ a)
    (η : Z) (U : Circle →* (F × Z) ≃ₗᵢ[ℝ] (F × Z))
    (heq : ∀ (z : Circle) (x : P × E),
      joined f g η (UniversalCircle4.shiftCircle u z x) = U z (joined f g η x))
    (O : Set (P × E)) {n : ℕ}
    (oK : ∀ x : ↥(O ∩ equationFiber f g η),
      Orientation ℝ (fderiv ℝ (joined f g η) x.val).ker (Fin n))
    {ιK : Type*} [Fintype ιK] [DecidableEq ιK]
    (bV : Module.Basis ιK ℝ (derivative f g u ψ a).ker) (σ : Fin 1 ⊕ ιK ≃ Fin n)
    {v : (derivative f g u ψ a).ker} (hv : v ∈ parameterDomain A.chart ((0,0),η))
    (hxO : parametrization A.chart ((0,0),η) v ∈ O)
    (hxS : parametrization A.chart ((0,0),η) v ∈ O ∩ equationFiber f g η)
    (hw : fderiv ℝ (joined f g η) (parametrization A.chart ((0,0),η) v)
      (orbitVector ((parametrization A.chart ((0,0),η) v).1,
        u + (parametrization A.chart ((0,0),η) v).2)) = 0)
    (hl : phaseFunctional (innerSL ℂ ψ)
      (orbitVector ((parametrization A.chart ((0,0),η) v).1,
        u + (parametrization A.chart ((0,0),η) v).2)) ≠ 0)
    (b : Module.Basis ιK ℝ ((fderiv ℝ (joined f g η) (parametrization A.chart ((0,0),η) v)).prod
      (phaseFunctional (innerSL ℂ ψ))).ker) :
    Orientation.map ιK
      (tangentCoordinates f g hf hg u (innerSL ℂ ψ) A.chart A.chart_eq A.inverse_smooth η
        hv).symm.toLinearEquiv
      (OrbitPhaseOrientation.orientation
        (fderiv ℝ (joined f g η) (parametrization A.chart ((0,0),η) v))
        (phaseFunctional (innerSL ℂ ψ))
        (orbitVector ((parametrization A.chart ((0,0),η) v).1,
          u + (parametrization A.chart ((0,0),η) v).2)) hw hl b σ
        (oK ⟨parametrization A.chart ((0,0),η) v, hxS⟩)) =
      chartField hf hg A η U heq O oK bV σ v hv hxO := by
  unfold chartField
  rw [orbitPhaseOrientation_basis_independent _ _ _ _ _ b]

end Chart

section Retarget
omit [CompleteSpace P] [CompleteSpace E] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [CompleteSpace F]

/-- The retarget cast of `targetCoordinates` is invisible to the induced orientation. -/
theorem map_retarget_orientation {K : Type*} [AddCommGroup K] [Module ℝ K]
    (f : P × E → F) (g : P × E → Z) (η : Z) (u : E) (ℓ : E →L[ℂ] ℂ)
    (S : Set (P × E)) {n : ℕ}
    (oK : ∀ x : ↥S, Orientation ℝ (fderiv ℝ (joined f g η) x.val).ker (Fin n))
    {ιK : Type*} [Fintype ιK] [DecidableEq ιK] (σ : Fin 1 ⊕ ιK ≃ Fin n)
    {x' y : P × E} (h : x' = y) (hx' : x' ∈ S) (hy : y ∈ S)
    (t : K ≃ₗ[ℝ] ((fderiv ℝ (joined f g η) x').prod (phaseFunctional ℓ)).ker)
    (hw' : fderiv ℝ (joined f g η) x' (orbitVector (x'.1, u + x'.2)) = 0)
    (hl' : phaseFunctional ℓ (orbitVector (x'.1, u + x'.2)) ≠ 0)
    (hw : fderiv ℝ (joined f g η) y (orbitVector (y.1, u + y.2)) = 0)
    (hl : phaseFunctional ℓ (orbitVector (y.1, u + y.2)) ≠ 0)
    (b'' : Module.Basis ιK ℝ ((fderiv ℝ (joined f g η) x').prod (phaseFunctional ℓ)).ker)
    (b' : Module.Basis ιK ℝ ((fderiv ℝ (joined f g η) y).prod (phaseFunctional ℓ)).ker) :
    Orientation.map ιK (t.trans (retarget f g η ℓ h).toLinearEquiv).symm
      (OrbitPhaseOrientation.orientation (fderiv ℝ (joined f g η) y) (phaseFunctional ℓ)
        (orbitVector (y.1, u + y.2)) hw hl b' σ (oK ⟨y, hy⟩)) =
      Orientation.map ιK t.symm
        (OrbitPhaseOrientation.orientation (fderiv ℝ (joined f g η) x') (phaseFunctional ℓ)
          (orbitVector (x'.1, u + x'.2)) hw' hl' b'' σ (oK ⟨x', hx'⟩)) := by
  subst h
  rw [orbitPhaseOrientation_basis_independent _ _ _ _ _ b' b'']
  congr 1

end Retarget

section Transition
omit [CompleteSpace P] [CompleteSpace E] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [CompleteSpace F]

/-- **Steps A and C′ combined.** On the whole overlap of two actual quotient charts, at every
point whose representative lies in `O`, the derivative of the quotient chart transition is a
linear equivalence carrying the chart field of `eA` to the chart field of `eB`. -/
theorem chartField_transition {V κ : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : P × E → F} {g : P × E → Z} {u ψ₁ ψ₂ : E} {a₁ a₂ : P × E}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (A : Data f g u ψ₁ a₁) (B : Data f g u ψ₂ a₂) (η : Z)
    (hS : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ equationFiber f g η ↔
      x ∈ equationFiber f g η)
    (act : MulAction Circle (equationFiber f g η))
    (ha : ∀ (z : Circle) (x : equationFiber f g η),
      (@SMul.smul Circle _ act.toSMul z x).val = UniversalCircle4.shiftCircle u z x.val)
    (eA : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
      (derivative f g u ψ₁ a₁).ker)
    (eB : OpenPartialHomeomorph (UniversalCircleQuotient4.orbitQuotient act)
      (derivative f g u ψ₂ a₂).ker)
    (hA : Spec A η act eA) (hB : Spec B η act eB)
    (U : Circle →* (F × Z) ≃ₗᵢ[ℝ] (F × Z))
    (heq : ∀ (z : Circle) (x : P × E),
      joined f g η (UniversalCircle4.shiftCircle u z x) = U z (joined f g η x))
    (O : Set (P × E))
    (hO : ∀ (z : Circle) x, x ∈ O ∩ equationFiber f g η →
      UniversalCircle4.shiftCircle u z x ∈ O)
    (ZK : VectorBundleCore ℝ ↥(O ∩ equationFiber f g η) V κ)
    (eK : ∀ x : ↥(O ∩ equationFiber f g η), V ≃L[ℝ] (fderiv ℝ (joined f g η) x.val).ker)
    (HK : ZK.TotalSpace ≃ₜ StabilizedKernelAtlas.ActualTotal
      (fun x : ↥(O ∩ equationFiber f g η) => fderiv ℝ (joined f g η) x.val))
    (hbase : ∀ z, (HK z).val.1 = z.1)
    (he : ∀ x w, (HK ⟨x,w⟩).val.2 = (eK x w : P × E))
    {n : ℕ} (hdim : Module.finrank ℝ V = n)
    (oK : ∀ x : ↥(O ∩ equationFiber f g η),
      Orientation ℝ (fderiv ℝ (joined f g η) x.val).ker (Fin n))
    (hoK : Continuous (sectionRay
      (fun x : ↥(O ∩ equationFiber f g η) => fderiv ℝ (joined f g η) x.val) ZK eK hdim oK))
    {ιK : Type*} [Fintype ιK] [DecidableEq ιK]
    (bA : Module.Basis ιK ℝ (derivative f g u ψ₁ a₁).ker)
    (bB : Module.Basis ιK ℝ (derivative f g u ψ₂ a₂).ker) (σ : Fin 1 ⊕ ιK ≃ Fin n)
    {v : (derivative f g u ψ₁ a₁).ker} (hvq : v ∈ (eA.symm.trans eB).source)
    (hv : v ∈ parameterDomain A.chart ((0,0),η))
    (hxO : parametrization A.chart ((0,0),η) v ∈ O) :
    ∃ T : (derivative f g u ψ₁ a₁).ker ≃L[ℝ] (derivative f g u ψ₂ a₂).ker,
      fderiv ℝ (eA.symm.trans eB) v = T.toContinuousLinearMap ∧
      ∃ (hv' : (eA.symm.trans eB) v ∈ parameterDomain B.chart ((0,0),η))
        (hxO' : parametrization B.chart ((0,0),η) ((eA.symm.trans eB) v) ∈ O),
        Orientation.map ιK T.toLinearEquiv (chartField hf hg A η U heq O oK bA σ v hv hxO) =
          chartField hf hg B η U heq O oK bB σ ((eA.symm.trans eB) v) hv' hxO' := by
  have hov : v ∈ PhaseFiberTransition.overlap u (innerSL ℂ ψ₂) A.chart B.chart η :=
    (exact_overlap A B η hS act ha eA eB hA hB) ▸ hvq
  have htr := exact_transition A B η hS act ha eA eB hA hB hvq
  have hmem := PhaseFiberTransition.transition_mem f g u (innerSL ℂ ψ₁) (innerSL ℂ ψ₂)
    A.chart B.chart A.chart_eq B.chart_eq η hS hov
  have hpar := PhaseFiberTransition.parametrization_transition f g u (innerSL ℂ ψ₁)
    (innerSL ℂ ψ₂) A.chart B.chart A.chart_eq B.chart_eq η hS hov
  have hxS : parametrization A.chart ((0,0),η) v ∈ O ∩ equationFiber f g η :=
    ⟨hxO, parametrization_mem_fiber A η hv⟩
  have hm : (innerSL ℂ ψ₂) (u + (parametrization A.chart ((0,0),η) v).2) ≠ 0 := hov.2.1
  have hyS : PhysicalPhaseTransition.normalize u (innerSL ℂ ψ₂)
      (parametrization A.chart ((0,0),η) v) ∈ O ∩ equationFiber f g η := by
    rw [PhysicalPhaseTransition.normalize_eq_shift u _ hm]
    exact ⟨hO _ _ hxS, (hS _ _).mpr hxS.2⟩
  have hx'S : parametrization B.chart ((0,0),η)
      (PhaseFiberTransition.transition u (innerSL ℂ ψ₂) (derivative f g u ψ₂ a₂)
        B.rightInverse B.comp_rightInverse A.chart η v) ∈ O ∩ equationFiber f g η := by
    rw [hpar]
    exact hyS
  have hv' : (eA.symm.trans eB) v ∈ parameterDomain B.chart ((0,0),η) := by
    rw [htr]
    exact hmem
  have hxO' : parametrization B.chart ((0,0),η) ((eA.symm.trans eB) v) ∈ O := by
    rw [htr]
    exact hx'S.1
  let c₁ := tangentCoordinates f g hf hg u (innerSL ℂ ψ₁) A.chart A.chart_eq A.inverse_smooth η hv
  let c₂ := targetCoordinates f g hf hg u (innerSL ℂ ψ₁) (innerSL ℂ ψ₂) A.chart B.chart
    A.chart_eq B.chart_eq B.inverse_smooth η hS hov
  let t := tangentCoordinates f g hf hg u (innerSL ℂ ψ₂) B.chart B.chart_eq B.inverse_smooth η hmem
  have hd := (joined_contDiff f g hf hg η).differentiable (by simp)
  obtain ⟨T, hT, hor⟩ := S06GlueTransition.transition_oriented_near hf hg A B η hS act ha eA eB
    hA hB U heq O hO ZK eK HK hbase he hdim oK hoK hvq hxO
    (bA.map c₁.toLinearEquiv) (bB.map c₂.toLinearEquiv) σ
  refine ⟨T, hT, hv', hxO', ?_⟩
  have h1 := source_eq_chartField hf hg A η U heq O oK bA σ hv hxO hxS
    (orbit_tangent (joined f g η) u (hd _) (joined_parametrization A η hv) U heq)
    (phase_orbitVector_ne A η hv) (bA.map c₁.toLinearEquiv)
  have h3 := map_retarget_orientation f g η u (innerSL ℂ ψ₂) (O ∩ equationFiber f g η) oK σ
    hpar hx'S hyS t.toLinearEquiv
    (orbit_tangent (joined f g η) u (hd _) (joined_parametrization B η hmem) U heq)
    (phase_orbitVector_ne B η hmem)
    (orbit_tangent (joined f g η) u (hd _)
      (by rw [← hpar]; exact joined_parametrization B η hmem) U heq)
    (by
      rw [phaseFunctional_orbitVector]
      exact ne_of_gt (normalized_positive u (innerSL ℂ ψ₂) hm).2)
    (bB.map t.toLinearEquiv) (bB.map c₂.toLinearEquiv)
  have h4 := chartField_congr hf hg B η U heq O oK bB σ htr.symm hmem hx'S.1 hv' hxO'
  rw [← h1]
  refine (hor.trans ?_).trans h4
  exact h3

end Transition

end IndexTheory.Index.S06GlueField

#lint- only unusedArguments simpNF checkType synTaut
