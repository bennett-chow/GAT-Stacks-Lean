import IndexTheory.Index.RegularPhaseSlice
import IndexTheory.Index.EquivariantRadialRegularity
import Mathlib.Tactic.Linter

/-! Genuine split coordinates for equation, phase, and kernel radius.
The strongest endpoint constructs nearby equation right inverses from the actual inverse chart; only the initial split derivative is supplied.
Orbit tangency and zero radial derivative on the orbit are derived from actual
Circle identities. The final IFT consumer constructs its radial tangent internally.
No global quotient, boundary orientation, or SW specialization is asserted. -/
noncomputable section
namespace IndexTheory.Index.EquivariantRadiusPhaseChart
open Set Filter Topology Metric
open RegularPhaseSlice EquivariantRadialRegularity EquivariantImplicitGraph
open SplitSubmersionLevelSet
open scoped ContDiff

section Linear
variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Remove the phase component using the actual orbit direction. -/
def phaseCorrected (L : X →L[ℝ] ℝ) (o w : X) : X := w - (L w / L o) • o

/-- Phase correction preserves the equation kernel and the radial derivative. -/
theorem phaseCorrected_identities (D : X →L[ℝ] F) (L h : X →L[ℝ] ℝ)
    (o w : X) (hDo : D o = 0) (hDw : D w = 0) (hLo : L o ≠ 0)
    (hho : h o = 0) :
    D (phaseCorrected L o w) = 0 ∧ L (phaseCorrected L o w) = 0 ∧
      h (phaseCorrected L o w) = h w := by
  refine ⟨?_,?_,?_⟩
  · simp [phaseCorrected, hDo, hDw]
  · simp [phaseCorrected, div_mul_cancel₀ _ hLo]
  · simp [phaseCorrected, hho]

/-- An explicit bounded right inverse of the genuine three-component derivative. -/
def tripleRightInverse (R : F →L[ℝ] X) (L h : X →L[ℝ] ℝ) (o w : X) :
    ((F × ℝ) × ℝ) →L[ℝ] X :=
  jointRightInverse (jointRightInverse R L o) h (phaseCorrected L o w)

theorem triple_comp_rightInverse (D : X →L[ℝ] F) (R : F →L[ℝ] X)
    (hR : D.comp R = ContinuousLinearMap.id ℝ F) (L h : X →L[ℝ] ℝ)
    (o w : X) (hDo : D o = 0) (hDw : D w = 0) (hLo : L o ≠ 0)
    (hho : h o = 0) (hhw : h w ≠ 0) :
    ((D.prod L).prod h).comp (tripleRightInverse R L h o w) =
      ContinuousLinearMap.id ℝ ((F × ℝ) × ℝ) := by
  have hc := phaseCorrected_identities D L h o w hDo hDw hLo hho
  exact joint_comp_rightInverse (D.prod L) (jointRightInverse R L o)
    (joint_comp_rightInverse D R hR L o hDo hLo) h (phaseCorrected L o w)
    (Prod.ext hc.1 hc.2.1) (hc.2.2.trans_ne hhw)
end Linear

section PointwiseSplit
variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiate the actual inverse coordinate map in an equation direction. -/
def chartEquationRightInverse {D : X →L[ℝ] F}
    (e : OpenPartialHomeomorph X (D.ker × F)) (x : X) : F →L[ℝ] X :=
  (fderiv ℝ e.symm (e x)).comp (ContinuousLinearMap.inr ℝ D.ker F)

/-- The smooth inverse of an actual equation chart supplies nearby equation
splits. This uses the chart identity and chain rule, not an assumed nearby
surjectivity statement. -/
theorem chartEquationRightInverse_spec {D : X →L[ℝ] F} {R : F →L[ℝ] X}
    {hR : D.comp R = ContinuousLinearMap.id ℝ F} {f : X → F}
    (e : OpenPartialHomeomorph X (D.ker × F))
    (he : (e : X → D.ker × F) = coordinateMap D R hR f)
    (hei : ContDiffOn ℝ ∞ e.symm e.target) {x : X} (hx : x ∈ e.source)
    (hf : DifferentiableAt ℝ f x) :
    (fderiv ℝ f x).comp (chartEquationRightInverse e x) = ContinuousLinearMap.id ℝ F := by
  have hex : e x ∈ e.target := e.map_source hx
  have hinv : DifferentiableAt ℝ e.symm (e x) :=
    (hei.contDiffAt (e.open_target.mem_nhds hex)).differentiableAt (by simp)
  have hfd : HasFDerivAt f (fderiv ℝ f x) (e.symm (e x)) :=
    (e.left_inv hx).symm ▸ hf.hasFDerivAt
  have hcomp := hfd.comp (e x) hinv.hasFDerivAt
  have hloc : (fun z : D.ker × F => f (e.symm z)) =ᶠ[𝓝 (e x)] Prod.snd := by
    filter_upwards [e.open_target.mem_nhds hex] with z hz
    have hh := congrArg Prod.snd (e.right_inv hz)
    rw [he] at hh
    exact hh
  have hsnd : HasFDerivAt (fun z : D.ker × F => f (e.symm z))
      (ContinuousLinearMap.snd ℝ D.ker F) (e x) :=
    (ContinuousLinearMap.snd ℝ D.ker F).hasFDerivAt.congr_of_eventuallyEq hloc
  have hd := hcomp.unique hsnd
  apply ContinuousLinearMap.ext
  intro y
  exact congrArg (fun T : (D.ker × F) →L[ℝ] F => T (0,y)) hd
end PointwiseSplit

section Configuration
variable {A E F K H : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Differentiating an actual invariant scalar function annihilates the actual orbit. -/
theorem invariant_derivative_orbit_zero {r : A × E → ℝ} {x : A × E}
    (hr : DifferentiableAt ℝ r x)
    (hinv : ∀ (z : Circle) y, r (y.1, (z : ℂ) • y.2) = r y) :
    fderiv ℝ r x (orbitVector x) = 0 := by
  have hc : (x.1,(Circle.exp (0 : ℝ) : ℂ) • x.2) = x := by simp
  have hd : HasFDerivAt r (fderiv ℝ r x) (x.1,(Circle.exp (0 : ℝ) : ℂ) • x.2) :=
    hc.symm ▸ hr.hasFDerivAt
  have ht := hd.comp_hasDerivAt 0 (hasDerivAt_orbit x)
  have he : (fun t : ℝ => r (x.1,(Circle.exp t : ℂ) • x.2)) = fun _ => r x := by
    funext t
    exact hinv (Circle.exp t) x
  change HasDerivAt (fun t : ℝ => r (x.1,(Circle.exp t : ℂ) • x.2)) _ _ at ht
  rw [he] at ht
  exact ht.unique (hasDerivAt_const 0 (r x))

/-- The last coordinate is the signed kernel-radius excess. -/
def radiusPhaseEquation (f : A × E → F) (ℓ : E →L[ℂ] ℂ)
    (P : (A × E) →L[ℝ] K) (r : ℝ) (x : A × E) : (F × ℝ) × ℝ :=
  ((f x, phaseFunctional ℓ x), radiusSq P x - r)

theorem radiusPhaseEquation_fderiv {f : A × E → F} (ℓ : E →L[ℂ] ℂ)
    (P : (A × E) →L[ℝ] K) (e : K ≃ₗᵢ[ℝ] H) (r : ℝ) {x : A × E}
    (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (radiusPhaseEquation f ℓ P r) x =
      ((fderiv ℝ f x).prod (phaseFunctional ℓ)).prod (fderiv ℝ (radiusSq P) x) := by
  exact ((hf.hasFDerivAt.prodMk (phaseFunctional ℓ).hasFDerivAt).prodMk
    (((contDiff_radiusSq e P).differentiable (by simp)).differentiableAt.hasFDerivAt.sub_const r)).fderiv

/-- An actual radial tangent and the differentiated Circle identities produce
full split regularity of equation, phase, and kernel radius. -/
theorem radiusPhaseEquation_split {f : A × E → F} (ℓ : E →L[ℂ] ℂ)
    (P : (A × E) →L[ℝ] K) (e : K ≃ₗᵢ[ℝ] H) (r : ℝ) {x : A × E}
    (hf : DifferentiableAt ℝ f x) (hx : f x = 0) (hpos : 0 < (ℓ x.2).re)
    (R : F →L[ℝ] A × E) (hR : (fderiv ℝ f x).comp R = ContinuousLinearMap.id ℝ F)
    (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (heq : ∀ (z : Circle) y, f (y.1, (z : ℂ) • y.2) = V z (f y))
    (hinv : ∀ (z : Circle) y, radiusSq P (y.1, (z : ℂ) • y.2) = radiusSq P y)
    (w : A × E) (hw : fderiv ℝ f x w = 0)
    (hwr : fderiv ℝ (radiusSq P) x w ≠ 0) :
    (fderiv ℝ (radiusPhaseEquation f ℓ P r) x).comp
      (tripleRightInverse R (phaseFunctional ℓ) (fderiv ℝ (radiusSq P) x)
        (orbitVector x) w) = ContinuousLinearMap.id ℝ ((F × ℝ) × ℝ) := by
  rw [radiusPhaseEquation_fderiv ℓ P e r hf]
  apply triple_comp_rightInverse _ R hR
  · exact orbitVector_mem_derivative_kernel hf hx V heq
  · exact hw
  · rw [phaseFunctional_orbitVector]
    exact ne_of_gt hpos
  · exact invariant_derivative_orbit_zero
      (((contDiff_radiusSq e P).differentiable (by simp)).differentiableAt) hinv
  · exact hwr

/-- Genuine smooth coordinates on an open positive-phase neighborhood. Equation,
phase and signed radius are literal coordinates, not an assumed collar. -/
theorem exists_radius_phase_chart [CompleteSpace A] [CompleteSpace E]
    {f : A × E → F} {s : Set (A × E)} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (ℓ : E →L[ℂ] ℂ) (P : (A × E) →L[ℝ] K) (eK : K ≃ₗᵢ[ℝ] H)
    (r : ℝ) {x : A × E} (hxs : x ∈ s) (hx : f x = 0)
    (hpos : 0 < (ℓ x.2).re)
    (R : F →L[ℝ] A × E) (hR : (fderiv ℝ f x).comp R = ContinuousLinearMap.id ℝ F)
    (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (heq : ∀ (z : Circle) y, f (y.1, (z : ℂ) • y.2) = V z (f y))
    (hinv : ∀ (z : Circle) y, radiusSq P (y.1, (z : ℂ) • y.2) = radiusSq P y)
    (w : A × E) (hw : fderiv ℝ f x w = 0)
    (hwr : fderiv ℝ (radiusSq P) x w ≠ 0) :
    let G := radiusPhaseEquation f ℓ P r
    let D := fderiv ℝ G x
    let B := tripleRightInverse R (phaseFunctional ℓ) (fderiv ℝ (radiusSq P) x)
      (orbitVector x) w
    ∃ hB : D.comp B = ContinuousLinearMap.id ℝ ((F × ℝ) × ℝ),
      ∃ e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ)),
        (e : (A × E) → D.ker × ((F × ℝ) × ℝ)) = coordinateMap D B hB G ∧
        x ∈ e.source ∧ e.source ⊆ {y ∈ s | 0 < (ℓ y.2).re} ∧
        ContDiffOn ℝ ∞ e.symm e.target := by
  dsimp only
  have hfd : DifferentiableAt ℝ f x :=
    (hf.contDiffAt (hs.mem_nhds hxs)).differentiableAt (by simp)
  have hB := radiusPhaseEquation_split ℓ P eK r hfd hx hpos R hR V heq hinv w hw hwr
  let t : Set (A × E) := {y ∈ s | 0 < (ℓ y.2).re}
  have ht : IsOpen t := hs.inter (isOpen_lt continuous_const
    (Complex.continuous_re.comp (ℓ.continuous.comp continuous_snd)))
  have hG : ContDiffOn ℝ ∞ (radiusPhaseEquation f ℓ P r) t :=
    ((hf.mono (fun _ hy => hy.1)).prodMk (phaseFunctional ℓ).contDiff.contDiffOn).prodMk
      (((contDiff_radiusSq eK P).sub contDiff_const).contDiffOn)
  obtain ⟨e,he,hxe,hes,hei⟩ :=
    exists_smooth_coordinateChart ht hG (show x ∈ t from ⟨hxs,hpos⟩) _ hB
  exact ⟨hB,e,he,hxe,hes,hei⟩
/-- End-to-end producer: the initial equivariant IFT constructs the graph and
radial tangent; at every nonzero parameter with a positive phase functional,
a supplied pointwise equation split constructs the actual triple chart.
Only that pointwise equation split is still an analytic regularity input. -/
theorem exists_IFT_radius_phase_charts [CompleteSpace A] [CompleteSpace E]
    {f : A × E → F} (eK : (fderiv ℝ f 0).ker ≃ₗᵢ[ℝ] H)
    {s : Set (A × E)} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (h0 : (0 : A × E) ∈ s) (hf0 : f 0 = 0)
    (R0 : F →L[ℝ] A × E)
    (hR0 : (fderiv ℝ f 0).comp R0 = ContinuousLinearMap.id ℝ F)
    (U : Circle →* (A × E) ≃ₗᵢ[ℝ] (A × E)) (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (hU : ∀ (z : Circle) x, U z x = (x.1, (z : ℂ) • x.2))
    (heq : ∀ z x, f (U z x) = V z (f x))
    (hReq : ∀ z y, R0 (V z y) = U z (R0 y)) :
    let D0 := fderiv ℝ f 0
    let P := kernelProjection D0 R0 hR0
    ∃ ε : ℝ, 0 < ε ∧ ∃ φ : D0.ker → A × E,
      ContDiffOn ℝ ∞ φ (ball 0 ε) ∧ φ 0 = 0 ∧
      (∀ v ∈ ball 0 ε, φ v ∈ s ∧ f (φ v) = 0 ∧ P (φ v) = v) ∧
      ∀ v ∈ ball 0 ε, v ≠ 0 → ∀ ℓ : E →L[ℂ] ℂ, 0 < (ℓ (φ v).2).re →
      ∀ R : F →L[ℝ] A × E,
        (fderiv ℝ f (φ v)).comp R = ContinuousLinearMap.id ℝ F →
      let G := radiusPhaseEquation f ℓ P (‖v‖ ^ 2)
      let D := fderiv ℝ G (φ v)
      ∃ B : ((F × ℝ) × ℝ) →L[ℝ] A × E,
        ∃ hB : D.comp B = ContinuousLinearMap.id ℝ ((F × ℝ) × ℝ),
        ∃ e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ)),
          (e : (A × E) → D.ker × ((F × ℝ) × ℝ)) = coordinateMap D B hB G ∧
          φ v ∈ e.source ∧ e.source ⊆ {y ∈ s | 0 < (ℓ y.2).re} ∧
          ContDiffOn ℝ ∞ e.symm e.target := by
  dsimp only
  let D0 := fderiv ℝ f 0
  let P := kernelProjection D0 R0 hR0
  have hfd0 : DifferentiableAt ℝ f 0 :=
    (hf.contDiffAt (hs.mem_nhds h0)).differentiableAt (by simp)
  have hD0 := fderiv_equivariant_at_zero hfd0 U V heq
  have hinv : ∀ (z : Circle) y, radiusSq P (y.1, (z : ℂ) • y.2) = radiusSq P y := by
    intro z y
    unfold radiusSq
    rw [← hU z y, kernelProjection_equivariant D0 R0 hR0 U V hD0 hReq,
      LinearIsometry.norm_map]
  have hEq : ∀ (z : Circle) y, f (y.1, (z : ℂ) • y.2) = V z (f y) := by
    intro z y
    rw [← hU z y]
    exact heq z y
  obtain ⟨ε,hε,δ,hδ,φ,hsm,hφ0,hdφ,hval,hrec,hφeq,hreg⟩ :=
    exists_regular_equivariant_parametrization eK hs hf h0 hf0 R0 hR0 U V heq hReq
  refine ⟨ε,hε,φ,hsm,hφ0,(fun v hv => ⟨(hval v hv).1,(hval v hv).2.2⟩),?_⟩
  intro v hv hv0 ℓ hpos R hR
  let w := fderiv ℝ φ v v
  have hw : fderiv ℝ f (φ v) w = 0 :=
    congrArg (fun T : D0.ker →L[ℝ] F => T v) (hreg v hv).1
  have hwr : fderiv ℝ (radiusSq P) (φ v) w ≠ 0 := by
    rw [(hreg v hv).2.2.1]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (norm_ne_zero_iff.mpr hv0))
  obtain ⟨hB,e,he,hxe,hes,hei⟩ := exists_radius_phase_chart hs hf ℓ P eK (‖v‖ ^ 2)
    (hval v hv).1 (hval v hv).2.2.1 hpos R hR V hEq hinv w hw hwr
  exact ⟨_,hB,e,he,hxe,hes,hei⟩

/-- Strong end-to-end version: nearby equation right inverses are also
constructed from an actual inverse chart. Only the INITIAL split derivative
and equivariant splitting are supplied; no graph, radial, phase, or nearby
regularity conclusion is assumed. -/
theorem exists_IFT_radius_phase_charts_of_initial_split [CompleteSpace A] [CompleteSpace E]
    {f : A × E → F} (eK : (fderiv ℝ f 0).ker ≃ₗᵢ[ℝ] H)
    {s : Set (A × E)} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (h0 : (0 : A × E) ∈ s) (hf0 : f 0 = 0)
    (R0 : F →L[ℝ] A × E)
    (hR0 : (fderiv ℝ f 0).comp R0 = ContinuousLinearMap.id ℝ F)
    (U : Circle →* (A × E) ≃ₗᵢ[ℝ] (A × E)) (V : Circle →* F ≃ₗᵢ[ℝ] F)
    (hU : ∀ (z : Circle) x, U z x = (x.1, (z : ℂ) • x.2))
    (heq : ∀ z x, f (U z x) = V z (f x))
    (hReq : ∀ z y, R0 (V z y) = U z (R0 y)) :
    let D0 := fderiv ℝ f 0
    let P := kernelProjection D0 R0 hR0
    ∃ ε : ℝ, 0 < ε ∧ ∃ φ : D0.ker → A × E,
      ContDiffOn ℝ ∞ φ (ball 0 ε) ∧ φ 0 = 0 ∧
      (∀ v ∈ ball 0 ε, φ v ∈ s ∧ f (φ v) = 0 ∧ P (φ v) = v) ∧
      ∀ v ∈ ball 0 ε, v ≠ 0 → ∀ ℓ : E →L[ℂ] ℂ, 0 < (ℓ (φ v).2).re →
      let G := radiusPhaseEquation f ℓ P (‖v‖ ^ 2)
      let D := fderiv ℝ G (φ v)
      ∃ B : ((F × ℝ) × ℝ) →L[ℝ] A × E,
        ∃ hB : D.comp B = ContinuousLinearMap.id ℝ ((F × ℝ) × ℝ),
        ∃ e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ)),
          (e : (A × E) → D.ker × ((F × ℝ) × ℝ)) = coordinateMap D B hB G ∧
          φ v ∈ e.source ∧ e.source ⊆ {y ∈ s | 0 < (ℓ y.2).re} ∧
          ContDiffOn ℝ ∞ e.symm e.target := by
  dsimp only
  obtain ⟨e0,he0,h0e,he0s,hei0⟩ := exists_smooth_coordinateChart hs hf h0 R0 hR0
  obtain ⟨ε,hε,φ,hsm,hφ0,hval,hchart⟩ := exists_IFT_radius_phase_charts eK
    e0.open_source (hf.mono he0s) h0e hf0 R0 hR0 U V hU heq hReq
  refine ⟨ε,hε,φ,hsm,hφ0,(fun v hv => ⟨he0s (hval v hv).1,(hval v hv).2⟩),?_⟩
  intro v hv hv0 ℓ hpos
  have hfd : DifferentiableAt ℝ f (φ v) :=
    (hf.contDiffAt (hs.mem_nhds (he0s (hval v hv).1))).differentiableAt (by simp)
  have hR := chartEquationRightInverse_spec e0 he0 hei0 (hval v hv).1 hfd
  obtain ⟨B,hB,e,he,hxe,hes,hei⟩ :=
    hchart v hv hv0 ℓ hpos (chartEquationRightInverse e0 (φ v)) hR
  exact ⟨B,hB,e,he,hxe,(fun y hy => ⟨he0s (hes hy).1,(hes hy).2⟩),hei⟩

/-- The genuine inverse chart restricted to equation zero and phase zero,
while retaining the signed radius as a free real coordinate. -/
def radiusParametrization {D : (A × E) →L[ℝ] ((F × ℝ) × ℝ)}
    (e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ)))
    (p : D.ker × ℝ) : A × E := e.symm (p.1, ((0,0),p.2))

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
/-- This parametrization is smooth on its ACTUAL open parameter domain. -/
theorem contDiffOn_radiusParametrization {D : (A × E) →L[ℝ] ((F × ℝ) × ℝ)}
    (e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ)))
    (hei : ContDiffOn ℝ ∞ e.symm e.target) :
    ContDiffOn ℝ ∞ (radiusParametrization e)
      {p : D.ker × ℝ | (p.1, ((0,0),p.2)) ∈ e.target} :=
  hei.comp ((contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn)
    (fun _ hp => hp)

/-- Equation, phase and radius are the literal inverse-chart coordinates. -/
theorem radiusParametrization_coordinates {f : A × E → F} {ℓ : E →L[ℂ] ℂ}
    {P : (A × E) →L[ℝ] K} {r : ℝ} {D : (A × E) →L[ℝ] ((F × ℝ) × ℝ)}
    {B : ((F × ℝ) × ℝ) →L[ℝ] A × E} {hB : D.comp B = ContinuousLinearMap.id ℝ _}
    (e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ)))
    (he : (e : (A × E) → D.ker × ((F × ℝ) × ℝ)) =
      coordinateMap D B hB (radiusPhaseEquation f ℓ P r))
    {p : D.ker × ℝ} (hp : (p.1,((0,0),p.2)) ∈ e.target) :
    kernelProjection D B hB (radiusParametrization e p) = p.1 ∧
      f (radiusParametrization e p) = 0 ∧
      phaseFunctional ℓ (radiusParametrization e p) = 0 ∧
      radiusSq P (radiusParametrization e p) - r = p.2 := by
  have hh := e.right_inv hp
  rw [he] at hh
  exact ⟨congrArg Prod.fst hh, congrArg (fun q => q.2.1.1) hh,
    congrArg (fun q => q.2.1.2) hh, congrArg (fun q => q.2.2) hh⟩

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
/-- The halfspace parameter domain is relatively open in the literal
closed halfspace, without requiring finite dimensionality. -/
theorem isOpen_radiusHalfspaceDomain {D : (A × E) →L[ℝ] ((F × ℝ) × ℝ)}
    (e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ))) :
    IsOpen {p : {p : D.ker × ℝ // 0 ≤ p.2} |
      (p.val.1,((0,0),p.val.2)) ∈ e.target} :=
  e.open_target.preimage
    (continuous_subtype_val.fst.prodMk (continuous_const.prodMk continuous_subtype_val.snd))

/-- An honest local halfspace homeomorphism. Its target is relatively open in
`ker D × [0,∞)`; its inverse extends smoothly to the displayed open ambient
parameter domain. This does not supply a global manifold-with-boundary atlas. -/
def radiusHalfspaceHomeomorph {f : A × E → F} {ℓ : E →L[ℂ] ℂ}
    {P : (A × E) →L[ℝ] K} {r : ℝ} {D : (A × E) →L[ℝ] ((F × ℝ) × ℝ)}
    {B : ((F × ℝ) × ℝ) →L[ℝ] A × E} {hB : D.comp B = ContinuousLinearMap.id ℝ _}
    (e : OpenPartialHomeomorph (A × E) (D.ker × ((F × ℝ) × ℝ)))
    (he : (e : (A × E) → D.ker × ((F × ℝ) × ℝ)) =
      coordinateMap D B hB (radiusPhaseEquation f ℓ P r)) :
    {x : A × E // x ∈ e.source ∧ f x = 0 ∧ phaseFunctional ℓ x = 0 ∧ r ≤ radiusSq P x} ≃ₜ
      {p : D.ker × ℝ // (p.1,((0,0),p.2)) ∈ e.target ∧ 0 ≤ p.2} := by
  refine {
    toFun := fun x => ⟨(kernelProjection D B hB x, radiusSq P x - r),?_,sub_nonneg.mpr x.property.2.2.2⟩
    invFun := fun p => ⟨radiusParametrization e p, e.map_target p.property.1,
      (radiusParametrization_coordinates e he p.property.1).2.1,
      (radiusParametrization_coordinates e he p.property.1).2.2.1, ?_⟩
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · have hh := e.map_source x.property.1
    rw [he] at hh
    simpa only [coordinateMap, radiusPhaseEquation, x.property.2.1, x.property.2.2.1] using hh
  · have hh := (radiusParametrization_coordinates e he p.property.1).2.2.2
    exact sub_nonneg.mp (hh.symm ▸ p.property.2)
  · intro x
    apply Subtype.ext
    have hh := e.left_inv x.property.1
    rw [he] at hh
    simpa only [radiusParametrization, coordinateMap, radiusPhaseEquation,
      x.property.2.1, x.property.2.2.1] using hh
  · intro p
    apply Subtype.ext
    exact Prod.ext (radiusParametrization_coordinates e he p.property.1).1
      (radiusParametrization_coordinates e he p.property.1).2.2.2
  · exact (((kernelProjection D B hB).continuous.comp continuous_subtype_val).prodMk
      (((P.continuous.comp continuous_subtype_val).norm.pow 2).sub continuous_const)).subtype_mk _
  · exact (e.symm.continuousOn.comp_continuous
      (continuous_subtype_val.fst.prodMk (continuous_const.prodMk continuous_subtype_val.snd))
      (fun p => p.property.1)).subtype_mk _

end Configuration
end IndexTheory.Index.EquivariantRadiusPhaseChart
#lint- only unusedArguments simpNF synTaut
