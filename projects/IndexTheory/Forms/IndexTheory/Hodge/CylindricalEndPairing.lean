import IndexTheory.Hodge.CylindricalEndCompactSupport
import IndexTheory.Geometry.OddSignatureKernelBetti3
import IndexTheory.Geometry.MetricFormCauchySchwarz
import IndexTheory.Geometry.MetricFormPairing
import IndexTheory.Integration.ClosedStokes
import IndexTheory.Integration.TopFormDensityAlgebra
import IndexTheory.Integration.MetricFormL2Pairing
import IndexTheory.Integration.VolumeFormNaturality
import IndexTheory.Integration.ProductVolume4
import IndexTheory.Geometry.CollarCartan
import IndexTheory.Geometry.CollarProductStar
import IndexTheory.Algebra.OneThreeWedge
import IndexTheory.Geometry.HodgeLaplacianOneForm4
import IndexTheory.Analysis.TimeDependentFormL2
import DifferentialGeometry.Tensor.Exterior.Leibniz
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Support

/-!
# The wedge pairing of `L²` harmonic two-forms on a manifold with a cylindrical end (E4, E5)

For a cylindrical end `e : Y × ℝ → U` (`CylindricalEnd`) and `L²` harmonic two-forms `η`, `w`
on `U`:

* `Collar.coexactPrimitive3`, `Collar.abs_integralTopForm_wedge_two_one_le`: on the closed
  three-manifold `Y`, a closed two-form `α` orthogonal to the harmonic forms is `dσ` with
  `‖σ‖² ≤ ‖G‖ ‖α‖²`, and `|∫_Y α ∧ θ| ≤ (‖G‖ ‖α‖² + ‖dθ‖²) / 2`;
* `integralTopForm_d_eq_zero_of_isCompact`: Stokes for compactly supported forms;
* `CylindricalEnd.integralTopForm_end`: Fubini on the end `e(Y × (0, ∞))`;
* `CylindricalEnd.endCutoff`, `CylindricalEnd.integral_endCutoff_mul`: the cut-off
  `ψ_T = endRamp (u - T)` and the identity `∫ ψ_T dτ = -∫ R_T'(u) ∫_Y (e^*τ)|_u du`;
* `CylindricalEnd.integral_wedge_d_eq_zero` (tail lemma): if `w - dθ` is compactly supported,
  then `∫_U η ∧ dθ = 0`;
* `CylindricalEnd.integral_wedge_eq_of_cpt` (E4): then
  `∫_U η ∧ w = ∫_U (η - dθ') ∧ (w - dθ)` for every one-form `θ'`;
* `CylindricalEnd.l2Harmonic_eq_zero_of_exact` (E5): an `L²` harmonic two-form `w = dβ` with
  `β` a smooth one-form vanishes, so `L²` harmonic two-forms inject into de Rham cohomology.
-/

noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm MeasureTheory
open DifferentialGeometry.Integral.Measure IndexTheory.Analysis
open scoped Manifold ContDiff

namespace IndexTheory

namespace Collar

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]

theorem norm_twoFormCurvatureGreen_apply_le (h : SmoothRiemannianMetric (𝓡 3) Y)
    (x : (tensorL2AlternatingProjection h 2).range) :
    ‖twoFormCurvatureGreen h x‖ ≤ ‖twoFormCurvatureGreen h‖ * ‖x‖ :=
  (twoFormCurvatureGreen h).le_opNorm x

/-- **The coexact primitive.** A closed two-form `α` on a closed oriented Riemannian
three-manifold which is `L²`-orthogonal to the harmonic two-forms is `d σ` for
`σ = δ G α`, and `‖σ‖² ≤ ‖G‖ ‖α‖²`. -/
theorem coexactPrimitive3 (h : SmoothRiemannianMetric (𝓡 3) Y) (o : ManifoldOrientation (𝓡 3) Y 3)
    {α : DifferentialForm (𝓡 3) Y 2} (hα : exteriorDerivative α = 0)
    (horth : ∀ β : DifferentialForm (𝓡 3) Y 2, metricHodgeLaplacian3Two h o β = 0 →
      metricFormL2Inner h α β = 0) :
    And (α = exteriorDerivative (metricCodifferential3Two h o (smoothTwoFormCurvatureGreen h α)))
      (metricFormL2Inner h (metricCodifferential3Two h o (smoothTwoFormCurvatureGreen h α))
          (metricCodifferential3Two h o (smoothTwoFormCurvatureGreen h α)) ≤
        ‖twoFormCurvatureGreen h‖ * metricFormL2Inner h α α) := by
  set p := smoothTwoFormCurvatureKernelProjection h α with hp
  have hph := metricHodgeLaplacian3Two_smoothProjection h o α
  have hp0 : p = 0 := by
    have h1 := horth p hph
    obtain ⟨hd, hδ⟩ := (metricHodgeLaplacian3Two_eq_zero_iff h o p).mp hph
    have h2 := metricHodgeLaplacian3Two_pairing h o (smoothTwoFormCurvatureGreen h α) p
    rw [metricHodgeLaplacian3Two_smoothGreen, hd, hδ, metricFormL2Inner_zero_right,
      metricFormL2Inner_zero_right, add_zero, ← hp] at h2
    have h3 : metricFormL2Inner h p p = 0 := by
      have h4 : metricFormL2Inner h (α - p) p =
          metricFormL2Inner h α p - metricFormL2Inner h p p := by
        rw [sub_eq_add_neg, metricFormL2Inner_add_left, ← neg_one_smul ℝ p,
          metricFormL2Inner_smul_left]
        ring
      rw [h4, h1] at h2
      linarith
    exact (metricFormL2Inner_self_eq_zero h p).mp h3
  refine ⟨?_, ?_⟩
  · have := closed_twoForm_sub_projection_eq_exteriorDerivative3 h o α hα
    rw [← hp, hp0, sub_zero] at this
    exact this
  · set G := smoothTwoFormCurvatureGreen h α
    have hpair := metricHodgeLaplacian3Two_pairing h o G G
    rw [metricHodgeLaplacian3Two_smoothGreen, ← hp, hp0, sub_zero] at hpair
    have hdd := metricFormL2Inner_self_nonneg h (exteriorDerivative G)
    have hle : metricFormL2Inner h (metricCodifferential3Two h o G)
        (metricCodifferential3Two h o G) ≤ metricFormL2Inner h α G := by linarith
    refine hle.trans ?_
    have hfac : ∀ a b : DifferentialForm (𝓡 3) Y 2, metricFormL2Inner h a b =
        (1 / 2 : ℝ) * inner ℝ (smoothFormToAlternatingL2 h 2 a) (smoothFormToAlternatingL2 h 2 b) := by
      intro a b
      rw [smoothFormToAlternatingL2_inner]
      simp only [Nat.factorial]
      push_cast
      ring
    have e3 : metricFormL2Inner h α α =
        (1 / 2 : ℝ) * ‖smoothFormToAlternatingL2 h 2 α‖ ^ 2 := by
      rw [hfac, real_inner_self_eq_norm_sq]
    have hb1 : inner ℝ (smoothFormToAlternatingL2 h 2 α) (smoothFormToAlternatingL2 h 2 G) ≤
        ‖smoothFormToAlternatingL2 h 2 α‖ * ‖smoothFormToAlternatingL2 h 2 G‖ :=
      real_inner_le_norm _ _
    have hb2 : ‖smoothFormToAlternatingL2 h 2 G‖ ≤
        ‖twoFormCurvatureGreen h‖ * ‖smoothFormToAlternatingL2 h 2 α‖ := by
      rw [smoothTwoFormCurvatureGreen_toL2]
      exact norm_twoFormCurvatureGreen_apply_le h _
    rw [hfac α G, e3]
    have hn := norm_nonneg (smoothFormToAlternatingL2 h 2 α)
    have hb3 := mul_le_mul_of_nonneg_left hb2 hn
    exact (mul_le_mul_of_nonneg_left (hb1.trans hb3) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq
      (by ring)

/-- **Stokes on `Y` for one-forms**: `∫_Y dσ ∧ θ = ∫_Y σ ∧ dθ`. -/
theorem integralTopForm_d_wedge_one (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) (σ θ : DifferentialForm (𝓡 3) Y 1) :
    integralTopForm h o (DifferentialForm.wedge (k := 2) (l := 1) (exteriorDerivative σ) θ) =
      integralTopForm h o (DifferentialForm.wedge (k := 1) (l := 2) σ (exteriorDerivative θ)) := by
  have hS := integralTopForm_exteriorDerivative_eq_zero (n := 2) h o
    (DifferentialForm.wedge (k := 1) (l := 1) σ θ)
  have hd := exteriorDerivative_wedge σ θ
  have h₁ : finCongr (Nat.add_assoc 1 1 1) = Equiv.refl (Fin 3) := by ext i; rfl
  have h₂ : Fin.finAddFlipAssoc (m := 1) (p := 1) (n := 1) = Equiv.refl (Fin 3) := by
    ext i; rfl
  simp only [h₁, h₂, reindex_refl, pow_one, neg_one_smul] at hd
  rw [hd, integralTopForm_add_of_compactSpace, integralTopForm_neg] at hS
  linarith

/-- `|∫_Y σ ∧ β| ≤ (‖σ‖² + ‖β‖²) / 2` for a one-form `σ` and a two-form `β`. -/
theorem abs_integralTopForm_wedge_one_two_le (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) (σ : DifferentialForm (𝓡 3) Y 1)
    (β : DifferentialForm (𝓡 3) Y 2) :
    |integralTopForm h o (DifferentialForm.wedge (k := 1) (l := 2) σ β)| ≤
      (metricFormL2Inner h σ σ + metricFormL2Inner h β β) / 2 := by
  have hdens : ∀ x, topFormDensity h o (DifferentialForm.wedge (k := 1) (l := 2) σ β) x =
      metricExteriorInnerAt h x (σ x) (metricHodgeStar3Two h o β x) := by
    intro x
    apply topFormDensity_eq_of_eq_smul
    have hw := wedge_metricHodgeStar3One_apply h o σ (metricHodgeStar3Two h o β) x
    rw [metricHodgeStar3One_two] at hw
    exact hw
  have hint := fun (a b : DifferentialForm (𝓡 3) Y 1) =>
    integrable_metricExteriorInnerAt (k := 1) h a b
  unfold integralTopForm
  simp_rw [hdens]
  refine (abs_integral_le_integral_abs).trans ?_
  have hb : ∀ x, |metricExteriorInnerAt h x (σ x) (metricHodgeStar3Two h o β x)| ≤
      (metricExteriorInnerAt h x (σ x) (σ x) + metricExteriorInnerAt h x (β x) (β x)) / 2 := by
    intro x
    have hcs := metricExteriorInnerAt_sq_le h x (σ x) (metricHodgeStar3Two h o β x)
    rw [metricExteriorInnerAt_metricHodgeStar3Two] at hcs
    have ha := metricExteriorInnerAt_self_nonneg h x (σ x)
    have hb' := metricExteriorInnerAt_self_nonneg h x (β x)
    have h2 : (metricExteriorInnerAt h x (σ x) (metricHodgeStar3Two h o β x)) ^ 2 ≤
        ((metricExteriorInnerAt h x (σ x) (σ x) + metricExteriorInnerAt h x (β x) (β x)) / 2) ^ 2 := by
      nlinarith [sq_nonneg (metricExteriorInnerAt h x (σ x) (σ x) -
        metricExteriorInnerAt h x (β x) (β x))]
    have h3 := sq_le_sq.mp h2
    rwa [abs_of_nonneg (by positivity : (0 : ℝ) ≤
      (metricExteriorInnerAt h x (σ x) (σ x) + metricExteriorInnerAt h x (β x) (β x)) / 2)] at h3
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _)
    (((integrable_metricExteriorInnerAt h σ σ).add
      (integrable_metricExteriorInnerAt h β β)).div_const 2)
    (Filter.Eventually.of_forall hb)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_div, integral_add (integrable_metricExteriorInnerAt h σ σ)
    (integrable_metricExteriorInnerAt h β β)]
  rfl

section TailY
open DifferentialGeometry.Integral.L2 IndexTheory.SpectralEta

/-- Vanishing zero modes give `L²`-orthogonality to the harmonic two-forms. -/
theorem orthogonal_harmonic_of_zeroModes (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) {α : DifferentialForm (𝓡 3) Y 2}
    (hzero : ∀ i, evenSigEigenvalue h o i = 0 →
      inner ℝ (evenSigBasis h o i) (evenFormToL2 h (0, α)) = 0)
    (β : DifferentialForm (𝓡 3) Y 2) (hβ : metricHodgeLaplacian3Two h o β = 0) :
    metricFormL2Inner h α β = 0 := by
  have hpar := (evenSigBasis h o).tsum_inner_mul_inner (evenFormToL2 h (0, α))
    (evenFormToL2 h (0, β))
  have hterm : ∀ i, inner ℝ (evenFormToL2 h (0, α)) (evenSigBasis h o i) *
      inner ℝ (evenSigBasis h o i) (evenFormToL2 h (0, β)) = 0 := by
    intro i
    by_cases hi : evenSigEigenvalue h o i = 0
    · rw [real_inner_comm, hzero i hi, zero_mul]
    · rw [inner_evenSigBasis_harmonic_eq_zero h o hβ i hi, mul_zero]
  simp only [hterm, tsum_zero] at hpar
  rw [inner_evenFormToL2] at hpar
  simpa using hpar.symm

/-- **The boundary term on one slice.** If `α` is closed and `L²`-orthogonal to the harmonic
two-forms, then `|∫_Y α ∧ θ| ≤ (‖G‖ ‖α‖² + ‖dθ‖²) / 2`. -/
theorem abs_integralTopForm_wedge_two_one_le (h : SmoothRiemannianMetric (𝓡 3) Y)
    (o : ManifoldOrientation (𝓡 3) Y 3) {α : DifferentialForm (𝓡 3) Y 2}
    (hα : exteriorDerivative α = 0)
    (horth : ∀ β : DifferentialForm (𝓡 3) Y 2, metricHodgeLaplacian3Two h o β = 0 →
      metricFormL2Inner h α β = 0) (θ : DifferentialForm (𝓡 3) Y 1) :
    |integralTopForm h o (DifferentialForm.wedge (k := 2) (l := 1) α θ)| ≤
      (‖twoFormCurvatureGreen h‖ * metricFormL2Inner h α α +
        metricFormL2Inner h (exteriorDerivative θ) (exteriorDerivative θ)) / 2 := by
  obtain ⟨hσ, hb⟩ := coexactPrimitive3 h o hα horth
  have he : integralTopForm h o (DifferentialForm.wedge (k := 2) (l := 1) α θ) =
      integralTopForm h o (DifferentialForm.wedge (k := 1) (l := 2)
        (metricCodifferential3Two h o (smoothTwoFormCurvatureGreen h α))
        (exteriorDerivative θ)) :=
    (congrArg (fun a => integralTopForm h o (DifferentialForm.wedge (k := 2) (l := 1) a θ))
      hσ).trans (integralTopForm_d_wedge_one h o _ θ)
  rw [he]
  refine (abs_integralTopForm_wedge_one_two_le h o _ _).trans ?_
  linarith

/-- The squared `L²` norm of the slices of a closed two-form depends continuously on time. -/
theorem continuous_sliceNormSq (h : SmoothRiemannianMetric (𝓡 3) Y)
    {v : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 2} (hv : exteriorDerivative v = 0) :
    Continuous fun u : ℝ => metricFormL2Inner h (slice u v) (slice u v) := by
  have hA : Continuous fun u : ℝ => smoothFormToAlternatingL2 h (1 + 1) (slice u v) :=
    continuous_iff_continuousAt.2 fun t =>
      (hasDerivAt_sliceL2_of_closed h (k := 1) hv t).continuousAt
  have he : (fun u : ℝ => metricFormL2Inner h (slice u v) (slice u v)) =
      fun u => inner ℝ (smoothFormToAlternatingL2 h (1 + 1) (slice u v))
        (smoothFormToAlternatingL2 h (1 + 1) (slice u v)) / 2 := by
    funext u
    rw [smoothFormToAlternatingL2_inner]
    have h2 : ((1 + 1).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [h2]
    ring
  rw [he]
  exact (hA.inner hA).div_const 2

end TailY

end Collar

end IndexTheory




/-! # Stokes for compactly supported forms on a boundaryless σ-compact manifold -/

open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

noncomputable section

namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **Stokes for compactly supported forms**: an exact top form `dα` with `α` compactly
supported has integral zero on a boundaryless σ-compact manifold. -/
theorem integralTopForm_d_eq_zero_of_isCompact {n : ℕ}
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (n + 1))
    (α : DifferentialForm I M n) (hα : IsCompact (closure {x | α x ≠ 0})) :
    integralTopForm g o (DifferentialForm.exteriorDerivative α) = 0 := by
  let X := metricVolumeContractionInv g o α
  have hX := interiorProduct_metricVolumeContractionInv g o α
  have hd : integralTopForm g o (DifferentialForm.exteriorDerivative α) =
      ∫ x, divergenceG g X x ∂riemannianVolumeMeasure (I := I) (M := M) g := by
    apply integral_congr_ae
    filter_upwards with x
    apply topFormDensity_eq_of_eq_smul
    rw [← hX]
    exact exteriorDerivative_interiorProduct_metricVolumeForm_apply g o X x
  rw [hd]
  refine integral_divergence_eq_zero_of_hasCompactSupport g X ?_
  refine hα.of_isClosed_subset isClosed_closure (closure_mono fun x hx => ?_)
  intro h0
  apply hx
  change (metricVolumeContractionAtEquiv g o x).symm (α x) = 0
  rw [h0, map_zero]

end IndexTheory

namespace IndexTheory

section EndIntegral

open MeasureTheory DifferentialGeometry.Integral.Measure
open scoped ENNReal

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]

/-- **The product density.** For a top form `ζ` on `Y × ℝ` with the product metric and the
time-first orientation, the density at `(y, u)` is the density of the slice of `ι_{∂u} ζ`. -/
theorem topFormDensity_product (h : SmoothRiemannianMetric (𝓡 3) Y)
    (oY : ManifoldOrientation (𝓡 3) Y 3)
    (ζ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) (3 + 1)) (y : Y) (u : ℝ) :
    topFormDensity (Collar.productMetric h) (timeFirstOrientation h oY) ζ (y, u) =
      topFormDensity h oY (Collar.slice u (Collar.normal ζ)) y := by
  obtain ⟨b, hb, hbo⟩ := exists_pos_metricOrthonormalBasis h oY y (by decide)
  rw [topFormDensity_apply_eq_div _ _ _ _ (Collar.productFrame b u),
    topFormDensity_apply_eq_div _ _ _ _ b, Collar.metricVolumeFormAt_productMetric,
    Collar.timeFirstForm_productFrame h oY b hb hbo u, metricVolumeFormAt_apply_basis h oY y b hb hbo]
  congr 1
  rw [Collar.slice_apply_apply, Collar.normal_apply, Collar.productFrame_eq_cons]
  rfl

end EndIntegral

section EndDensity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Nontrivial F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

/-- **Top-form densities are natural** at points where the differential is an
orientation-preserving isometry. -/
theorem topFormDensity_pullback_apply {n : ℕ} (gM : SmoothRiemannianMetric I M)
    (gN : SmoothRiemannianMetric J N) (oM : ManifoldOrientation I M n)
    (oN : ManifoldOrientation J N n) (φ : M → N) (hφ : ContMDiff I J ∞ φ) (x : M)
    (L : TangentSpace I x ≃L[ℝ] TangentSpace J (φ x)) (hL : ∀ v, L v = mfderiv I J φ x v)
    (hiso : ∀ v w, gN.inner (φ x) (L v) (L w) = gM.inner x v w)
    (hor : Orientation.map (Fin n) L.toLinearEquiv (oM.orientation x) = oN.orientation (φ x))
    (ζ : DifferentialForm J N n) :
    topFormDensity gM oM (DifferentialForm.pullback φ hφ ζ) x = topFormDensity gN oN ζ (φ x) := by
  have hdim : Module.finrank ℝ (TangentSpace I x) = n := oM.dimension_eq
  let b : Module.Basis (Fin n) ℝ (TangentSpace I x) := (Module.finBasisOfFinrankEq ℝ _ hdim)
  let c := b.map L.toLinearEquiv
  have hvol := metricVolumeFormAt_map gM gN oM oN x (φ x) L hiso hor
  rw [topFormDensity_apply_eq_div _ _ _ _ b, topFormDensity_apply_eq_div _ _ _ _ c, ← hvol,
    DifferentialForm.pullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have hb : (⇑(mfderiv I J φ x) ∘ ⇑b) = ⇑c := by
    funext i
    simp [c, hL]
  have hb' : (⇑(L : TangentSpace I x →L[ℝ] TangentSpace J (φ x)) ∘ ⇑b) = ⇑c := by
    funext i
    simp [c]
  rw [hb, hb']

end EndDensity


section EndFubini

open MeasureTheory DifferentialGeometry.Integral.Measure
open scoped ENNReal

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U] [T2Space U] [SigmaCompactSpace U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩
private local instance : MeasurableSpace Y := borel Y
private local instance : BorelSpace Y := ⟨rfl⟩
private local instance : MeasurableSpace (Y × ℝ) := borel (Y × ℝ)
private local instance : BorelSpace (Y × ℝ) := ⟨rfl⟩

namespace CylindricalEnd

/-- **Change of variables along the end** (Bochner integrals). -/
theorem setIntegral_image_end (C : CylindricalEnd U Y g o h oY) (f : U → ℝ) :
    ∫ x in C.toFun '' {p | 0 < p.2}, f x ∂riemannianVolumeMeasure
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g =
      ∫ p in {p : Y × ℝ | 0 < p.2}, f (C.toFun p) ∂riemannianVolumeMeasure
        (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (Collar.productMetric h) := by
  set A0 : Set (Y × ℝ) := {p | 0 < p.2} with hA0
  have hloc := C.isLocalDiffeomorph
  have hinj := C.isOpenEmbedding.injective
  let g' := DifferentialGeometry.Geometry.Metric.pullbackMetricOfInjectiveLocalDiffeomorph g
    C.toFun hloc hinj
  have hmetric : ∀ (x : Y × ℝ) (v₁ v₂ : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) x),
      g'.inner x v₁ v₂ = g.inner (C.toFun x)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) C.toFun x v₁)
        (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) C.toFun x v₂) :=
    DifferentialGeometry.Geometry.Metric.pullbackMetricOfInjectiveLocalDiffeomorph_inner g
      C.toFun hloc hinj
  have hres : (riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ)
        (Collar.productMetric h)).restrict A0 =
      (riemannianVolumeMeasure (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) g').restrict A0 := by
    let V : TopologicalSpace.Opens (Y × ℝ) := ⟨A0, isOpen_lt continuous_const continuous_snd⟩
    have hV : (Collar.productMetric h).restrictOpen V = g'.restrictOpen V := by
      apply SmoothRiemannianMetric.ext_inner
      intro x v₁ v₂
      rw [SmoothRiemannianMetric.restrictOpen_inner, SmoothRiemannianMetric.restrictOpen_inner]
      refine (C.isometry x.1 (le_of_lt x.2) v₁ v₂).symm.trans ?_
      exact ((hmetric x.1 v₁ v₂).trans (by rw [C.deriv_apply x.1 v₁, C.deriv_apply x.1 v₂])).symm
    have h1 := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_map_restrictOpen
      (Collar.productMetric h) V
    have h2 := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_map_restrictOpen g' V
    simp only at h1 h2
    rw [hV] at h1
    exact h1.symm.trans h2
  have hmap := DifferentialGeometry.Geometry.Measure.riemannianVolumeMeasure_map_restrict_of_injective_local_isometry
    g' g C.toFun hloc hinj hmetric A0
  rw [← hmap, hres]
  exact C.isOpenEmbedding.measurableEmbedding.integral_map _


private theorem setIntegral_cast {X : Type*} {m₁ m₂ : MeasurableSpace X}
    (hm : m₁ = m₂) (μ : @Measure X m₁) (s : Set X) (f : X → ℝ) :
    ∫ x in s, f x ∂(cast (congrArg (fun m : MeasurableSpace X => @Measure X m) hm) μ) =
      @integral X ℝ _ _ m₁ (@Measure.restrict X m₁ μ s) f := by
  cases hm
  rfl

/-- **Fubini on the product end** for continuous compactly supported functions. -/
theorem setIntegral_product_end (F : Y × ℝ → ℝ) (hF : Continuous F)
    (hFc : HasCompactSupport F) :
    ∫ p in {p : Y × ℝ | 0 < p.2}, F p ∂riemannianVolumeMeasure
        (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) (M := Y × ℝ) (Collar.productMetric h) =
      ∫ u in Set.Ioi (0 : ℝ), ∫ y, F (y, u) ∂riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h := by
  have hprod := DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions.riemannianVolumeMeasure_product_real_of_inner_eq
    h (Collar.productMetric h)
    (fun y s v' w' a c => Collar.productMetric_inner h (y, s) (v', a) (w', c))
  have hPB : (Prod.instMeasurableSpace : MeasurableSpace (Y × ℝ)) = borel (Y × ℝ) :=
    Prod.borelSpace.measurable_eq
  rw [hprod, setIntegral_cast hPB]
  have hset : {p : Y × ℝ | 0 < p.2} = (Set.univ : Set Y) ×ˢ Set.Ioi (0 : ℝ) := by
    ext p
    simp
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts h
  rw [hset, ← Measure.prod_restrict, Measure.restrict_univ]
  refine integral_prod_symm F ?_
  have hint : Integrable F
      ((riemannianVolumeMeasure (I := 𝓡 3) (M := Y) h).prod volume) := by
    let : MeasurableSpace (Y × ℝ) := Prod.instMeasurableSpace
    have : OpensMeasurableSpace (Y × ℝ) := Prod.opensMeasurableSpace
    exact hF.integrable_of_hasCompactSupport hFc
  exact hint.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)


/-- **Integrals of top forms supported in a strip of the end** are iterated integrals over the
slices: `∫_U ζ = ∫_0^∞ ∫_Y (ι_{∂u} e^* ζ)|_u du`. -/
theorem integralTopForm_end (C : CylindricalEnd U Y g o h oY)
    (ζ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U (3 + 1)) {a b : ℝ} (ha : 0 < a)
    (hsupp : ∀ x, ζ x ≠ 0 → x ∈ C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc a b)) :
    integralTopForm g o ζ = ∫ u in Set.Ioi (0 : ℝ), integralTopForm h oY
      (Collar.slice u (Collar.normal (DifferentialForm.pullback C.toFun C.contMDiff ζ))) := by
  have hz : ∀ x, ζ x = 0 → topFormDensity g o ζ x = 0 := fun x hx =>
    topFormDensity_eq_of_eq_smul g o ζ x 0 (by rw [hx, zero_smul])
  unfold integralTopForm
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := C.toFun '' {p : Y × ℝ | 0 < p.2})
    (fun x hx => hz x (by
      by_contra hne
      obtain ⟨p, hp, rfl⟩ := hsupp x hne
      exact hx ⟨p, lt_of_lt_of_le ha hp.2.1, rfl⟩))]
  rw [C.setIntegral_image_end]
  set F : Y × ℝ → ℝ := fun p => topFormDensity (Collar.productMetric h)
    (timeFirstOrientation h oY) (DifferentialForm.pullback C.toFun C.contMDiff ζ) p with hF
  have hmeas : MeasurableSet {p : Y × ℝ | 0 < p.2} :=
    (isOpen_lt continuous_const continuous_snd).measurableSet
  rw [setIntegral_congr_fun hmeas (g := F) fun p hp =>
    (topFormDensity_pullback_apply (Collar.productMetric h) g (timeFirstOrientation h oY) o
      C.toFun C.contMDiff p (C.deriv p) (C.deriv_apply p) (C.isometry p (le_of_lt hp))
      (C.orientation p (le_of_lt hp)) ζ).symm]
  have hFsupp : ∀ p, F p ≠ 0 → p ∈ (Set.univ : Set Y) ×ˢ Set.Icc a b := by
    intro p hp
    have hζ : ζ (C.toFun p) ≠ 0 := by
      intro h0
      apply hp
      apply topFormDensity_eq_of_eq_smul
      rw [DifferentialForm.pullback_apply, h0, zero_smul]
      rfl
    obtain ⟨q, hq, hqp⟩ := hsupp _ hζ
    rw [C.isOpenEmbedding.injective hqp] at hq
    exact hq
  have hFc : HasCompactSupport F := by
    refine (isCompact_univ.prod (isCompact_Icc (a := a) (b := b))).of_isClosed_subset
      isClosed_closure ?_
    exact closure_minimal (fun p hp => hFsupp p hp) (isClosed_univ.prod isClosed_Icc)
  rw [setIntegral_product_end F (topFormDensity _ _ _).contMDiff.continuous hFc]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  exact topFormDensity_product h oY _ y u

end CylindricalEnd

end EndFubini


section EndCutoff

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

/-- The ramp `1 - smoothTransition`: `1` on `(-∞, 0]`, `0` on `[1, ∞)`. -/
def endRamp (t : ℝ) : ℝ := 1 - Real.smoothTransition t

theorem endRamp_of_nonpos {t : ℝ} (ht : t ≤ 0) : endRamp t = 1 := by
  rw [endRamp, Real.smoothTransition.zero_of_nonpos ht, sub_zero]

theorem endRamp_of_one_le {t : ℝ} (ht : 1 ≤ t) : endRamp t = 0 := by
  rw [endRamp, Real.smoothTransition.one_of_one_le ht, sub_self]

theorem contDiff_endRamp : ContDiff ℝ ∞ endRamp :=
  contDiff_const.sub (Real.smoothTransition.contDiff (n := ⊤))

namespace CylindricalEnd

variable (C : CylindricalEnd U Y g o h oY)

open Classical in
/-- The cut-off `ψ_T`: `endRamp (u - T)` on the end, `1` elsewhere. -/
noncomputable def endCutoff (T : ℝ) : U → ℝ := fun x =>
  if hx : x ∈ C.isLocalDiffeomorph.image then
    endRamp (((DifferentialGeometry.Topology.Manifold.diffeomorphOntoImage C.toFun
      C.isLocalDiffeomorph C.isOpenEmbedding.injective).symm ⟨x, hx⟩).2 - T)
  else 1

theorem endCutoff_comp (T : ℝ) (p : Y × ℝ) :
    C.endCutoff T (C.toFun p) = endRamp (p.2 - T) := by
  have hmem : C.toFun p ∈ C.isLocalDiffeomorph.image := by
    show C.toFun p ∈ (C.isLocalDiffeomorph.image).1
    rw [C.isLocalDiffeomorph.image_coe]
    exact ⟨p, rfl⟩
  classical
  unfold endCutoff
  simp only [hmem, ↓reduceDIte]
  congr 3
  apply C.isOpenEmbedding.injective
  exact DifferentialGeometry.Topology.Manifold.diffeomorphOntoImage_symm_apply _ _ _ _

theorem endCutoff_of_not_mem_range (T : ℝ) {x : U} (hx : x ∉ Set.range C.toFun) :
    C.endCutoff T x = 1 := by
  have hmem : x ∉ C.isLocalDiffeomorph.image := by
    intro h'
    apply hx
    have h2 : x ∈ (C.isLocalDiffeomorph.image).1 := h'
    rwa [C.isLocalDiffeomorph.image_coe] at h2
  classical
  unfold endCutoff
  simp only [hmem, ↓reduceDIte]

theorem endCutoff_eq_one (T : ℝ) {x : U} (hx : x ∉ C.toFun '' {p | T ≤ p.2}) :
    C.endCutoff T x = 1 := by
  by_cases hr : x ∈ Set.range C.toFun
  · obtain ⟨p, rfl⟩ := hr
    rw [endCutoff_comp]
    apply endRamp_of_nonpos
    by_contra hp
    exact hx ⟨p, by simp only [Set.mem_ofPred_eq]; linarith, rfl⟩
  · exact C.endCutoff_of_not_mem_range T hr

theorem endCutoff_eq_zero (T : ℝ) {p : Y × ℝ} (hp : T + 1 ≤ p.2) :
    C.endCutoff T (C.toFun p) = 0 := by
  rw [endCutoff_comp]
  exact endRamp_of_one_le (by linarith)

theorem endCutoff_mem_Icc (T : ℝ) (x : U) : C.endCutoff T x ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hr : x ∈ Set.range C.toFun
  · obtain ⟨p, rfl⟩ := hr
    rw [endCutoff_comp, endRamp]
    exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  · rw [C.endCutoff_of_not_mem_range T hr]
    exact ⟨zero_le_one, le_rfl⟩

theorem contMDiff_endCutoff (T : ℝ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ) ∞ (C.endCutoff T) := by
  classical
  intro x
  by_cases hx : x ∈ C.toFun '' {p | T ≤ p.2}
  · have hmem : x ∈ C.isLocalDiffeomorph.image := by
      show x ∈ (C.isLocalDiffeomorph.image).1
      rw [C.isLocalDiffeomorph.image_coe]
      obtain ⟨p, -, rfl⟩ := hx
      exact ⟨p, rfl⟩
    let d := DifferentialGeometry.Topology.Manifold.diffeomorphOntoImage C.toFun
      C.isLocalDiffeomorph C.isOpenEmbedding.injective
    have hloc : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ) ∞
        (fun y : C.isLocalDiffeomorph.image => endRamp ((d.symm y).2 - T)) :=
      contDiff_endRamp.comp_contMDiff ((contMDiff_snd.comp d.symm.contMDiff).sub contMDiff_const)
    have heq : (fun y : C.isLocalDiffeomorph.image => C.endCutoff T y) =
        fun y => endRamp ((d.symm y).2 - T) := by
      funext y
      unfold endCutoff
      simp only [y.2, ↓reduceDIte]
      rfl
    have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ) ∞
        (fun y : C.isLocalDiffeomorph.image => C.endCutoff T y) ⟨x, hmem⟩ := by
      rw [heq]
      exact hloc _
    exact contMDiffAt_subtype_iff.mp h1
  · have hopen : IsOpen (C.toFun '' {p | T ≤ p.2})ᶜ := (C.isClosed_image_Ici T).isOpen_compl
    refine contMDiffAt_const (c := (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact C.endCutoff_eq_one T hy

end CylindricalEnd

end EndCutoff


section TimeWedge

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y]

theorem exteriorDerivative_timeFunction_apply (R : ℝ → ℝ) (hR : ContDiff ℝ ∞ R) (p : Y × ℝ)
    (w : TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p) :
    DifferentialForm.exteriorDerivative (DifferentialForm.ofFunction (fun q : Y × ℝ => R q.2)
      (hR.contMDiff.comp contMDiff_snd)) p ![w] = deriv R p.2 * w.2 := by
  rw [show (![w] : Fin 1 → TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) p) = fun _ => w by
    funext i; fin_cases i; rfl]
  have h := DifferentialForm.exteriorDerivative_ofFunction_apply
    (fun q : Y × ℝ => R q.2) (hR.contMDiff.comp contMDiff_snd) p w
  refine h.trans ?_
  have hR' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) R p.2 :=
    (hR.differentiable (by simp)).differentiableAt.mdifferentiableAt
  have hs : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) Prod.snd p :=
    (contMDiff_snd (n := ∞)).mdifferentiableAt (by simp)
  change mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (R ∘ Prod.snd) p w = _
  rw [mfderiv_comp p hR' hs, mfderiv_snd, mfderiv_eq_fderiv]
  change fderiv ℝ R p.2 w.2 = _
  calc fderiv ℝ R p.2 w.2 = fderiv ℝ R p.2 (w.2 • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
    _ = w.2 • deriv R p.2 := by rw [map_smul, fderiv_apply_one_eq_deriv]
    _ = deriv R p.2 * w.2 := by rw [smul_eq_mul, mul_comm]

/-- **Slices of `ι_{∂u}(dR(u) ∧ σ)`** are `R'(u)` times the slices of `σ`. -/
theorem slice_normal_wedge_d_time (R : ℝ → ℝ) (hR : ContDiff ℝ ∞ R)
    (σ : DifferentialForm ((𝓡 3).prod 𝓘(ℝ, ℝ)) (Y × ℝ) 3) (u : ℝ) :
    Collar.slice u (Collar.normal (k := 3) (DifferentialForm.wedge (k := 1) (l := 3)
      (DifferentialForm.exteriorDerivative (DifferentialForm.ofFunction (fun q : Y × ℝ => R q.2)
        (hR.contMDiff.comp contMDiff_snd))) σ)) = deriv R u • Collar.slice u σ := by
  apply ContMDiffSection.ext
  intro y
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [Collar.slice_apply_apply, Collar.normal_apply, DifferentialForm.smul_apply,
    ContinuousAlternatingMap.smul_apply, Collar.slice_apply_apply]
  erw [ContinuousAlternatingMap.curryLeft_apply_apply]
  set e : Fin 4 → TangentSpace ((𝓡 3).prod 𝓘(ℝ, ℝ)) (y, u) :=
    Fin.cons ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)) (fun i => ((v i : EuclideanSpace ℝ (Fin 3)),
      (0 : ℝ))) with he
  have he0 : e 0 = ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)) := rfl
  have he1 : e 1 = ((v 0 : EuclideanSpace ℝ (Fin 3)), (0 : ℝ)) := rfl
  have he2 : e 2 = ((v 1 : EuclideanSpace ℝ (Fin 3)), (0 : ℝ)) := rfl
  have he3 : e 3 = ((v 2 : EuclideanSpace ℝ (Fin 3)), (0 : ℝ)) := rfl
  change ContinuousAlternatingMap.wedgeProduct (m := 1) (n := 3) _ _ _ e = _
  rw [wedge_one_three_apply, exteriorDerivative_timeFunction_apply R hR,
    exteriorDerivative_timeFunction_apply R hR, exteriorDerivative_timeFunction_apply R hR,
    exteriorDerivative_timeFunction_apply R hR, he0, he1, he2, he3]
  have hsv : σ (y, u) ![((v 0 : EuclideanSpace ℝ (Fin 3)), (0 : ℝ)),
      ((v 1 : EuclideanSpace ℝ (Fin 3)), (0 : ℝ)), ((v 2 : EuclideanSpace ℝ (Fin 3)), (0 : ℝ))] =
      σ (y, u) (fun i => ((v i : EuclideanSpace ℝ (Fin 3)), (0 : ℝ))) := by
    congr 1
    funext i
    fin_cases i <;> rfl
  show deriv R u * 1 * _ - deriv R u * 0 * _ + deriv R u * 0 * _ - deriv R u * 0 * _ =
    deriv R u * _
  simp only [mul_zero, zero_mul, sub_zero, add_zero, mul_one]
  exact congrArg (fun r => deriv R u * r) hsv

end TimeWedge


section ZeroFormCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]

theorem pullback_ofFunction (f : M → N) (hf : ContMDiff I J ∞ f) (ψ : N → ℝ)
    (hψ : ContMDiff J 𝓘(ℝ, ℝ) ∞ ψ) :
    DifferentialForm.pullback f hf (DifferentialForm.ofFunction ψ hψ) =
      DifferentialForm.ofFunction (ψ ∘ f) (hψ.comp hf) := by
  apply ContMDiffSection.ext
  intro x
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [DifferentialForm.pullback_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rfl

theorem ofFunction_congr' {ψ φ : M → ℝ} (hψφ : ψ = φ) (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) :
    DifferentialForm.ofFunction ψ hψ = DifferentialForm.ofFunction φ hφ := by
  subst hψφ
  rfl

variable [I.Boundaryless]

/-- The differential of a locally constant function vanishes. -/
theorem d_ofFunction_eq_zero_of_eventuallyEq (ψ : M → ℝ)
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) {x : M} {c : ℝ} (hc : ψ =ᶠ[𝓝 x] fun _ => c) :
    DifferentialForm.exteriorDerivative (DifferentialForm.ofFunction ψ hψ) x = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = fun _ => v 0 := by
    funext i
    fin_cases i
    rfl
  rw [hv]
  change (DifferentialForm.exteriorDerivative (DifferentialForm.ofFunction ψ hψ) x).toFun
    (fun _ => v 0) = 0
  rw [DifferentialForm.exteriorDerivative_ofFunction_apply]
  change mfderiv I 𝓘(ℝ, ℝ) ψ x (v 0) = 0
  rw [hc.mfderiv_eq, mfderiv_const]
  rfl

end ZeroFormCalculus


section CutoffLeibniz

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U]

/-- `ψ ∧ ζ = ψ • ζ` pointwise for a function `ψ` and a top form `ζ`. -/
theorem ofFunction_wedge_four_apply (ψ : U → ℝ)
    (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ) ∞ ψ)
    (ζ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4) (x : U) :
    DifferentialForm.wedge (k := 0) (l := 4) (DifferentialForm.ofFunction ψ hψ) ζ x =
      ψ x • ζ x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  change ContinuousAlternatingMap.wedgeProduct (m := 0) (n := 4) _ _ _ v = _
  rw [wedge_zero_four_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rfl

/-- `ψ ∧ τ = ψ • τ` pointwise for a function `ψ` and a three-form `τ`. -/
theorem ofFunction_wedge_three_apply (ψ : U → ℝ)
    (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ) ∞ ψ)
    (τ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 3) (x : U) :
    DifferentialForm.wedge (k := 0) (l := 3) (DifferentialForm.ofFunction ψ hψ) τ x =
      ψ x • τ x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  change ContinuousAlternatingMap.wedgeProduct (m := 0) (n := 3) _ _ _ v = _
  rw [wedge_zero_three_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  rfl

theorem ofFunction_congr {ψ φ : U → ℝ} (hψφ : ψ = φ)
    (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ) ∞ ψ)
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ) ∞ φ) :
    DifferentialForm.ofFunction ψ hψ = DifferentialForm.ofFunction φ hφ := by
  subst hψφ
  rfl

/-- Leibniz rule `d(ψ ∧ τ) = dψ ∧ τ + ψ ∧ dτ` for a function and a three-form. -/
theorem exteriorDerivative_ofFunction_wedge_three (ψ : U → ℝ)
    (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, ℝ) ∞ ψ)
    (τ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 3) :
    DifferentialForm.exteriorDerivative (DifferentialForm.wedge (k := 0) (l := 3)
        (DifferentialForm.ofFunction ψ hψ) τ) =
      DifferentialForm.wedge (k := 1) (l := 3)
          (DifferentialForm.exteriorDerivative (DifferentialForm.ofFunction ψ hψ)) τ +
        DifferentialForm.wedge (k := 0) (l := 4) (DifferentialForm.ofFunction ψ hψ)
          (DifferentialForm.exteriorDerivative τ) := by
  have hd := DifferentialForm.exteriorDerivative_wedge (DifferentialForm.ofFunction ψ hψ) τ
  have h₁ : finCongr (Nat.add_assoc 0 3 1) = Equiv.refl (Fin 4) := by ext i; rfl
  have h₂ : Fin.finAddFlipAssoc (m := 0) (p := 1) (n := 3) = Equiv.refl (Fin 4) := by
    ext i; rfl
  simp only [h₁, h₂, DifferentialForm.reindex_refl, pow_zero, one_smul] at hd
  exact hd

end CutoffLeibniz


section CutoffIdentity

open MeasureTheory DifferentialGeometry.Integral.Measure DeRham
open scoped ENNReal

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U] [T2Space U] [SigmaCompactSpace U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

namespace CylindricalEnd

omit [T2Space U] [SigmaCompactSpace U] in
/-- The complement of a far part `e(Y × (S, ∞))` is compact. -/
theorem isCompact_compl_image_Ioi (C : CylindricalEnd U Y g o h oY) (S : ℝ) :
    IsCompact (C.toFun '' {p | S < p.2})ᶜ := by
  have hK : IsCompact ((C.toFun '' {p | 0 < p.2})ᶜ ∪
      C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc (0 : ℝ) S)) :=
    C.isCompact_compl.union ((isCompact_univ.prod isCompact_Icc).image C.contMDiff.continuous)
  refine hK.of_isClosed_subset
    (C.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_const continuous_snd)).isClosed_compl ?_
  intro x hx
  by_cases hxe : x ∈ C.toFun '' {p | 0 < p.2}
  · right
    obtain ⟨p, hp, rfl⟩ := hxe
    refine ⟨p, ⟨Set.mem_univ _, le_of_lt hp, ?_⟩, rfl⟩
    by_contra h2
    exact hx ⟨p, Set.mem_ofPred.mpr (lt_of_not_ge h2), rfl⟩
  · exact Or.inl hxe

omit [T2Space U] [SigmaCompactSpace U] [CompactSpace Y] in
/-- `dψ_T` vanishes outside the strip `e(Y × [T, T + 1])`. -/
theorem d_endCutoff_eq_zero (C : CylindricalEnd U Y g o h oY) (T : ℝ) {x : U}
    (hx : x ∉ C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1))) :
    DifferentialForm.exteriorDerivative
      (DifferentialForm.ofFunction (C.endCutoff T) (C.contMDiff_endCutoff T)) x = 0 := by
  by_cases h1 : x ∈ C.toFun '' {p | T ≤ p.2}
  · obtain ⟨p, hp, rfl⟩ := h1
    have hp' : T + 1 < p.2 := by
      by_contra h2
      exact hx ⟨p, ⟨Set.mem_univ _, hp, le_of_not_gt h2⟩, rfl⟩
    have hopen : IsOpen (C.toFun '' {q | T + 1 < q.2}) :=
      C.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_const continuous_snd)
    refine d_ofFunction_eq_zero_of_eventuallyEq _ _ (c := 0) ?_
    filter_upwards [hopen.mem_nhds ⟨p, hp', rfl⟩] with y hy
    obtain ⟨q, hq, rfl⟩ := hy
    exact C.endCutoff_eq_zero T (le_of_lt hq)
  · refine d_ofFunction_eq_zero_of_eventuallyEq _ _ (c := 1) ?_
    filter_upwards [(C.isClosed_image_Ici T).isOpen_compl.mem_nhds h1] with y hy
    exact C.endCutoff_eq_one T hy

/-- **The cut-off identity.** For a three-form `τ` with `dτ` integrable and `T > 0`,
`∫ ψ_T dτ = -∫_0^∞ R_T'(u) ∫_Y (e^* τ)|_u du` with `R_T(u) = endRamp (u - T)`. -/
theorem integral_endCutoff_mul (C : CylindricalEnd U Y g o h oY)
    (τ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 3) {T : ℝ} (hT : 0 < T)
    (hint : Integrable (topFormDensity g o (DifferentialForm.exteriorDerivative τ))
      (riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g)) :
    ∫ x, C.endCutoff T x * topFormDensity g o (DifferentialForm.exteriorDerivative τ) x
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g =
      -∫ u in Set.Ioi (0 : ℝ), _root_.deriv (fun t => endRamp (t - T)) u *
        integralTopForm h oY (Collar.slice u (DifferentialForm.pullback C.toFun C.contMDiff τ)) := by
  set ψ := C.endCutoff T with hψdef
  have hψ := C.contMDiff_endCutoff T
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hR : ContDiff ℝ ∞ (fun t : ℝ => endRamp (t - T)) :=
    contDiff_endRamp.comp (contDiff_id.sub contDiff_const)
  -- Stokes for the compactly supported `ψ τ`
  have hsupp3 : IsCompact (closure {x | DifferentialForm.wedge (k := 0) (l := 3)
      (DifferentialForm.ofFunction ψ hψ) τ x ≠ 0}) := by
    refine (C.isCompact_compl_image_Ioi (T + 1)).of_isClosed_subset isClosed_closure
      (closure_minimal (fun x hx hxe => hx ?_)
        (C.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_const continuous_snd)).isClosed_compl)
    obtain ⟨p, hp, rfl⟩ := hxe
    rw [ofFunction_wedge_three_apply, hψdef, C.endCutoff_eq_zero T (le_of_lt hp), zero_smul]
  have hStokes := integralTopForm_d_eq_zero_of_isCompact (n := 3) g o _ hsupp3
  rw [exteriorDerivative_ofFunction_wedge_three] at hStokes
  -- the strip term is compactly supported
  have hstrip : ∀ x, DifferentialForm.wedge (k := 1) (l := 3) (DifferentialForm.exteriorDerivative
      (DifferentialForm.ofFunction ψ hψ)) τ x ≠ 0 →
      x ∈ C.toFun '' ((Set.univ : Set Y) ×ˢ Set.Icc T (T + 1)) := by
    intro x hx
    by_contra hn
    apply hx
    have h0 := C.d_endCutoff_eq_zero T hn
    refine ContinuousAlternatingMap.ext fun v => ?_
    change ContinuousAlternatingMap.wedgeProduct (m := 1) (n := 3) _ _ _ v = 0
    rw [wedge_one_three_apply, h0]
    simp
  have hA : Integrable (topFormDensity g o (DifferentialForm.wedge (k := 1) (l := 3)
      (DifferentialForm.exteriorDerivative (DifferentialForm.ofFunction ψ hψ)) τ))
      (riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g) := by
    refine (topFormDensity g o _).contMDiff.continuous.integrable_of_hasCompactSupport ?_
    refine ((isCompact_univ.prod (isCompact_Icc (a := T) (b := T + 1))).image
      C.contMDiff.continuous).of_isClosed_subset isClosed_closure (closure_minimal ?_
        ((isCompact_univ.prod isCompact_Icc).image C.contMDiff.continuous).isClosed)
    intro x hx
    by_contra hn
    apply hx
    exact topFormDensity_eq_of_eq_smul g o _ x 0 (by
      rw [zero_smul]
      by_contra h1
      exact hn (hstrip x h1))
  have hB_eq : ∀ x, topFormDensity g o (DifferentialForm.wedge (k := 0) (l := 4)
      (DifferentialForm.ofFunction ψ hψ) (DifferentialForm.exteriorDerivative τ)) x =
      ψ x * topFormDensity g o (DifferentialForm.exteriorDerivative τ) x := fun x =>
    topFormDensity_eq_of_eq_smul g o _ x _ (by
      rw [ofFunction_wedge_four_apply, eq_topFormDensity_smul g o
        (DifferentialForm.exteriorDerivative τ) x, smul_smul])
  have hBint : Integrable (fun x => ψ x * topFormDensity g o
      (DifferentialForm.exteriorDerivative τ) x)
      (riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g) := by
    refine hint.mono (hψ.continuous.aestronglyMeasurable.mul hint.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (C.endCutoff_mem_Icc T x).1]
    exact (C.endCutoff_mem_Icc T x).2
  have hB : Integrable (topFormDensity g o (DifferentialForm.wedge (k := 0) (l := 4)
      (DifferentialForm.ofFunction ψ hψ) (DifferentialForm.exteriorDerivative τ)))
      (riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g) :=
    hBint.congr (Filter.Eventually.of_forall fun x => (hB_eq x).symm)
  rw [integralTopForm_add g o _ _ hA hB] at hStokes
  have h2 : integralTopForm g o (DifferentialForm.wedge (k := 0) (l := 4)
      (DifferentialForm.ofFunction ψ hψ) (DifferentialForm.exteriorDerivative τ)) =
      ∫ x, ψ x * topFormDensity g o (DifferentialForm.exteriorDerivative τ) x
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g :=
    integral_congr_ae (Filter.Eventually.of_forall hB_eq)
  have hpull : DifferentialForm.pullback C.toFun C.contMDiff
      (DifferentialForm.wedge (k := 1) (l := 3)
        (DifferentialForm.exteriorDerivative (DifferentialForm.ofFunction ψ hψ)) τ) =
      DifferentialForm.wedge (k := 1) (l := 3) (DifferentialForm.exteriorDerivative
        (DifferentialForm.ofFunction (fun q : Y × ℝ => endRamp (q.2 - T))
          (hR.contMDiff.comp contMDiff_snd)))
        (DifferentialForm.pullback C.toFun C.contMDiff τ) := by
    rw [DifferentialForm.pullback_wedge, DifferentialForm.exteriorDerivative_pullback,
      pullback_ofFunction]
    congr 2
    exact ofFunction_congr' (funext fun q => C.endCutoff_comp T q) _ _
  have h1 : integralTopForm g o (DifferentialForm.wedge (k := 1) (l := 3)
      (DifferentialForm.exteriorDerivative (DifferentialForm.ofFunction ψ hψ)) τ) =
      ∫ u in Set.Ioi (0 : ℝ), _root_.deriv (fun t => endRamp (t - T)) u *
        integralTopForm h oY (Collar.slice u (DifferentialForm.pullback C.toFun C.contMDiff τ)) := by
    rw [C.integralTopForm_end _ hT hstrip]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [hpull, slice_normal_wedge_d_time (fun t => endRamp (t - T)) hR, integralTopForm_smul]
  rw [← h2]
  linarith

end CylindricalEnd

end CutoffIdentity

end IndexTheory


namespace IndexTheory

section EndRampDeriv

open Filter _root_.Topology

theorem deriv_endRamp_of_neg {s : ℝ} (hs : s < 0) : deriv endRamp s = 0 := by
  have : endRamp =ᶠ[𝓝 s] fun _ => (1 : ℝ) :=
    Filter.eventually_of_mem (Iio_mem_nhds hs) fun t ht => endRamp_of_nonpos (le_of_lt ht)
  rw [this.deriv_eq, deriv_const]

theorem deriv_endRamp_of_one_lt {s : ℝ} (hs : 1 < s) : deriv endRamp s = 0 := by
  have : endRamp =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hs) fun t ht => endRamp_of_one_le (le_of_lt ht)
  rw [this.deriv_eq, deriv_const]

/-- The derivative of the ramp is bounded. -/
theorem exists_abs_deriv_endRamp_le : ∃ M, ∀ s, |deriv endRamp s| ≤ M := by
  have hc : Continuous (deriv endRamp) :=
    contDiff_endRamp.continuous_deriv (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hs : HasCompactSupport (deriv endRamp) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun s hs => ?_
    rcases lt_or_ge s 0 with h0 | h0
    · exact deriv_endRamp_of_neg h0
    · exact deriv_endRamp_of_one_lt (lt_of_not_ge fun h1 => hs ⟨h0, h1⟩)
  obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨M, fun s => (Real.norm_eq_abs _).symm.trans_le (hM s)⟩

end EndRampDeriv

section TailLemma

open MeasureTheory DifferentialGeometry.Integral.Measure Filter _root_.Topology
open DifferentialGeometry.Integral.L2 IndexTheory.Analysis IndexTheory.SpectralEta

variable {U : Type} [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
  [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ U] [T2Space U] [SigmaCompactSpace U]
  {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U}
  {o : ManifoldOrientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 4}
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}

private local instance : MeasurableSpace U := borel U
private local instance : BorelSpace U := ⟨rfl⟩

omit [T2Space U] [SigmaCompactSpace U] in
/-- A wedge product vanishes where its right factor does. -/
theorem wedge_apply_eq_zero_of_right {k l : ℕ}
    (α : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U k)
    (β : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U l) {x : U} (hx : β x = 0) :
    DifferentialForm.wedge α β x = 0 := by
  have h0 := ContinuousAlternatingMap.wedge_smul (0 : ℝ) (α x) (β x) (ContinuousLinearMap.mul ℝ ℝ)
  rw [zero_smul, zero_smul] at h0
  change ContinuousAlternatingMap.wedgeProduct (α x) (β x) (ContinuousLinearMap.mul ℝ ℝ) = 0
  rw [hx]
  exact h0

/-- The density of `η ∧ β` is integrable when `β` has compact support. -/
theorem integrable_density_wedge_of_isCompact
    (η : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2)
    {β : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2}
    (hβ : IsCompact (closure {x | β x ≠ 0})) :
    Integrable (topFormDensity g o (DifferentialForm.wedge (k := 2) (l := 2) η β))
      (riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g) := by
  have : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  refine (topFormDensity g o _).contMDiff.continuous.integrable_of_hasCompactSupport ?_
  refine hβ.of_isClosed_subset isClosed_closure (closure_mono fun x hx h0 => hx ?_)
  exact topFormDensity_eq_of_eq_smul g o _ x 0
    (by rw [zero_smul, wedge_apply_eq_zero_of_right η β h0])

/-- The density of `η ∧ w` is integrable for `L²` harmonic two-forms. -/
theorem integrable_density_wedge_of_l2
    {η w : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2}
    (hη : η ∈ l2HarmonicTwoForms g o) (hw : w ∈ l2HarmonicTwoForms g o) :
    Integrable (topFormDensity g o (DifferentialForm.wedge (k := 2) (l := 2) η w))
      (riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g) := by
  have hS := star_mem_l2HarmonicTwoForms g o hw
  refine (integrable_metricExteriorInnerAt_of_sq g hη.2.2 hS.2.2).congr
    (Filter.Eventually.of_forall fun x => ?_)
  have h1 := wedge_metricHodgeStarTwoForm_apply g o η (metricHodgeStarTwoForm g o w) x
  rw [metricHodgeStarTwoForm_apply_twice] at h1
  exact (topFormDensity_eq_of_eq_smul g o (DifferentialForm.wedge (k := 2) (l := 2) η w) x _
    h1).symm

/-- The density of `η ∧ dθ` is integrable when `w - dθ` has compact support. -/
theorem integrable_density_wedge_d
    {η w : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2}
    (hη : η ∈ l2HarmonicTwoForms g o) (hw : w ∈ l2HarmonicTwoForms g o)
    {θ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1}
    (hθ : IsCompact (closure {x | (w - DifferentialForm.exteriorDerivative θ) x ≠ 0})) :
    Integrable (topFormDensity g o (DifferentialForm.wedge (k := 2) (l := 2) η
      (DifferentialForm.exteriorDerivative θ)))
      (riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g) := by
  have hdθ : DifferentialForm.exteriorDerivative θ =
      w + (-1 : ℝ) • (w - DifferentialForm.exteriorDerivative θ) := by
    rw [neg_one_smul, ← sub_eq_add_neg, sub_sub_cancel]
  rw [hdθ, DifferentialForm.wedge_add, DifferentialForm.wedge_smul]
  refine ((integrable_density_wedge_of_l2 hη hw).add
    ((integrable_density_wedge_of_isCompact (g := g) (o := o) η hθ).const_mul (-1))).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [topFormDensity_add, topFormDensity_smul, Pi.add_apply]

namespace CylindricalEnd

/-- Zero modes vanish on every slice `u ≥ 0` for self-dual `L²` harmonic two-forms. -/
theorem zeroModes_sliceAt_sd (C : CylindricalEnd U Y g o h oY)
    {w : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2}
    (hw : w ∈ l2HarmonicTwoForms g o) (hS : metricHodgeStarTwoForm g o w = (1 : ℝ) • w)
    {u : ℝ} (hu : 0 ≤ u) (i : evenSigIdx h oY) (hi : evenSigEigenvalue h oY i = 0) :
    inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (0, Collar.slice u
      (DifferentialForm.pullback C.toFun C.contMDiff w))) = 0 := by
  have := countable_evenSigIdx h oY
  obtain ⟨c, hc, hgap⟩ := (evenSigEigenvalue_spec h oY).2.2.2.1
  have hgap' : ∀ j, -evenSigEigenvalue h oY j = 0 ∨ c ≤ |-evenSigEigenvalue h oY j| := by
    intro j
    rcases hgap j with h0 | h0
    · left
      rw [h0, neg_zero]
    · right
      rwa [abs_neg]
  have hf := Collar.isHalfCylinderSolution_of_sd_on h oY
    (C.d_pullback_eq_zero hw.1) fun p hp => by
      rw [C.star_pullback_eq_smul w 1 hS p hp, one_smul]
  have hL := C.lintegral_slice_lt_top w hw.2.2
  simp_rw [← Collar.norm_sq_evenFormToL2_zero_pair] at hL
  have h0 := (hf.lintegral_norm_sq_lt_top_iff hc hgap').mp hL i (by rw [hi, neg_zero])
  have h1 := hf.inner_eq i hu
  rw [h0, mul_zero] at h1
  exact h1

/-- Zero modes vanish on every slice `u ≥ 0` for anti-self-dual `L²` harmonic two-forms. -/
theorem zeroModes_sliceAt_asd (C : CylindricalEnd U Y g o h oY)
    {w : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2}
    (hw : w ∈ l2HarmonicTwoForms g o) (hS : metricHodgeStarTwoForm g o w = (-1 : ℝ) • w)
    {u : ℝ} (hu : 0 ≤ u) (i : evenSigIdx h oY) (hi : evenSigEigenvalue h oY i = 0) :
    inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (0, Collar.slice u
      (DifferentialForm.pullback C.toFun C.contMDiff w))) = 0 := by
  have := countable_evenSigIdx h oY
  obtain ⟨c, hc, hgap⟩ := (evenSigEigenvalue_spec h oY).2.2.2.1
  have hf := Collar.isHalfCylinderSolution_of_asd_on h oY
    (C.d_pullback_eq_zero hw.1) fun p hp => by
      rw [C.star_pullback_eq_smul w (-1) hS p hp, DifferentialForm.neg_apply]
  have hL := C.lintegral_slice_lt_top w hw.2.2
  simp_rw [← Collar.norm_sq_evenFormToL2_zero_pair] at hL
  have h0 := (hf.lintegral_norm_sq_lt_top_iff hc hgap).mp hL i hi.le
  have h1 := hf.inner_eq i hu
  rw [h0, mul_zero] at h1
  exact h1

/-- **The zero modes of every slice `u ≥ 0` of an `L²` harmonic two-form vanish.** -/
theorem zeroModes_sliceAt_l2Harmonic (C : CylindricalEnd U Y g o h oY)
    {w : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2}
    (hw : w ∈ l2HarmonicTwoForms g o) {u : ℝ} (hu : 0 ≤ u) (i : evenSigIdx h oY)
    (hi : evenSigEigenvalue h oY i = 0) :
    inner ℝ (evenSigBasis h oY i) (evenFormToL2 h (0, Collar.slice u
      (DifferentialForm.pullback C.toFun C.contMDiff w))) = 0 := by
  set S := metricHodgeStarTwoForm g o
  set wp := (1 / 2 : ℝ) • (w + S w) with hwp
  set wm := (1 / 2 : ℝ) • (w - S w) with hwm
  have hmp : wp ∈ l2HarmonicTwoForms g o := Submodule.smul_mem _ _
    (Submodule.add_mem _ hw (star_mem_l2HarmonicTwoForms g o hw))
  have hmm : wm ∈ l2HarmonicTwoForms g o := Submodule.smul_mem _ _
    (Submodule.sub_mem _ hw (star_mem_l2HarmonicTwoForms g o hw))
  have hSp : S wp = (1 : ℝ) • wp := by
    rw [one_smul, hwp, map_smul, map_add, metricHodgeStarTwoForm_apply_twice, add_comm]
  have hSm : S wm = (-1 : ℝ) • wm := by
    have : S w - w = (-1 : ℝ) • (w - S w) := by
      rw [neg_one_smul, neg_sub]
    rw [hwm, map_smul, map_sub, metricHodgeStarTwoForm_apply_twice, smul_smul, this, smul_smul]
    norm_num
  have hsum : w = wp + wm := by
    rw [hwp, hwm, ← smul_add]
    have : w + S w + (w - S w) = (2 : ℝ) • w := by
      rw [two_smul]
      abel
    rw [this, smul_smul]
    norm_num
  have hsl : Collar.slice u (DifferentialForm.pullback C.toFun C.contMDiff w) =
      Collar.slice u (DifferentialForm.pullback C.toFun C.contMDiff wp) +
        Collar.slice u (DifferentialForm.pullback C.toFun C.contMDiff wm) := by
    rw [← Collar.slice_add, ← DifferentialForm.pullback_add, ← hsum]
  rw [hsl, ← add_zero (0 : DifferentialForm (𝓡 3) Y 0), ← Prod.mk_add_mk, map_add,
    inner_add_right, C.zeroModes_sliceAt_sd hmp hSp hu i hi,
    C.zeroModes_sliceAt_asd hmm hSm hu i hi, add_zero]

/-- **The slice boundary term is controlled by the slice norms.** If `dθ` and `w` have the same
slice at time `u ≥ 0`, then `|∫_Y (e^*(η ∧ θ))|_u| ≤ (‖G‖ ‖η|_u‖² + ‖w|_u‖²) / 2`. -/
theorem abs_integral_slice_wedge_le (C : CylindricalEnd U Y g o h oY)
    {η w : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2}
    (hη : η ∈ l2HarmonicTwoForms g o) (θ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1)
    {u : ℝ} (hu : 0 ≤ u)
    (hsl : Collar.slice u (DifferentialForm.pullback C.toFun C.contMDiff
      (DifferentialForm.exteriorDerivative θ)) =
      Collar.slice u (DifferentialForm.pullback C.toFun C.contMDiff w)) :
    |integralTopForm h oY (Collar.slice u (DifferentialForm.pullback C.toFun C.contMDiff
        (DifferentialForm.wedge (k := 2) (l := 1) η θ)))| ≤
      (‖twoFormCurvatureGreen h‖ * metricFormL2Inner h
          (Collar.slice u (DifferentialForm.pullback C.toFun C.contMDiff η))
          (Collar.slice u (DifferentialForm.pullback C.toFun C.contMDiff η)) +
        metricFormL2Inner h (Collar.slice u (DifferentialForm.pullback C.toFun C.contMDiff w))
          (Collar.slice u (DifferentialForm.pullback C.toFun C.contMDiff w))) / 2 := by
  rw [DifferentialForm.pullback_wedge, Collar.slice_wedge]
  have hd : DifferentialForm.exteriorDerivative
      (Collar.slice u (DifferentialForm.pullback C.toFun C.contMDiff θ)) =
      Collar.slice u (DifferentialForm.pullback C.toFun C.contMDiff w) := by
    rw [← Collar.slice_exteriorDerivative, ← DifferentialForm.exteriorDerivative_pullback, hsl]
  have hb := Collar.abs_integralTopForm_wedge_two_one_le h oY
    (Collar.exteriorDerivative_slice_of_closed (C.d_pullback_eq_zero hη.1) u)
    (Collar.orthogonal_harmonic_of_zeroModes h oY fun i hi =>
      C.zeroModes_sliceAt_l2Harmonic hη hu i hi)
    (Collar.slice u (DifferentialForm.pullback C.toFun C.contMDiff θ))
  rw [hd] at hb
  exact hb

/-- Square integrable closed two-forms have square integrable slice norms on `(0, ∞)`. -/
theorem integrable_sliceNormSq (C : CylindricalEnd U Y g o h oY)
    {w : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2}
    (hd : DifferentialForm.exteriorDerivative w = 0)
    (hw : Integrable (fun x => metricExteriorInnerAt g x (w x) (w x))
      (riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g)) :
    Integrable (fun u => metricFormL2Inner h
      (Collar.slice u (DifferentialForm.pullback C.toFun C.contMDiff w))
      (Collar.slice u (DifferentialForm.pullback C.toFun C.contMDiff w)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
  refine ⟨(Collar.continuous_sliceNormSq h (C.d_pullback_eq_zero hd)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun u =>
    metricFormL2Inner_self_nonneg h _)]
  exact C.lintegral_slice_lt_top w hw

omit [T2Space U] [SigmaCompactSpace U] [CompactSpace Y] in
/-- Every point leaves the far part `e(Y × [T, ∞))` of the end as `T → ∞`. -/
theorem eventually_not_mem_image_Ici (C : CylindricalEnd U Y g o h oY) (x : U) :
    ∀ᶠ T in atTop, x ∉ C.toFun '' {p | T ≤ p.2} := by
  by_cases hx : x ∈ Set.range C.toFun
  · obtain ⟨p, rfl⟩ := hx
    filter_upwards [eventually_gt_atTop p.2] with T hT
    rintro ⟨q, hq, hqp⟩
    have := C.isOpenEmbedding.injective hqp
    subst this
    exact absurd (hq : T ≤ q.2) (not_le.mpr hT)
  · exact Filter.Eventually.of_forall fun T ⟨q, _, hq⟩ => hx ⟨q, hq⟩

/-- **E4, tail lemma.** For `L²` harmonic two-forms `η`, `w` and a one-form `θ` with `w - dθ`
compactly supported, `∫_U η ∧ dθ = 0`. -/
theorem integral_wedge_d_eq_zero (C : CylindricalEnd U Y g o h oY)
    {η w : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2}
    (hη : η ∈ l2HarmonicTwoForms g o) (hw : w ∈ l2HarmonicTwoForms g o)
    (θ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1)
    (hθ : IsCompact (closure {x | (w - DifferentialForm.exteriorDerivative θ) x ≠ 0})) :
    integralTopForm g o (DifferentialForm.wedge (k := 2) (l := 2) η
      (DifferentialForm.exteriorDerivative θ)) = 0 := by
  classical
  -- (1) a time `N` beyond the support of `w - dθ`
  obtain ⟨N, hN⟩ := hθ.elim_directed_cover
    (fun n : ℕ => (C.toFun '' {p | (n : ℝ) ≤ p.2})ᶜ)
    (fun n => (C.isClosed_image_Ici n).isOpen_compl)
    (fun x _ => Set.mem_iUnion.2
      (tendsto_natCast_atTop_atTop.eventually (C.eventually_not_mem_image_Ici x)).exists)
    (Monotone.directed_le fun n m hnm => Set.compl_subset_compl.2
      (Set.image_mono fun p hp =>
        Set.mem_ofPred.mpr (le_trans (Nat.cast_le.2 hnm) (Set.mem_ofPred.mp hp))))
  have hfar : ∀ p : Y × ℝ, (N : ℝ) ≤ p.2 →
      w (C.toFun p) = DifferentialForm.exteriorDerivative θ (C.toFun p) := by
    intro p hp
    by_contra hne
    have hx : C.toFun p ∈ closure {x | (w - DifferentialForm.exteriorDerivative θ) x ≠ 0} := by
      refine subset_closure ?_
      show (w - DifferentialForm.exteriorDerivative θ) (C.toFun p) ≠ 0
      intro h0
      apply hne
      have h1 := DifferentialForm.add_apply (w - DifferentialForm.exteriorDerivative θ)
        (DifferentialForm.exteriorDerivative θ) (C.toFun p)
      rw [sub_add_cancel, h0, zero_add] at h1
      exact h1
    have hc := hN hx
    simp only [Set.mem_compl_iff] at hc
    exact hc ⟨p, hp, rfl⟩
  have hsl : ∀ u : ℝ, (N : ℝ) ≤ u →
      Collar.slice u (DifferentialForm.pullback C.toFun C.contMDiff
        (DifferentialForm.exteriorDerivative θ)) =
      Collar.slice u (DifferentialForm.pullback C.toFun C.contMDiff w) := by
    intro u hu
    refine Collar.slice_congr_point fun y => ?_
    rw [DifferentialForm.pullback_apply, DifferentialForm.pullback_apply, hfar (y, u) hu]
  -- (2) the three-form `τ = η ∧ θ`, with `dτ = η ∧ dθ`
  set τ : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 3 :=
    DifferentialForm.wedge (k := 2) (l := 1) η θ with hτ
  have hz : DifferentialForm.wedge (k := 2 + 1) (l := 1)
      (0 : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U (2 + 1)) θ = 0 := by
    have h0 := DifferentialForm.smul_wedge (0 : ℝ)
      (0 : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U (2 + 1)) θ
    rw [zero_smul, zero_smul] at h0
    exact h0
  have hdτ : DifferentialForm.exteriorDerivative τ = DifferentialForm.wedge (k := 2) (l := 2) η
      (DifferentialForm.exteriorDerivative θ) := by
    have hd := DifferentialForm.exteriorDerivative_wedge η θ
    have h₁ : finCongr (Nat.add_assoc 2 1 1) = Equiv.refl (Fin 4) := by ext i; rfl
    have h₂ : Fin.finAddFlipAssoc (m := 2) (p := 1) (n := 1) = Equiv.refl (Fin 4) := by
      ext i; rfl
    simp only [h₁, h₂, DifferentialForm.reindex_refl, hη.1, hz, zero_add, neg_one_sq,
      one_smul] at hd
    exact hd
  have hint : Integrable (topFormDensity g o (DifferentialForm.exteriorDerivative τ))
      (riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g) := by
    rw [hdτ]
    exact integrable_density_wedge_d hη hw hθ
  -- (3) the bound on the boundary term
  obtain ⟨M, hM⟩ := exists_abs_deriv_endRamp_le
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set B : ℝ → ℝ := fun u => (‖twoFormCurvatureGreen h‖ * metricFormL2Inner h
      (Collar.slice u (DifferentialForm.pullback C.toFun C.contMDiff η))
      (Collar.slice u (DifferentialForm.pullback C.toFun C.contMDiff η)) +
    metricFormL2Inner h (Collar.slice u (DifferentialForm.pullback C.toFun C.contMDiff w))
      (Collar.slice u (DifferentialForm.pullback C.toFun C.contMDiff w))) / 2 with hBdef
  have hB : Integrable B (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (((C.integrable_sliceNormSq hη.1 hη.2.2).const_mul _).add
      (C.integrable_sliceNormSq hw.1 hw.2.2)).div_const 2
  set T : ℕ → ℝ := fun n => (n : ℝ) + ((N : ℝ) + 1) with hTdef
  have hTpos : ∀ n, 0 < T n := fun n => by
    simp only [hTdef]
    positivity
  have hTN : ∀ n, (N : ℝ) ≤ T n := fun n => by
    simp only [hTdef]
    have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linarith
  have hTtend : Tendsto T atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have hbound : ∀ n, ‖∫ x, C.endCutoff (T n) x *
      topFormDensity g o (DifferentialForm.exteriorDerivative τ) x
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g‖ ≤
      ∫ u in Set.Ioi (0 : ℝ), (Set.Ici (T n)).indicator (fun u => M * B u) u := by
    intro n
    rw [C.integral_endCutoff_mul τ (hTpos n) hint, norm_neg]
    refine norm_integral_le_of_norm_le ((hB.const_mul M).indicator measurableSet_Ici) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun u hu => ?_)
    rw [Real.norm_eq_abs, abs_mul, deriv_comp_sub_const]
    by_cases huT : u ∈ Set.Ici (T n)
    · rw [Set.indicator_of_mem huT]
      have hJ := C.abs_integral_slice_wedge_le hη θ (le_of_lt hu) (hsl u ((hTN n).trans (Set.mem_Ici.mp huT)))
      exact mul_le_mul (hM _) hJ (abs_nonneg _) hM0
    · have hlt : u - T n < 0 := by
        have : ¬ T n ≤ u := huT
        linarith
      rw [Set.indicator_of_notMem huT, deriv_endRamp_of_neg hlt, abs_zero, zero_mul]
  -- (4) the cut-off integrals tend to `∫ dτ`
  have hlim1 : Tendsto (fun n => ∫ x, C.endCutoff (T n) x *
      topFormDensity g o (DifferentialForm.exteriorDerivative τ) x
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g) atTop
      (𝓝 (∫ x, topFormDensity g o (DifferentialForm.exteriorDerivative τ) x
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖topFormDensity g o (DifferentialForm.exteriorDerivative τ) x‖)
      (fun n => (C.contMDiff_endCutoff (T n)).continuous.aestronglyMeasurable.mul
        hint.aestronglyMeasurable) hint.norm
      (fun n => Filter.Eventually.of_forall fun x => ?_) (Filter.Eventually.of_forall fun x => ?_)
    · rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (C.endCutoff_mem_Icc (T n) x).1]
      exact (C.endCutoff_mem_Icc (T n) x).2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hTtend.eventually (C.eventually_not_mem_image_Ici x)] with n hn
      rw [C.endCutoff_eq_one (T n) hn, one_mul]
  -- (5) the bounds tend to `0`
  have hpt : ∀ u : ℝ, Tendsto (fun n => (Set.Ici (T n)).indicator (fun u => M * B u) u) atTop
      (𝓝 0) := by
    intro u
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hTtend.eventually_gt_atTop u] with n hn
    have hnot : u ∉ Set.Ici (T n) := fun h' => absurd (Set.mem_Ici.mp h') (not_le.mpr hn)
    rw [Set.indicator_of_notMem hnot]
  have hlim2 : Tendsto (fun n => ∫ u in Set.Ioi (0 : ℝ),
      (Set.Ici (T n)).indicator (fun u => M * B u) u) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (F := fun n u => (Set.Ici (T n)).indicator (fun u => M * B u) u) (f := fun _ => (0 : ℝ))
      (fun u => ‖M * B u‖)
      (fun n => ((hB.const_mul M).indicator measurableSet_Ici).aestronglyMeasurable)
      (hB.const_mul M).norm
      (fun n => Filter.Eventually.of_forall fun u => norm_indicator_le_norm_self _ _)
      (Filter.Eventually.of_forall hpt)
    simpa using h
  have h0 := tendsto_nhds_unique hlim1 (squeeze_zero_norm hbound hlim2)
  rw [← hdτ]
  exact h0

/-- **E4: the wedge pairing is computed by compactly supported representatives.** If
`w - dθ` is compactly supported, then `∫ η ∧ w = ∫ (η - dθ') ∧ (w - dθ)` for every one-form `θ'`
(in particular for one with `η - dθ'` compactly supported). -/
theorem integral_wedge_eq_of_cpt (C : CylindricalEnd U Y g o h oY)
    {η w : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2}
    (hη : η ∈ l2HarmonicTwoForms g o) (hw : w ∈ l2HarmonicTwoForms g o)
    {θ θ' : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1}
    (hθ : IsCompact (closure {x | (w - DifferentialForm.exteriorDerivative θ) x ≠ 0})) :
    integralTopForm g o (DifferentialForm.wedge (k := 2) (l := 2) η w) =
      integralTopForm g o (DifferentialForm.wedge (k := 2) (l := 2)
        (η - DifferentialForm.exteriorDerivative θ') (w - DifferentialForm.exteriorDerivative θ)) := by
  have hdβ : DifferentialForm.exteriorDerivative (w - DifferentialForm.exteriorDerivative θ) = 0 := by
    have := (DifferentialForm.exteriorDerivativeLinearMap
      (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) 2).map_sub w
      (DifferentialForm.exteriorDerivative θ)
    change DifferentialForm.exteriorDerivative (w - DifferentialForm.exteriorDerivative θ) =
      DifferentialForm.exteriorDerivative w -
        DifferentialForm.exteriorDerivative (DifferentialForm.exteriorDerivative θ) at this
    rw [this, hw.1, DifferentialForm.exteriorDerivative_sq, sub_zero]
  -- Stokes: `∫ dθ' ∧ (w - dθ) = 0`
  have hS : integralTopForm g o (DifferentialForm.wedge (k := 2) (l := 2)
      (DifferentialForm.exteriorDerivative θ') (w - DifferentialForm.exteriorDerivative θ)) = 0 := by
    have hc : IsCompact (closure {x | DifferentialForm.wedge (k := 1) (l := 2) θ'
        (w - DifferentialForm.exteriorDerivative θ) x ≠ 0}) :=
      hθ.of_isClosed_subset isClosed_closure (closure_mono fun x hx h0 =>
        hx (wedge_apply_eq_zero_of_right θ' _ h0))
    have hst := integralTopForm_d_eq_zero_of_isCompact (n := 3) g o _ hc
    have hd := DifferentialForm.exteriorDerivative_wedge θ'
      (w - DifferentialForm.exteriorDerivative θ)
    have h₁ : finCongr (Nat.add_assoc 1 2 1) = Equiv.refl (Fin 4) := by ext i; rfl
    have h₂ : Fin.finAddFlipAssoc (m := 1) (p := 1) (n := 2) = Equiv.refl (Fin 4) := by
      ext i; rfl
    have hz : DifferentialForm.wedge (k := 1) (l := 2 + 1) θ'
        (0 : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U (2 + 1)) = 0 := by
      have h0 := DifferentialForm.wedge_smul (0 : ℝ) θ'
        (0 : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U (2 + 1))
      rw [zero_smul, zero_smul] at h0
      exact h0
    simp only [h₁, h₂, DifferentialForm.reindex_refl, hdβ, hz, smul_zero, add_zero] at hd
    rw [hd] at hst
    exact hst
  have hηβ := integrable_density_wedge_of_isCompact (g := g) (o := o) η hθ
  have hdθ := integrable_density_wedge_d hη hw hθ
  have hneg : Integrable (topFormDensity g o ((-1 : ℝ) • DifferentialForm.wedge (k := 2) (l := 2)
      (DifferentialForm.exteriorDerivative θ') (w - DifferentialForm.exteriorDerivative θ)))
      (riemannianVolumeMeasure (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U) g) :=
    ((integrable_density_wedge_of_isCompact (g := g) (o := o)
      (DifferentialForm.exteriorDerivative θ') hθ).const_mul (-1)).congr
      (Filter.Eventually.of_forall fun x => by simp only [topFormDensity_smul])
  have e1 : integralTopForm g o (DifferentialForm.wedge (k := 2) (l := 2) η w) =
      integralTopForm g o (DifferentialForm.wedge (k := 2) (l := 2) η
        (w - DifferentialForm.exteriorDerivative θ)) +
      integralTopForm g o (DifferentialForm.wedge (k := 2) (l := 2) η
        (DifferentialForm.exteriorDerivative θ)) := by
    rw [← integralTopForm_add g o _ _ hηβ hdθ, ← DifferentialForm.wedge_add, sub_add_cancel]
  have e3 : integralTopForm g o (DifferentialForm.wedge (k := 2) (l := 2)
        (η - DifferentialForm.exteriorDerivative θ') (w - DifferentialForm.exteriorDerivative θ)) =
      integralTopForm g o (DifferentialForm.wedge (k := 2) (l := 2) η
        (w - DifferentialForm.exteriorDerivative θ)) +
      integralTopForm g o ((-1 : ℝ) • DifferentialForm.wedge (k := 2) (l := 2)
        (DifferentialForm.exteriorDerivative θ') (w - DifferentialForm.exteriorDerivative θ)) := by
    rw [← integralTopForm_add g o _ _ hηβ hneg, ← DifferentialForm.smul_wedge,
      ← DifferentialForm.add_wedge, neg_one_smul, ← sub_eq_add_neg]
  rw [e1, C.integral_wedge_d_eq_zero hη hw θ hθ, e3, integralTopForm_smul, hS]
  ring

/-- **E5: an exact `L²` harmonic two-form vanishes.** On a manifold with a cylindrical end, if
`w` is `L²` harmonic and `w = dβ` for a smooth one-form `β`, then `w = 0`. -/
theorem l2Harmonic_eq_zero_of_exact (C : CylindricalEnd U Y g o h oY)
    {w : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 2}
    (hw : w ∈ l2HarmonicTwoForms g o) {β : DifferentialForm 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) U 1}
    (hβ : w = DifferentialForm.exteriorDerivative β) : w = 0 := by
  have hS := star_mem_l2HarmonicTwoForms g o hw
  have hc : IsCompact (closure {x | (w - DifferentialForm.exteriorDerivative β) x ≠ 0}) := by
    have he : {x | (w - DifferentialForm.exteriorDerivative β) x ≠ 0} = ∅ := by
      ext x
      simp [← hβ]
    rw [he, closure_empty]
    exact isCompact_empty
  have h1 := C.integral_wedge_d_eq_zero hS hw β hc
  rw [← hβ] at h1
  have h2 : integralTopForm g o (DifferentialForm.wedge (k := 2) (l := 2)
      (metricHodgeStarTwoForm g o w) w) = metricFormL2Inner g w w := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have h3 := wedge_metricHodgeStarTwoForm_apply g o (metricHodgeStarTwoForm g o w)
      (metricHodgeStarTwoForm g o w) x
    rw [metricHodgeStarTwoForm_apply_twice, metricExteriorInnerAt_hodgeStarTwoForm] at h3
    exact topFormDensity_eq_of_eq_smul g o _ x _ h3
  rw [h2] at h1
  by_contra hne
  have hpos := l2HarmonicInner_posDef g o ⟨w, hw⟩ (fun h' => hne (by
    simpa using congrArg Subtype.val h'))
  change 0 < metricFormL2Inner g w w at hpos
  linarith

end CylindricalEnd

end TailLemma

end IndexTheory
