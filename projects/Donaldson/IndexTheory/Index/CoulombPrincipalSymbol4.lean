import IndexTheory.Index.MetricSelfDualProjection4
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1000000
namespace IndexTheory.Index.CoulombPrincipalSymbol4
open MetricComplexTwoForm4 MetricTwoFormRange4 MetricSelfDualProjection4
open TwoFormRepresentation4
open scoped Matrix RealInnerProductSpace
abbrev R4 := EuclideanSpace ℝ (Fin 4)

/-- Physical imaginary wedge in the original increasing-pair Hermitian model. -/
def imaginaryWedge (ξ a : R4) : C6 :=
  WithLp.toLp 2 (fun p => Complex.I * (wedgeCoordinates ξ.ofLp a.ofLp p : ℂ))

/-- The positive-star symbol with physical i exactly once. -/
def plusSymbol (ξ a : R4) : C6 := projection (imaginaryWedge ξ a)

theorem imaginaryWedge_conjugation (ξ a : R4) :
    conjugation (imaginaryWedge ξ a) = -imaginaryWedge ξ a := by
  ext p
  simp [imaginaryWedge]

theorem plusSymbol_mem (ξ a : R4) : plusSymbol ξ a ∈ imaginarySelfDual :=
  projection_mem _

theorem plusSymbol_half_star (ξ a : R4) :
    plusSymbol ξ a = (1/2 : ℝ) •
      (imaginaryWedge ξ a + starOperator (imaginaryWedge ξ a)) :=
  projection_of_imaginary _ (imaginaryWedge_conjugation ξ a)

/-- Exact normalized principal identity, with the factor two forced by the
positive-star projection on a decomposable two-form. -/
theorem symbol_norm_sq (ξ a : R4) :
    ‖ξ‖ ^ 2 * ‖a‖ ^ 2 = |inner ℝ ξ a| ^ 2 + 2 * ‖plusSymbol ξ a‖ ^ 2 := by
  rw [plusSymbol_half_star, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.norm_sq_eq, sq_abs]
  simp [PiLp.inner_apply, imaginaryWedge, starOperator_apply,
    wedgeCoordinates, pairFirst, pairSecond, Fin.sum_univ_succ,
    Complex.real_smul]
  simp_rw [Complex.sq_norm]
  simp [Complex.normSq_apply]
  ring

/-- Real linearity in the input covector; no alternative target norm. -/
def plusSymbolLinear (ξ : R4) : R4 →L[ℝ] C6 :=
  LinearMap.toContinuousLinearMap
    { toFun := plusSymbol ξ
      map_add' := by
        intro a b
        unfold plusSymbol
        rw [← map_add]
        congr 1
        ext p
        simp [imaginaryWedge,wedgeCoordinates]
        ring
      map_smul' := by
        intro r a
        unfold plusSymbol
        rw [← map_smul]
        congr 1
        ext p
        simp [imaginaryWedge,wedgeCoordinates,Complex.real_smul]
        ring }

theorem plusSymbolLinear_apply (ξ a : R4) : plusSymbolLinear ξ a = plusSymbol ξ a := rfl

/-- The scalar codifferential sign is negative in the real derivative convention. -/
def coulombSymbol (ξ : R4) : R4 →L[ℝ] (ℝ × C6) :=
  (-innerSL ℝ ξ).prod (plusSymbolLinear ξ)

theorem coulombSymbol_apply (ξ a : R4) :
    coulombSymbol ξ a = (-inner ℝ ξ a, plusSymbol ξ a) := rfl

/-- Uniform quadratic coercivity on the SAME two output norms. -/
theorem symbol_coercive (ξ a : R4) :
    (‖ξ‖ ^ 2 / 2) * ‖a‖ ^ 2 ≤
      |inner ℝ ξ a| ^ 2 + ‖plusSymbol ξ a‖ ^ 2 := by
  have h := symbol_norm_sq ξ a
  nlinarith [sq_nonneg (inner ℝ ξ a), sq_abs (inner ℝ ξ a)]

/-- A lower symbol bound uniform in every tested covector on a frequency annulus. -/
theorem symbol_uniform_coercive (r : ℝ) (hr : 0 ≤ r) :
    ∀ ξ : R4, r ≤ ‖ξ‖ → ∀ a : R4,
      (r ^ 2 / 2) * ‖a‖ ^ 2 ≤ |inner ℝ ξ a| ^ 2 + ‖plusSymbol ξ a‖ ^ 2 := by
  intro ξ hξ a
  have hs : r ^ 2 ≤ ‖ξ‖ ^ 2 := (sq_le_sq₀ hr (norm_nonneg ξ)).mpr hξ
  exact (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hs (by norm_num : (0 : ℝ) ≤ 2))
    (sq_nonneg ‖a‖)).trans (symbol_coercive ξ a)

theorem coulombSymbol_injective (ξ : R4) (hξ : ξ ≠ 0) :
    Function.Injective (coulombSymbol ξ) := by
  intro a b hab
  have ha : coulombSymbol ξ (a-b) = 0 := by rw [map_sub,hab,sub_self]
  have hi : inner ℝ ξ (a-b) = 0 := neg_eq_zero.mp (congrArg Prod.fst ha)
  have hp : plusSymbol ξ (a-b) = 0 := congrArg Prod.snd ha
  have h := symbol_norm_sq ξ (a-b)
  rw [hi,hp,norm_zero,abs_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at h
  have hn : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hξ)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (mul_eq_zero.mp h |>.resolve_left hn)))

section ActualForms
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
/-- Actual alternating wedge of two original continuous real covectors. -/
def realWedgeForm (ξ a : V →L[ℝ] ℝ) : V [⋀^Fin 2]→L[ℝ] ℝ :=
  { toContinuousMultilinearMap :=
      ((continuousMultilinearCurryFin1 ℝ V ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ξ.smulRight a - a.smulRight ξ)).uncurryLeft
    map_eq_zero_of_eq' := by
      intro v i j hij hne
      fin_cases i <;> fin_cases j <;> simp_all [ContinuousLinearMap.uncurryLeft_apply,Fin.tail] <;> ring }

theorem realWedgeForm_apply (ξ a : V →L[ℝ] ℝ) (v : Fin 2 → V) :
    realWedgeForm ξ a v = ξ (v 0) * a (v 1) - ξ (v 1) * a (v 0) := by
  change ξ (v 0) * a (v 1) - a (v 0) * ξ (v 1) = _
  ring

/-- Physical i times the actual original alternating wedge. -/
def imaginaryWedgeForm (ξ a : V →L[ℝ] ℝ) : V [⋀^Fin 2]→L[ℝ] ℂ :=
  (Complex.I • Complex.ofRealCLM).compContinuousAlternatingMap (realWedgeForm ξ a)

theorem imaginaryWedgeForm_apply (ξ a : V →L[ℝ] ℝ) (v : Fin 2 → V) :
    imaginaryWedgeForm ξ a v =
      Complex.I * ((ξ (v 0) * a (v 1) - ξ (v 1) * a (v 0) : ℝ) : ℂ) := by
  change Complex.I * (realWedgeForm ξ a v : ℂ) = _
  rw [realWedgeForm_apply]

theorem coordinates_imaginaryWedgeForm (e : Fin 4 → V) (ξ a : V →L[ℝ] ℝ) :
    coordinates e (imaginaryWedgeForm ξ a) =
      imaginaryWedge (WithLp.toLp 2 (fun i => ξ (e i)))
        (WithLp.toLp 2 (fun i => a (e i))) := by
  ext p
  change imaginaryWedgeForm ξ a ![e (pairFirst p),e (pairSecond p)] = _
  rw [imaginaryWedgeForm_apply]
  rfl
end ActualForms

section Geometry
open Bundle DifferentialGeometry Spin4
open scoped Manifold ContDiff
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : SmoothRiemannianMetric I M) (x : M) (p : MetricTangentCoframe g x)

/-- Original metric covector coordinates via the existing sharp and coframe. -/
def covectorCoordinates (ξ : TangentSpace I x →L[ℝ] ℝ) : R4 :=
  p.toContinuousLinearEquiv g (metricCovectorSharp g x ξ)

theorem covectorCoordinates_apply (ξ : TangentSpace I x →L[ℝ] ℝ) (i : Fin 4) :
    covectorCoordinates g x p ξ i =
      ξ ((p.toContinuousLinearEquiv g).symm (EuclideanSpace.single i 1)) :=
  metricCovectorSharp_coframe g x p ξ i

theorem covectorCoordinates_inner (ξ a : TangentSpace I x →L[ℝ] ℝ) :
    inner ℝ (covectorCoordinates g x p ξ) (covectorCoordinates g x p a) =
      ξ (metricCovectorSharp g x a) := by
  rw [← p.inner_symm_continuousLinearEquiv g]
  simp only [covectorCoordinates,ContinuousLinearEquiv.symm_apply_apply]
  exact metricCovectorSharp_inner g x ξ _

theorem tangentCoordinates_imaginaryWedge (ξ a : TangentSpace I x →L[ℝ] ℝ) :
    tangentCoordinatesEquiv g x p (imaginaryWedgeForm ξ a) =
      imaginaryWedge (covectorCoordinates g x p ξ) (covectorCoordinates g x p a) := by
  rw [tangentCoordinatesEquiv_apply,coordinates_imaginaryWedgeForm]
  congr 1 <;> ext i <;> exact (covectorCoordinates_apply g x p _ i).symm

/-- Genuine principal identity on original covectors, in the actual C6 exterior
metric of the chosen metric coframe, not the raw alternating operator norm. -/
theorem geometric_symbol_norm_sq (ξ a : TangentSpace I x →L[ℝ] ℝ) :
    ξ (metricCovectorSharp g x ξ) * a (metricCovectorSharp g x a) =
      |ξ (metricCovectorSharp g x a)| ^ 2 +
        2 * ‖projection (tangentCoordinatesEquiv g x p (imaginaryWedgeForm ξ a))‖ ^ 2 := by
  have h := symbol_norm_sq (covectorCoordinates g x p ξ) (covectorCoordinates g x p a)
  dsimp only [plusSymbol] at h
  rw [covectorCoordinates_inner g x p,← tangentCoordinates_imaginaryWedge g x p] at h
  change ‖p.toContinuousLinearEquiv g (metricCovectorSharp g x ξ)‖ ^ 2 *
    ‖p.toContinuousLinearEquiv g (metricCovectorSharp g x a)‖ ^ 2 = _ at h
  rw [metricCovectorSharp_norm_sq g x p,metricCovectorSharp_norm_sq g x p] at h
  exact h
theorem covectorCoordinates_zero : covectorCoordinates g x p 0 = 0 := by
  ext i
  rw [covectorCoordinates_apply]
  rfl

theorem covectorCoordinates_injective : Function.Injective (covectorCoordinates g x p) := by
  intro a b hab
  have he : metricCovectorSharp g x a = metricCovectorSharp g x b :=
    (p.toContinuousLinearEquiv g).injective hab
  apply ContinuousLinearMap.ext
  intro X
  exact (metricCovectorSharp_inner g x a X).symm.trans
    ((congrArg (fun Y => g.inner x Y X) he).trans (metricCovectorSharp_inner g x b X))

/-- The actual original-covector symbol is injective at every nonzero covector. -/
theorem geometric_symbol_injective (ξ : TangentSpace I x →L[ℝ] ℝ) (hξ : ξ ≠ 0) :
    Function.Injective (fun a : TangentSpace I x →L[ℝ] ℝ =>
      (-ξ (metricCovectorSharp g x a),
       projection (tangentCoordinatesEquiv g x p (imaginaryWedgeForm ξ a)))) := by
  have hn : covectorCoordinates g x p ξ ≠ 0 := by
    intro h
    exact hξ (covectorCoordinates_injective g x p
      (h.trans (covectorCoordinates_zero g x p).symm))
  intro a b hab
  apply covectorCoordinates_injective g x p
  apply coulombSymbol_injective _ hn
  rw [coulombSymbol_apply,coulombSymbol_apply,
    covectorCoordinates_inner g x p,covectorCoordinates_inner g x p]
  change (-ξ (metricCovectorSharp g x a), projection _) =
    (-ξ (metricCovectorSharp g x b), projection _)
  rw [← tangentCoordinates_imaginaryWedge g x p,← tangentCoordinates_imaginaryWedge g x p]
  exact hab

end Geometry

end IndexTheory.Index.CoulombPrincipalSymbol4
#lint- only unusedArguments simpNF synTaut
