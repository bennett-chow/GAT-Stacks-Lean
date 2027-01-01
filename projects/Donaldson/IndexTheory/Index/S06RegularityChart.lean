import IndexTheory.Index.IrreducibleQuotientManifold
import Mathlib.Tactic.Linter

/-!
# S06 glue, step D (chart level): joint regularity from a positive phase chart

Codex's positive phase chart `PositivePhaseChartData.Data f g u ψ a` is an open partial
homeomorphism `x ↦ (kernelProjection x, (jointEquation f u ψ x, g x))` with a smooth inverse on
its open target. Differentiating `chart ∘ chart.symm = id` shows that the derivative of the
equations `x ↦ (f x, phase x, g x)` is onto at EVERY point of the chart source, not only at the
center. Dropping the phase component, `(fderiv f x).prod (fderiv g x)` is onto there.

The second half transfers surjectivity of `(fderiv G x).prod (fderiv f1 x)` along the physical
circle orbit, for `G` with `G (shift z y) = z • G y` and a shift-invariant `f1`.
- `surjective_of_chart`: a chart `x ↦ (p x, Φ x)` with smooth inverse has `dΦ x` onto;
- `surjective_fderiv_equations`: the derivative of `(f, phase, g)` is onto on the source;
- `surjective_prod_of_data`: `(fderiv f x).prod (fderiv g x)` is onto on the source;
- `surjective_prod_shift`: the same property is invariant along the circle orbit.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.S06RegularityChart
open Set Topology Filter
open scoped ContDiff
open SplitSubmersionLevelSet PositivePhaseChartData UniversalPhaseSplit4

section Chart
variable {X K Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A chart `x ↦ (p x, Φ x)` with a smooth inverse on its target has a surjective derivative of
`Φ` at every source point where `Φ` is differentiable. -/
theorem surjective_of_chart (e : OpenPartialHomeomorph X (K × Y))
    (hei : ContDiffOn ℝ ∞ e.symm e.target) (p : X →L[ℝ] K) (Φ : X → Y)
    (he : ∀ x, e x = (p x, Φ x)) {x : X} (hx : x ∈ e.source) {M : X →L[ℝ] Y}
    (hM : HasFDerivAt Φ M x) : Function.Surjective M := by
  have hed : HasFDerivAt e (p.prod M) x := by
    have h : (e : X → K × Y) = fun y => (p y, Φ y) := funext he
    rw [h]
    exact p.hasFDerivAt.prodMk hM
  have hex : e x ∈ e.target := e.map_source hx
  have hid := ((hei.contDiffAt (e.open_target.mem_nhds hex)).differentiableAt
    (by simp)).hasFDerivAt
  have hed' : HasFDerivAt e (p.prod M) (e.symm (e x)) := by
    rw [e.left_inv hx]
    exact hed
  have hloc : (e ∘ e.symm) =ᶠ[𝓝 (e x)] id := by
    filter_upwards [e.open_target.mem_nhds hex] with z hz using e.right_inv hz
  have hright := (hed'.comp (e x) hid).unique
    ((hasFDerivAt_id (e x)).congr_of_eventuallyEq hloc)
  intro y
  exact ⟨fderiv ℝ e.symm (e x) (0, y),
    congrArg (fun A : (K × Y) →L[ℝ] (K × Y) => (A (0, y)).2) hright⟩

end Chart

section Data
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The phase constraint of `jointEquation` is real-differentiable. -/
theorem differentiable_phase (u ψ : E) :
    Differentiable ℝ (fun y : P × E => (Inner.inner ℂ ψ (u+y.2)).im) := by
  have h : (fun y : P × E => (Inner.inner ℂ ψ (u+y.2)).im) =
      fun y => Complex.imCLM (((innerSL ℂ ψ).restrictScalars ℝ) (u+y.2)) := by
    funext y
    simp [inner_add_right]
  rw [h]
  fun_prop

/-- **The joint derivative of `(f, phase, g)` is onto on the whole positive phase chart.** -/
theorem surjective_fderiv_equations {f : P × E → F} {g : P × E → Z} {u ψ : E} {a : P × E}
    (A : Data f g u ψ a) {x : P × E} (hx : x ∈ A.chart.source)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    Function.Surjective (fderiv ℝ (fun y => (jointEquation f u ψ y, g y)) x) := by
  have hJ : DifferentiableAt ℝ (jointEquation f u ψ) x :=
    hf.prodMk ((differentiable_phase (P := P) u ψ) x)
  exact surjective_of_chart A.chart A.inverse_smooth _ _ (fun y => congrFun A.chart_eq y) hx
    (hJ.prodMk hg).hasFDerivAt

/-- **Joint regularity of `(f, g)` on the whole positive phase chart.** -/
theorem surjective_prod_of_data {f : P × E → F} {g : P × E → Z} {u ψ : E} {a : P × E}
    (A : Data f g u ψ a) {x : P × E} (hx : x ∈ A.chart.source)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    Function.Surjective ((fderiv ℝ f x).prod (fderiv ℝ g x)) := by
  have hph := (differentiable_phase (P := P) u ψ) x
  have hd : HasFDerivAt (fun y => (jointEquation f u ψ y, g y))
      (((fderiv ℝ f x).prod (fderiv ℝ (fun y : P × E => (Inner.inner ℂ ψ (u+y.2)).im) x)).prod
        (fderiv ℝ g x)) x :=
    (hf.hasFDerivAt.prodMk hph.hasFDerivAt).prodMk hg.hasFDerivAt
  have hs := surjective_fderiv_equations A hx hf hg
  rw [hd.fderiv] at hs
  rintro ⟨b, c⟩
  obtain ⟨v, hv⟩ := hs ((b, 0), c)
  have h1 : fderiv ℝ f x v = b := congrArg (fun t => t.1.1) hv
  have h2 : fderiv ℝ g x v = c := congrArg Prod.snd hv
  exact ⟨v, Prod.ext h1 h2⟩

end Data

section Shift
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The physical circle shift is real-differentiable. -/
theorem differentiable_shift (u : E) (z : Circle) :
    Differentiable ℝ (UniversalCircle4.shiftCircle (P := P) u z) := by
  unfold UniversalCircle4.shiftCircle
  fun_prop

/-- **Joint regularity is invariant along the physical circle orbit**, for `G` equivariant with
weight one and `f1` invariant. -/
theorem surjective_prod_shift (G : P × E → F) (f1 : P × E → Z) (u : E)
    (hG : Differentiable ℝ G) (hf1 : Differentiable ℝ f1)
    (hGeq : ∀ (z : Circle) y, G (UniversalCircle4.shiftCircle u z y) = (z : ℂ) • G y)
    (hfeq : ∀ (z : Circle) y, f1 (UniversalCircle4.shiftCircle u z y) = f1 y)
    (z : Circle) {x : P × E} (hx : Function.Surjective ((fderiv ℝ G x).prod (fderiv ℝ f1 x))) :
    Function.Surjective ((fderiv ℝ G (UniversalCircle4.shiftCircle u z x)).prod
      (fderiv ℝ f1 (UniversalCircle4.shiftCircle u z x))) := by
  have hs := ((differentiable_shift (P := P) u z) x).hasFDerivAt
  have h1 : (fderiv ℝ G (UniversalCircle4.shiftCircle u z x)).comp
      (fderiv ℝ (UniversalCircle4.shiftCircle u z) x) = (z : ℂ) • fderiv ℝ G x := by
    have hl := (hG (UniversalCircle4.shiftCircle u z x)).hasFDerivAt.comp x hs
    have he : G ∘ UniversalCircle4.shiftCircle u z = fun y => (z : ℂ) • G y := funext (hGeq z)
    rw [he] at hl
    exact hl.unique ((hG x).hasFDerivAt.const_smul (z : ℂ))
  have h2 : (fderiv ℝ f1 (UniversalCircle4.shiftCircle u z x)).comp
      (fderiv ℝ (UniversalCircle4.shiftCircle u z) x) = fderiv ℝ f1 x := by
    have hl := (hf1 (UniversalCircle4.shiftCircle u z x)).hasFDerivAt.comp x hs
    have he : f1 ∘ UniversalCircle4.shiftCircle u z = f1 := funext (hfeq z)
    rw [he] at hl
    exact hl.unique (hf1 x).hasFDerivAt
  rintro ⟨b, c⟩
  obtain ⟨v, hv⟩ := hx ((z : ℂ)⁻¹ • b, c)
  have hv1 : fderiv ℝ G x v = (z : ℂ)⁻¹ • b := congrArg Prod.fst hv
  have hv2 : fderiv ℝ f1 x v = c := congrArg Prod.snd hv
  refine ⟨fderiv ℝ (UniversalCircle4.shiftCircle u z) x v, Prod.ext ?_ ?_⟩
  · have h := congrArg (fun A : (P × E) →L[ℝ] F => A v) h1
    change fderiv ℝ G (UniversalCircle4.shiftCircle u z x)
      (fderiv ℝ (UniversalCircle4.shiftCircle u z) x v) = (z : ℂ) • fderiv ℝ G x v at h
    change fderiv ℝ G (UniversalCircle4.shiftCircle u z x)
      (fderiv ℝ (UniversalCircle4.shiftCircle u z) x v) = b
    rw [h, hv1]
    exact smul_inv_smul₀ (Circle.coe_ne_zero z) b
  · have h := congrArg (fun A : (P × E) →L[ℝ] Z => A v) h2
    exact h.trans hv2

end Shift
end IndexTheory.Index.S06RegularityChart

#lint- only unusedArguments simpNF checkType synTaut
