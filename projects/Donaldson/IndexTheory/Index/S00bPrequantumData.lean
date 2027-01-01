import IndexTheory.Index.SpinCCocycleRefinement4
import IndexTheory.Index.DeterminantCurvatureVariation4
import Mathlib.Tactic.Linter

/-!
# Prequantum data for a closed two-form (S00b, part 1)

A *prequantum datum* for a real two-form `ω` on a manifold `M` is the standard Weil/Kostant
datum of a Hermitian line bundle with unitary connection of curvature `-2πi ω`, written with
transition functions and local real one-forms:
- a smooth circle cocycle `L` on an open cover `U` of `M`
  (Codex's `CocycleRefinement4.SmoothCircleCocycle`, with Codex's convention that the transition
  `L a b` carries `a`-coordinates to `b`-coordinates);
- smooth real one-forms `θ k` on `U k` with `dθ_k = ω` on `U k`;
- the gluing law `L_ab⁻¹ dL_ab = 2πi (θ_b - θ_a)` on `U a ∩ U b`.

The unitary connection one-forms in Codex's convention (`d + λ`, with `λ_b = λ_a - L_ab⁻¹ dL_ab`)
are `λ_k = -2πi θ_k`, and their curvature is `dλ_k = -2πi ω`; the normalized Chern form
`(i/2π) F` is `ω`.

The exterior derivative of the local form `θ k` is taken at each point `x` in the preferred
chart at `x` (`chartExteriorDerivative`). This is the convention of
`DifferentialGeometry.DifferentialForm.exteriorDerivative`: for a global smooth real one-form it
agrees with the DG exterior derivative (`chartExteriorDerivative_eq_realExterior`).

No spin-c object occurs in these definitions.
-/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter DifferentialGeometry
open IndexTheory.Index.Spin4 IndexTheory.Index.Spin4.CocycleRefinement4
open IndexTheory.Index.Spin4.BundleSquareTransport4 IndexTheory.Index.Spin4.VariationWeitzenbock4
open scoped Manifold ContDiff Topology
namespace IndexTheory.Index.S00bPrequantization

local notation "E4" => EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The exterior derivative at `x` of a real one-form `θ` (only its germ at `x` matters),
computed in the preferred chart at `x`: `dθ(X, Y) = ∂_X θ(Y) - ∂_Y θ(X)` for the chart
representative of `θ`. -/
def chartExteriorDerivative (θ : ∀ y : M, TangentSpace I y →L[ℝ] ℝ) (x : M)
    (X Y : TangentSpace I x) : ℝ :=
  realExteriorDerivative (inverseChartPullback θ x) (extChartAt I x x)
    (tangentSpaceModelContinuousLinearEquiv (I := I) x X)
    (tangentSpaceModelContinuousLinearEquiv (I := I) x Y)

variable [IsManifold I ∞ M]

/-- Smoothness of a real one-form on a set, as a section of the cotangent bundle
`T*M = Hom(TM, ℝ)` (the bundle of `VariationWeitzenbock4.SmoothRealOneForm`). -/
def SmoothOneFormOn (θ : ∀ y : M, TangentSpace I y →L[ℝ] ℝ) (U : Set M) : Prop :=
  ContMDiffOn I (I.prod 𝓘(ℝ, E4 →L[ℝ] ℝ)) ∞
    (fun x => (⟨x, θ x⟩ : TotalSpace (E4 →L[ℝ] ℝ)
      (fun y : M => TangentSpace I y →L[ℝ] Bundle.Trivial M ℝ y))) U

/-- **Prequantum datum** for the real two-form `Ω` on the cover indexed by `κ`. -/
structure PrequantumData (Ω : DifferentialForm I M 2) (κ : Type*) where
  /-- The smooth circle transition functions. -/
  L : SmoothCircleCocycle I M κ
  /-- The local real one-forms; `-2πi θ k` is the connection one-form on `L.baseSet k`. -/
  θ : κ → ∀ x : M, TangentSpace I x →L[ℝ] ℝ
  smooth : ∀ k, SmoothOneFormOn (θ k) (L.baseSet k)
  /-- `dθ_k = ω` on `L.baseSet k`. -/
  primitive : ∀ k, ∀ x ∈ L.baseSet k, ∀ X Y : TangentSpace I x,
    chartExteriorDerivative (θ k) x X Y = Ω x ![X, Y]
  /-- `L_ab⁻¹ dL_ab = 2πi (θ_b - θ_a)` on overlaps. -/
  overlap : ∀ a b, ∀ x ∈ L.baseSet a ∩ L.baseSet b, ∀ X : TangentSpace I x,
    (L.transition a b x : ℂ)⁻¹ * mvfderiv I (fun y => (L.transition a b y : ℂ)) x X =
      (2 * Real.pi * Complex.I) * ((θ b x X - θ a x X : ℝ) : ℂ)

/-- The trivial circle cocycle on the one-set cover `{M}`. -/
def trivialCircleCocycle : SmoothCircleCocycle I M Unit where
  baseSet _ := univ
  isOpen_baseSet _ := isOpen_univ
  indexAt _ := ()
  mem_baseSet_at _ := mem_univ _
  transition _ _ _ := 1
  transition_self _ _ _ := rfl
  transition_comp _ _ _ _ _ := mul_one 1
  contMDiffOn_scalar _ _ := contMDiffOn_const

/-- Non-vacuity: the trivial line bundle with the trivial connection is prequantum data for
`Ω = 0`. -/
def PrequantumData.zero : PrequantumData (0 : DifferentialForm I M 2) Unit where
  L := trivialCircleCocycle
  θ _ _ := 0
  smooth _ := (0 : SmoothRealOneForm (I := I) (M := M)).contMDiff.contMDiffOn
  primitive _ x _ X Y := by
    have h0 : inverseChartPullback (fun (_ : M) => (0 : TangentSpace I _ →L[ℝ] ℝ)) x = 0 := by
      funext z
      ext v
      rfl
    simp [chartExteriorDerivative, realExteriorDerivative, h0]
  overlap _ _ x _ X := by
    simp [trivialCircleCocycle, mvfderiv_const]

section Coherence
variable [BoundarylessManifold I M] [I.Boundaryless]

/-- For a global smooth real one-form, `chartExteriorDerivative` is the DG exterior derivative. -/
theorem chartExteriorDerivative_eq_realExterior (α : SmoothRealOneForm (I := I) (M := M))
    (x : M) (X Y : TangentSpace I x) :
    chartExteriorDerivative (fun y => α y) x X Y = SmoothDPlus4.realExterior α x ![X, Y] :=
  (DeterminantCurvatureVariation4.realExterior_center α x X Y).symm

end Coherence

section Smoothness

/-- A smooth local one-form evaluated on a vector field smooth at `x`. -/
theorem SmoothOneFormOn.contMDiffAt_apply {θ : ∀ y : M, TangentSpace I y →L[ℝ] ℝ} {U : Set M}
    (hθ : SmoothOneFormOn θ U) (hU : IsOpen U) {x : M} (hx : x ∈ U)
    {X : ∀ y : M, TangentSpace I y}
    (hX : ContMDiffAt I I.tangent ∞ (fun y => (⟨y, X y⟩ : TangentBundle I M)) x) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => θ y (X y)) x := by
  have h := (hθ.contMDiffAt (hU.mem_nhds hx)).clm_bundle_apply hX
  rw [contMDiffAt_section] at h
  exact h

/-- A smooth local one-form evaluated on a vector field smooth on an open set. -/
theorem SmoothOneFormOn.contMDiffOn_apply {θ : ∀ y : M, TangentSpace I y →L[ℝ] ℝ} {U V : Set M}
    (hθ : SmoothOneFormOn θ U) (hU : IsOpen U) (hV : IsOpen V)
    {X : ∀ y : M, TangentSpace I y}
    (hX : ContMDiffOn I I.tangent ∞ (fun y => (⟨y, X y⟩ : TangentBundle I M)) V) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y => θ y (X y)) (U ∩ V) := fun _ hx =>
  (hθ.contMDiffAt_apply hU hx.1 (hX.contMDiffAt (hV.mem_nhds hx.2))).contMDiffWithinAt

variable [I.Boundaryless]

/-- The chart representative of a smooth local one-form is smooth. -/
theorem SmoothOneFormOn.contDiffAt_inverseChartPullback
    {θ : ∀ y : M, TangentSpace I y →L[ℝ] ℝ} {U : Set M}
    (hθ : SmoothOneFormOn θ U) (hU : IsOpen U) (a : M) {z : E4}
    (hz : z ∈ (extChartAt I a).target) (hzU : (extChartAt I a).symm z ∈ U) :
    ContDiffAt ℝ ∞ (inverseChartPullback θ a) z := by
  have hf := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) (x := a)).contMDiffAt
    ((isOpen_extChartAt_target a).mem_nhds hz)
  apply ContMDiffAt.contDiffAt
  apply contMDiffAt_clm_of_pointwise
  intro X
  have hs : ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, E4)) ∞
      (fun y : E4 => (⟨y, (tangentSpaceModelContinuousLinearEquiv
        (I := 𝓘(ℝ, E4)) y).symm X⟩ : TangentBundle 𝓘(ℝ, E4) E4)) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hX := (hf.mfderiv_const (m := ∞) (by simp)).clm_apply_of_inCoordinates
    hs.contMDiffAt hf
  have h := ContMDiffAt.clm_bundle_apply (b := (extChartAt I a).symm) (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ)
    (ϕ := fun m => θ ((extChartAt I a).symm m)) ((hθ.contMDiffAt (hU.mem_nhds hzU)).comp z hf) hX
  exact (contMDiffAt_totalSpace.mp h).2

end Smoothness

end IndexTheory.Index.S00bPrequantization
#lint- only unusedArguments simpNF checkType synTaut
