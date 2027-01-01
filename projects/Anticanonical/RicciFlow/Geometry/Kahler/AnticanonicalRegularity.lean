/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Kahler.AnticanonicalLocalRule
import RicciFlow.Geometry.Kahler.AnticanonicalTransitionDerivative

/-! # Descent and regularity of the induced anticanonical connection -/
noncomputable section
open DifferentialGeometry Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Kahler
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] IsManifold.complexToReal
local notation "Iᵣ" => 𝓘(ℝ, E)

/-- The centered definition has the required expression in *every fixed chart*.
The two coordinate expressions are related by the actual determinant transition
of the tangent bundle. -/
theorem anticanonicalConnection_hasDeterminantCoefficients
    {g : SmoothRiemannianMetric Iᵣ M} (hJ : IsComplexParallel g) :
    HasDeterminantCoefficients g (anticanonicalConnection g) := by
  intro p x hx s hs X
  let b := Module.finBasis ℂ E
  let δ := anticanonicalTransition (E := E) x p
  let f (y : M) := anticanonicalComponent b x y (s y)
  let k (y : M) := anticanonicalComponent b p y (s y)
  have hxx := mem_chart_source E x
  have hδ : MDifferentiableAt Iᵣ 𝓘(ℝ, ℂ) δ x :=
    (anticanonicalTransition_contMDiffAt x p hxx hx).mdifferentiableAt (by simp)
  have hf : MDifferentiableAt Iᵣ 𝓘(ℝ, ℂ) f x :=
    (anticanonicalSection_mdifferentiableAt_iff b x x hxx s).mp hs
  have hk : k =ᶠ[𝓝 x] (fun y => δ y * f y) := by
    filter_upwards [(chartAt E p).open_source.mem_nhds hx,
      (chartAt E x).open_source.mem_nhds hxx] with y hy hy'
    exact anticanonicalComponent_change b p x y hy hy' (s y)
  have hcoord := anticanonicalGlobalConnection_component b
    (fun y => leviCivitaDeterminantForm g y y) s x X hs
  have hd := anticanonicalTransition_derivative hJ x p hxx hx X
  change mvfderiv Iᵣ δ x X = δ x *
    (leviCivitaDeterminantForm g x x X - leviCivitaDeterminantForm g p x X) at hd
  change anticanonicalComponent b p x (anticanonicalConnection g s x X) =
    mvfderiv Iᵣ k x X + leviCivitaDeterminantForm g p x X * k x
  rw [anticanonicalComponent_change b p x x hx hxx]
  change δ x * anticanonicalComponent b x x (anticanonicalConnection g s x X) = _
  change anticanonicalComponent b x x (anticanonicalConnection g s x X) =
    mvfderiv Iᵣ f x X + leviCivitaDeterminantForm g x x X * f x at hcoord
  rw [hcoord, mvfderiv_eventuallyEq hk, mvfderiv_complex_mul hδ hf, hd, hk.eq_of_nhds]
  ring

/-- The induced connection is smooth as a real-base connection on the complex line. -/
theorem anticanonicalConnection_smooth [T2Space M] {g : SmoothRiemannianMetric Iᵣ M}
    (hJ : IsComplexParallel g) :
    CovariantDerivative.ContMDiffCovariantDerivative (anticanonicalConnection g) ∞ :=
  (anticanonicalConnection_hasDeterminantCoefficients hJ).smooth

/-- In the induced anticanonical frame the connection form is scalar multiplication
by the complex trace of the tangent connection matrix. -/
theorem anticanonicalConnection_form {g : SmoothRiemannianMetric Iᵣ M}
    (hJ : IsComplexParallel g) (p : M) {x : M} (hx : x ∈ (chartAt E p).source)
    (X : TangentSpace Iᵣ x) (v : AnticanonicalModel E) :
    (anticanonicalConnection g).connectionForm (anticanonicalTrivialization E M p) x X v =
      leviCivitaDeterminantForm g p x X • v :=
  (anticanonicalConnection_hasDeterminantCoefficients hJ).form p hx X v

/-- Complex Leibniz rule on a real tangent direction. Complex coefficients may
be arbitrary real-differentiable functions. -/
theorem anticanonicalConnection_complex_leibniz {g : SmoothRiemannianMetric Iᵣ M}
    (hJ : IsComplexParallel g) {x : M} (X : TangentSpace Iᵣ x)
    {f : M → ℂ} (hf : MDifferentiableAt Iᵣ 𝓘(ℝ, ℂ) f x)
    {s : ∀ y, AnticanonicalBundle E M y}
    (hs : MDifferentiableAt Iᵣ ((𝓘(ℝ, E)).prod 𝓘(ℝ, AnticanonicalModel E))
      (fun y => (⟨y, s y⟩ : TotalSpace (AnticanonicalModel E) (AnticanonicalBundle E M))) x) :
    anticanonicalConnection g (fun y => f y • s y) x X =
      mvfderiv Iᵣ f x X • s x + f x • anticanonicalConnection g s x X := by
  let b := Module.finBasis ℂ E
  let k (y : M) := anticanonicalComponent b x y (s y)
  have hx := mem_chart_source E x
  have hk : MDifferentiableAt Iᵣ 𝓘(ℝ, ℂ) k x :=
    (anticanonicalSection_mdifferentiableAt_iff b x x hx s).mp hs
  have hprod := (anticanonicalSection_mdifferentiableAt_iff b x x hx
    (fun y => f y • s y)).mpr (hf.mul hk)
  have hD := anticanonicalConnection_hasDeterminantCoefficients hJ
  apply anticanonicalComponent_injective b x x hx
  change anticanonicalComponent b x x (anticanonicalConnection g (fun y => f y • s y) x X) =
    mvfderiv Iᵣ f x X * k x + f x * anticanonicalComponent b x x (anticanonicalConnection g s x X)
  rw [hD x x hx _ hprod X, hD x x hx s hs X]
  change mvfderiv Iᵣ (fun y => f y * k y) x X + _ * (f x * k x) =
    _ + f x * (mvfderiv Iᵣ k x X + _ * k x)
  rw [mvfderiv_complex_mul hf hk]
  ring

end RicciFlow.Geometry.Kahler
