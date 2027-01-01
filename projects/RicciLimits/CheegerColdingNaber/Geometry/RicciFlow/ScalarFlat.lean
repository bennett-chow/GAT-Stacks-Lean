/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.IntrinsicDerivation
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.CurvatureContinuity

/-!
# A scalar-flat Ricci flow is Ricci flat

We use a family of actual smooth metrics satisfying the Ricci-flow equation and
its regularity conditions. Scalar evolution is derived from that equation by the
pinned dependency; it is not assumed as a separate evolution package. Local
vanishing in time gives zero Ricci tensor at regular times. Continuity extends
this conclusion to the closure of an open time set contained in the flow domain.

Source: Chow–Knopf, *The Ricci Flow: An Introduction*,
`GSM77/tex/chapters/chapter2.tex`, equation `RF scalar evolution` and its derivation.
-/

open Filter Set DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : RealTimeInterval}

/-- Scalar curvature identically zero near a regular time forces the actual Ricci
curvature to vanish there. Vanishing at a single time is not the hypothesis. -/
theorem SolutionOn.ricci_eq_zero_of_eventually_scalar_eq_zero
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t : ℝ} (ht : t ∈ D.regular)
    (hzero : ∀ᶠ s in 𝓝 t, ∀ x, S.scalar s x = 0) (x : M) :
    S.ricci t x = 0 := by
  have hevol := scalarEvolution_of_isSolution S hS (flowG S)
    (fun _ => rfl) (fun _ => rfl) ⟨t, ht⟩ x
  have hd := hevol.hasDerivAt (D.regular_mem_nhds ht)
  have hfun : S.scalar t = fun _ => 0 := funext hzero.self_of_nhds
  change HasDerivAt (fun s => S.scalar s x)
    (laplacianAt (flowG S) t (S.scalar t) x +
      2 * normSq0S (S.family.metric t) x 2 (S.ricci t x)) t at hd
  rw [hfun, laplacianAt, laplacian_const, zero_add] at hd
  have hconst : HasDerivAt (fun s => S.scalar s x) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (hzero.mono fun _ hs => hs x)
  have hnorm := hd.unique hconst
  exact (normSq0S_eq_zero_iff _ _ _ _).mp (by linarith)

/-- Vanishing scalar curvature on an open set of regular times forces zero Ricci
curvature on its closure, provided the closure remains in the flow domain. -/
theorem SolutionOn.ricci_eq_zero_on_closure_of_scalar_eq_zero
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {J : Set ℝ} (hJ : IsOpen J) (hreg : J ⊆ D.regular)
    (hclosure : closure J ⊆ D.carrier) (hzero : ∀ t ∈ J, ∀ x, S.scalar t x = 0)
    {t : ℝ} (ht : t ∈ closure J) (x : M) : S.ricci t x = 0 := by
  have hRic (s : ℝ) (hs : s ∈ J) : S.ricci s x = 0 :=
    S.ricci_eq_zero_of_eventually_scalar_eq_zero hS (hreg hs)
      (Filter.eventually_of_mem (hJ.mem_nhds hs) fun u hu => hzero u hu) x
  ext v
  have hv : v = vec2 (v 0) (v 1) := by
    ext i
    fin_cases i <;> simp [vec2]
  have heq : EqOn (fun s => S.ricciAt s x (vec2 (v 0) (v 1))) (fun _ => 0) J := by
    intro s hs
    have hh := congrArg (fun A => A (vec2 (v 0) (v 1))) (hRic s hs)
    exact hh
  have hc := heq.of_subset_closure
    ((hS.continuousOn_ricciAt x (v 0) (v 1)).mono hclosure)
    continuousOn_const subset_closure (Subset.refl _)
  rw [hv]
  exact hc ht

end DifferentialGeometry.PDE.RicciFlow
