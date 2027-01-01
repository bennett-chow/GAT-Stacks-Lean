/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.CotangentGauge
import RicciFlow.Analysis.Heat.Evolving.OneFormSolution
import DifferentialGeometry.Geometry.Connection.Laplacian.PullbackTensor
import DifferentialGeometry.Geometry.Connection.Laplacian.CovariantTensor

/-!
# One-form heat in the Uhlenbeck bundle

The tangent gauge U induces the fixed-bundle one-form alpha ∘ U. Its spatial
connection is the dual of U⁻¹ ∇ U. The rough Laplacian retains the evolving
Levi-Civita connection on the two base direction indices. The time derivative
of U cancels the Ricci potential in the original one-form equation.
-/

noncomputable section
open Bundle Set CovariantDerivative DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Bundle

namespace RicciFlow.Geometry.Flow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

local instance : FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)

local instance : VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)

local instance : TopologicalSpace (TotalSpace (E →L[ℝ] E)
    (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
    E (TangentSpace I) E (TangentSpace I)

/-- Evaluation of a moving one-form on the Ricci-flow tangent gauge cancels
the Ricci potential. No metric or connection is replaced by a formal symbol. -/
theorem oneForm_heat_gauge_time_derivative
    (g : ℝ → SmoothRiemannianMetric I M)
    (alpha : ℝ → Tensor0SField (I := I) (M := M) ∞ 1) {r : ℝ} {x : M}
    (U : ℝ → TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hU : ∀ v, HasDerivAt (fun q => U q v) (ricciSharp (g r) x (U r v)) r)
    (ha : ∀ v : TangentSpace I x, HasDerivAt
      (fun q => alpha q x (fun _ : Fin 1 => v))
      ((roughLap0SField (g r) (alpha r) x -
        covariantEndomorphismAction0S (alpha r x) (ricciSharp (g r) x))
          (fun _ : Fin 1 => v)) r)
    (v : TangentSpace I x) :
    HasDerivAt (fun q => alpha q x (fun _ : Fin 1 => U q v))
      (roughLap0SField (g r) (alpha r) x (fun _ : Fin 1 => U r v)) r := by
  have hd : HasDerivAt (fun q => cotangentToCLM (alpha q x))
      (cotangentToCLM (roughLap0SField (g r) (alpha r) x -
        covariantEndomorphismAction0S (alpha r x) (ricciSharp (g r) x))) r :=
    hasDerivAt_clm_apply.mpr ha
  have he := hd.clm_apply (hU v)
  change HasDerivAt _ _ r at he
  convert he using 1
  · rfl
  · change _ =
      (roughLap0SField (g r) (alpha r) x -
        covariantEndomorphismAction0S (alpha r x) (ricciSharp (g r) x))
          (fun _ : Fin 1 => U r v) +
        alpha r x (fun _ : Fin 1 => ricciSharp (g r) x (U r v))
    simp only [Tensor0SSpace.sub_apply,
      covariantEndomorphismAction0S_apply, Fin.sum_univ_one]
    have hu : Function.update (fun _ : Fin 1 => U r v) 0
        (ricciSharp (g r) x (U r v)) =
        fun _ : Fin 1 => ricciSharp (g r) x (U r v) := by
      funext i
      fin_cases i
      simp
    rw [hu]
    ring

/-- The connection on fixed-bundle covectors, dual to the tangent connection
U⁻¹ ∇ U. The corresponding cotangent identification is the inverse dual of U. -/
def oneFormGaugeConnection
    (g : SmoothRiemannianMetric I M)
    (U : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hU : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun x : M => (⟨x, (U x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))) :
    CovariantDerivative I (Tensor0SModel 1 ℝ E) (fun x : M => Tensor0SSpace 1 I x) :=
  multilinear (I := I) (F := E) (V := (TangentSpace I : M → Type _))
    (pullbackFiberwiseLinearEquiv (I := I) (F₁ := E) (F₂ := E)
      (V₁ := (TangentSpace I : M → Type _)) (V₂ := (TangentSpace I : M → Type _))
      (fun y => (U y).toLinearEquiv) hU.clm_bundle_map (LeviCivita g)) 1

/-- The spatial gauge transforms the actual rough Laplacian, with the original
base metric and its Levi-Civita correction in the bundle Hessian. -/
theorem oneForm_gauge_laplacian
    (g : SmoothRiemannianMetric I M)
    (U : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hU : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun x : M => (⟨x, (U x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))))
    (alpha : Tensor0SField (I := I) (M := M) ∞ 1) (x : M) :
    rawBundleConnLap g (oneFormGaugeConnection g U hU)
      (fun y => (alpha y).compContinuousLinearMap
        (fun _ : Fin 1 => (U y).toContinuousLinearMap)) x =
      (roughLap0SField g alpha x).compContinuousLinearMap
        (fun _ : Fin 1 => (U x).toContinuousLinearMap) := by
  exact (rawBundleConnLap_multilinear_pullbackFiberwiseLinearEquiv (I := I) (F₁ := E) (F₂ := E)
    (V₁ := (TangentSpace I : M → Type _)) (V₂ := (TangentSpace I : M → Type _)) U hU g
    (LeviCivita g) 1 (alpha.contMDiff.contMDiffAt.of_le (by simp))).trans
      (congrArg (fun T => T.compContinuousLinearMap
        (fun _ : Fin 1 => (U x).toContinuousLinearMap))
          (rawBundleConnLap_multilinear_eq_roughLap0SField g alpha x))

/-- Construct a terminally normalized, metric-preserving gauge in which every
classical one-form heat solution satisfies the connection heat equation.
The same gauge works for all initial data, and its transformed sections remain
jointly smooth at both endpoints. This does not assert existence for those data. -/
theorem exists_fixed_bundle_oneForm_heat_gauge
    {s t : ℝ} (hst : s ≤ t) (g : ℝ → SmoothRiemannianMetric I M)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Icc s t ×ˢ (univ : Set M)))
    (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
      HasDerivWithinAt (fun q => (g q).inner x v w)
        (-2 * ricciTensor (g r) x v w) (Icc s t) r) :
    ∃ (U : ℝ → ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
      (hU : ∀ r ∈ Icc s t, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
        (fun x : M => (⟨x, (U r x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))),
      (∀ x, U t x = ContinuousLinearEquiv.refl ℝ (TangentSpace I x)) ∧
      (∀ r ∈ Icc s t, ∀ x v w,
        (g r).inner x (U r x v) (U r x w) = (g t).inner x v w) ∧
      ∀ alpha : ℝ → Tensor0SField (I := I) (M := M) ∞ 1,
        IsOneFormHeatSolution g s t alpha →
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
          (fun p : ℝ × M => (⟨p.2, (alpha p.1 p.2).compContinuousLinearMap
            (fun _ : Fin 1 => (U p.1 p.2).toContinuousLinearMap)⟩ :
              TotalSpace (Tensor0SModel 1 ℝ E) (fun x => Tensor0SSpace 1 I x)))
          (Icc s t ×ˢ (univ : Set M)) ∧
        ∀ r (hr : r ∈ Ioo s t) (x : M) (v : TangentSpace I x),
          HasDerivAt (fun q => alpha q x (fun _ : Fin 1 => U q x v))
            ((rawBundleConnLap (g r)
              (oneFormGaugeConnection (g r) (U r) (hU r ⟨hr.1.le, hr.2.le⟩))
              (fun y => (alpha r y).compContinuousLinearMap
                (fun _ : Fin 1 => (U r y).toContinuousLinearMap)) x)
                  (fun _ : Fin 1 => v)) r := by
  obtain ⟨U, hinit, hsmooth, _, hode, hiso, _, _⟩ :=
    exists_uhlenbeck_gauge_with_cotangent_equation ordConnected_Icc ⟨hst, le_rfl⟩ g hg hflow
  have hU (r : ℝ) (hr : r ∈ Icc s t) :
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
        (fun x : M => (⟨x, (U r x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))) := by
    rw [← contMDiffOn_univ]
    exact (hsmooth.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y _ => ⟨hr, mem_univ y⟩)).of_le (by simp)
  refine ⟨U, hU, hinit, hiso, ?_⟩
  intro alpha ha
  refine ⟨ha.smooth.multilinear_bundle_comp (fun _ => hsmooth), ?_⟩
  intro r hr x v
  rw [oneForm_gauge_laplacian]
  exact oneForm_heat_gauge_time_derivative g alpha (fun q => U q x)
    (fun w => (hode x w r ⟨hr.1.le, hr.2.le⟩).hasDerivAt (Icc_mem_nhds hr.1 hr.2))
    (ha.equation r hr x) v

end RicciFlow.Geometry.Flow
