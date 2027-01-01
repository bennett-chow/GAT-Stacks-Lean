/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.CotangentGauge
import RicciFlow.Geometry.Metric.CovectorTransport

/-! The terminally normalized Uhlenbeck gauge as actual tangent and
cotangent equivalences. Its metric preservation and differential equation
are consequences of the constructed bundle ODE solution. -/

noncomputable section
open Bundle Set DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry.Metric
open scoped Manifold ContDiff Bundle

namespace RicciFlow.Geometry.Flow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

variable (g : ℝ → SmoothRiemannianMetric I M) {s t : ℝ} (hst : s ≤ t)
  (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
    (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ :
      TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
    (Icc s t ×ˢ (univ : Set M)))
  (hflow : ∀ r ∈ Icc s t, ∀ x (v w : TangentSpace I x),
    HasDerivWithinAt (fun a => (g a).inner x v w)
      (-2 * ricciTensor (g r) x v w) (Icc s t) r)

/-- A tangent gauge constructed from the Ricci-flow bundle ODE, normalized
at t. No interpretation is asserted outside the specified time slab. -/
def ricciFlowTangentGauge : ℝ → ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x :=
  (exists_uhlenbeck_gauge_with_cotangent_equation ordConnected_Icc
    ⟨hst, le_rfl⟩ g hg hflow).choose

/-- The constructed tangent gauge is the identity at the terminal time. -/
theorem ricciFlowTangentGauge_terminal (x : M) :
    ricciFlowTangentGauge g hst hg hflow t x =
      ContinuousLinearEquiv.refl ℝ (TangentSpace I x) :=
  (exists_uhlenbeck_gauge_with_cotangent_equation ordConnected_Icc
    ⟨hst, le_rfl⟩ g hg hflow).choose_spec.1 x

/-- The actual tangent gauge is jointly smooth, including the slab endpoints. -/
theorem ricciFlowTangentGauge_contMDiffOn :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : ℝ × M => (⟨p.2,
        (ricciFlowTangentGauge g hst hg hflow p.1 p.2).toContinuousLinearMap⟩ :
          TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))
      (Icc s t ×ˢ (univ : Set M)) :=
  (exists_uhlenbeck_gauge_with_cotangent_equation ordConnected_Icc
    ⟨hst, le_rfl⟩ g hg hflow).choose_spec.2.1

/-- The inverse tangent gauge is jointly smooth on the same closed slab. -/
theorem ricciFlowTangentGauge_symm_contMDiffOn :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : ℝ × M => (⟨p.2,
        (ricciFlowTangentGauge g hst hg hflow p.1 p.2).symm.toContinuousLinearMap⟩ :
          TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))
      (Icc s t ×ˢ (univ : Set M)) :=
  (exists_uhlenbeck_gauge_with_cotangent_equation ordConnected_Icc
    ⟨hst, le_rfl⟩ g hg hflow).choose_spec.2.2.1

/-- Every time slice of the constructed tangent gauge is spatially smooth. -/
theorem ricciFlowTangentGauge_slice_contMDiff (r : ℝ) (hr : r ∈ Icc s t) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M => (⟨x,
        (ricciFlowTangentGauge g hst hg hflow r x).toContinuousLinearMap⟩ :
          TotalSpace (E →L[ℝ] E) (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))) := by
  rw [← contMDiffOn_univ]
  exact (ricciFlowTangentGauge_contMDiffOn g hst hg hflow).comp
    (contMDiffOn_const.prodMk contMDiffOn_id) (fun x _ => ⟨hr, mem_univ x⟩)

/-- The actual tangent ODE, with one-sided derivatives at slab endpoints. -/
theorem ricciFlowTangentGauge_equation (r : ℝ) (hr : r ∈ Icc s t) (x : M)
    (v : TangentSpace I x) :
    HasDerivWithinAt (fun q => ricciFlowTangentGauge g hst hg hflow q x v)
      (ricciSharp (g r) x (ricciFlowTangentGauge g hst hg hflow r x v)) (Icc s t) r :=
  (exists_uhlenbeck_gauge_with_cotangent_equation ordConnected_Icc
    ⟨hst, le_rfl⟩ g hg hflow).choose_spec.2.2.2.1 x v r hr

/-- The tangent gauge carries the terminal metric to the evolving metric. -/
theorem ricciFlowTangentGauge_isometry (r : ℝ) (hr : r ∈ Icc s t) (x : M)
    (v w : TangentSpace I x) :
    (g r).inner x (ricciFlowTangentGauge g hst hg hflow r x v)
      (ricciFlowTangentGauge g hst hg hflow r x w) = (g t).inner x v w :=
  (exists_uhlenbeck_gauge_with_cotangent_equation ordConnected_Icc
    ⟨hst, le_rfl⟩ g hg hflow).choose_spec.2.2.2.2.1 r hr x v w

/-- The cotangent gauge from the terminal metric to the time-r metric
is the inverse dual of the constructed tangent gauge. -/
def ricciFlowCovectorGauge (r : ℝ) (x : M) :
    Tensor0SSpace 1 I x ≃L[ℝ] Tensor0SSpace 1 I x :=
  covectorPullback (ricciFlowTangentGauge g hst hg hflow r x).symm

/-- The direction of the covector gauge is fixed by its evaluated action. -/
theorem ricciFlowCovectorGauge_apply (r : ℝ) (x : M)
    (a : Tensor0SSpace 1 I x) (v : TangentSpace I x) :
    ricciFlowCovectorGauge g hst hg hflow r x a (fun _ => v) =
      a (fun _ => (ricciFlowTangentGauge g hst hg hflow r x).symm v) := rfl

/-- Transport to the fixed bundle evaluates a covector on the tangent gauge. -/
theorem ricciFlowCovectorGauge_symm_apply (r : ℝ) (x : M)
    (a : Tensor0SSpace 1 I x) (v : TangentSpace I x) :
    (ricciFlowCovectorGauge g hst hg hflow r x).symm a (fun _ => v) =
      a (fun _ => ricciFlowTangentGauge g hst hg hflow r x v) := rfl

/-- At the terminal time the actual cotangent identification is the identity. -/
theorem ricciFlowCovectorGauge_terminal (x : M) :
    ricciFlowCovectorGauge g hst hg hflow t x =
      ContinuousLinearEquiv.refl ℝ (Tensor0SSpace 1 I x) := by
  unfold ricciFlowCovectorGauge
  rw [ricciFlowTangentGauge_terminal]
  exact covectorPullback_refl x

/-- The constructed cotangent identification preserves the geometric
fiber metric, from the fixed terminal metric to g(r). -/
theorem ricciFlowCovectorGauge_isometry (r : ℝ) (hr : r ∈ Icc s t) (x : M)
    (a b : Tensor0SSpace 1 I x) :
    inner0S (g r) x 1 (ricciFlowCovectorGauge g hst hg hflow r x a)
      (ricciFlowCovectorGauge g hst hg hflow r x b) = inner0S (g t) x 1 a b := by
  apply inner0S_covectorPullback
  intro v w
  have h := ricciFlowTangentGauge_isometry g hst hg hflow r hr x
    ((ricciFlowTangentGauge g hst hg hflow r x).symm v)
    ((ricciFlowTangentGauge g hst hg hflow r x).symm w)
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h.symm

/-- The inverse identification preserves the metrics in the reverse direction. -/
theorem ricciFlowCovectorGauge_symm_isometry (r : ℝ) (hr : r ∈ Icc s t) (x : M)
    (a b : Tensor0SSpace 1 I x) :
    inner0S (g t) x 1 ((ricciFlowCovectorGauge g hst hg hflow r x).symm a)
      ((ricciFlowCovectorGauge g hst hg hflow r x).symm b) = inner0S (g r) x 1 a b := by
  have h := ricciFlowCovectorGauge_isometry g hst hg hflow r hr x
    ((ricciFlowCovectorGauge g hst hg hflow r x).symm a)
    ((ricciFlowCovectorGauge g hst hg hflow r x).symm b)
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using h.symm

/-- The constructed inverse-dual gauge satisfies the negative Ricci
covector equation, including one-sided endpoint derivatives. -/
theorem ricciFlowCovectorGauge_equation (r : ℝ) (hr : r ∈ Icc s t) (x : M)
    (a : Tensor0SSpace 1 I x) (v : TangentSpace I x) :
    HasDerivWithinAt (fun q => ricciFlowCovectorGauge g hst hg hflow q x a (fun _ => v))
      (-(ricciFlowCovectorGauge g hst hg hflow r x a)
        (fun _ => ricciSharp (g r) x v)) (Icc s t) r :=
  (exists_uhlenbeck_gauge_with_cotangent_equation ordConnected_Icc
    ⟨hst, le_rfl⟩ g hg hflow).choose_spec.2.2.2.2.2.1 r hr x (cotangentToCLM a) v

end RicciFlow.Geometry.Flow
