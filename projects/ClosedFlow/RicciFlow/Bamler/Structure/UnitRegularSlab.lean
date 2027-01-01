/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SplitStaticCounterexamples
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel
import RicciFlow.Geometry.Flow.RicciFlow.SolutionInterval
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution

/-! # Native entropy regularity on actual interior source slabs

The supplied kernel is compared with the canonical kernel only on their
common entropy row. The conclusion uses the original metric and evaluates
curvature only at times explicitly contained in the chosen regular slab.
No lower bound for the original full curvature radius is asserted here.
-/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The entropy time at unit scale lies strictly inside the actual carrier
and hence in its regular set on every almost-static source row. -/
theorem ClosedUnitRicciSource.entropy_time_mem_regular
    {X : ClosedUnitRicciSource.{u} E} {η : ℝ} (hstatic : X.almostStatic η) :
    X.time - 1 ∈ X.domain.regular := by
  have hi : 1 < η⁻¹ := (one_lt_inv₀ hstatic.epsilon_pos).mpr hstatic.epsilon_lt_one
  have hstart : splittingStart X.time η 1 < X.time - 1 := by
    simp only [splittingStart, one_pow, mul_one]
    linarith only [hi]
  apply X.regular
  have hsub : Ioo (splittingStart X.time η 1) X.time ⊆ interior X.domain.carrier :=
    (isOpen_Ioo.subset_interior_iff).mpr (Ioo_subset_Icc_self.trans hstatic.time_domain)
  exact hsub ⟨hstart, by linarith⟩

set_option maxHeartbeats 2000000 in
-- The canonical slab kernel and packed source manifold need extra elaboration.
/-- Bamler I gives actual strict-cylinder curvature bounds on every compact
regular slab of a literal source, retaining its supplied original kernel.
The scale and both endpoints are arbitrary. This is the interior estimate
needed before taking limits of pole times and of evaluated source times. -/
theorem exists_entropy_regularity_on_original_regular_slabs
    (hdim : Module.finrank ℝ E = 4) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ X : ClosedUnitRicciSource.{u} E,
      ∀ l u τ r : ℝ, 0 < r → Icc l u ⊆ X.domain.regular →
      l ≤ τ - r ^ 2 → τ ≤ u → τ ≤ X.time → X.kernelStart ≤ τ - r ^ 2 →
      -ε ≤ pointedNashEntropy X.data.S.base.metric X.kernel
        (τ - r ^ 2) τ X.data.basepoint →
      ∀ ρ ∈ Ioo 0 (ε * r), ∀ s ∈ Icc l u,
        s ∈ Icc (τ - ρ ^ 2) (τ + ρ ^ 2) →
        ∀ y ∈ riemannianBallOf (X.data.S.base.metric τ) X.data.basepoint ρ,
          Real.sqrt (Tensor0SBundle.normSq0S (X.data.S.base.metric s) y 4
            (metricRm04At (X.data.S.base.metric s) y)) ≤ (ρ⁻¹) ^ 2 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨ε, hε, hregularity⟩ :=
    RicciFlow.Bamler.Regularity.exists_entropy_regularity_scale.{u, uE, uE}
      (I := 𝓘(ℝ, E))
  refine ⟨ε, hε, ?_⟩
  intro X l u τ r hr hreg hl ht hτ ha hN ρ hρ s hs htime y hy
  have hlu : l < u := lt_of_le_of_lt hl ((sub_lt_self _ (sq_pos_of_pos hr)).trans_le ht)
  let D := RealTimeInterval.closed l u hlu.le
  let S : SolutionOn (I := 𝓘(ℝ, E)) (M := X.data.M) D := ⟨X.data.S.base⟩
  have hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier :=
    X.data.isSolution.isRicciFlowOn_Icc
      (X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg)
      (hreg.trans X.domain.regular_subset) (Ioo_subset_Icc_self.trans hreg)
  have hS : IsSolutionOn S :=
    hflow.isSolutionOn_of_ordConnected ordConnected_Icc hlu subset_rfl
  let F : PointedFlowData.{u, uE, uE} 𝓘(ℝ, E) D :=
    { M := X.data.M
      basepoint := X.data.basepoint
      S := S
      isSolution := hS }
  let K : KernelFunction X.data.M := intervalHeatKernel S.base.metric ordConnected_Icc
    hflow.metric_local_extension
  have hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K :=
    isEvolvingHeatKernelOn_intervalHeatKernel S.base.metric ordConnected_Icc
      hflow.metric_local_extension
  have hwindow : Icc (τ - r ^ 2) τ ⊆ D.carrier := Icc_subset_Icc hl ht
  have hKrow := hK _ _ (sub_lt_self _ (sq_pos_of_pos hr)) hwindow
  have heq (z : X.data.M) : X.kernel X.data.basepoint τ z (τ - r ^ 2) =
      K X.data.basepoint τ z (τ - r ^ 2) :=
    X.isKernel.eqOn_overlap hKrow
      (x := ((τ, X.data.basepoint), (τ - r ^ 2, z)))
      ⟨max_le ha le_rfl, sub_lt_self _ (sq_pos_of_pos hr), le_min hτ le_rfl⟩
  have hN' : -ε ≤ pointedNashEntropy S.base.metric K
      (τ - r ^ 2) τ X.data.basepoint := by
    rw [← pointedNashEntropy_eq_of_kernel_row_eq X.data.S.base.metric heq]
    exact hN
  have hDreg : interior D.carrier ⊆ D.regular := by
    simp only [D, RealTimeInterval.closed, interior_Icc, subset_refl]
  have hbound := hregularity D F ordConnected_Icc hDreg hflow K hK
    τ r hr hwindow X.data.basepoint hN'
  exact RicciFlow.Bamler.Regularity.riemann_norm_le_of_curvatureRadius_lower_bound S
    (mul_pos hε hr) hbound hρ hs htime hy

end RicciFlow.Bamler.Structure
