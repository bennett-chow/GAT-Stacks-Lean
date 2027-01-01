/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalCanonicalKernel
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CanonicalTransitionDensity
import RicciFlow.Analysis.Heat.Evolving.CompleteLeadingGaussian
import RicciFlow.Analysis.Heat.Evolving.IntervalKernel
import RicciFlow.Analysis.Heat.Evolving.KernelRestriction

/-! # The true canonical heat kernel has the Euclidean leading term at every steady pole

Closed cores supply local comparison and the terminal compact-test law. Unit mass on the
inner negative slab follows from the original probability presentation. All curvature
and geometry bounds used by the parametrix are local around the pole.
-/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Exponential DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Parabolic
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Topology Manifold ContDiff ENNReal
universe u
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
  (H : SmoothCylindricalModel g f) [ConnectedSpace M]
local notation "G" => canonicalMetricFamily g (-f) 0 H.complete H.steady
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On any negative slab, one canonical volume-controlled kernel realizes both the
actual physical transition rows and their uniform Euclidean blow-up on all bounded
terminal tangent balls. Only the physical source hypotheses enter. -/
theorem exists_canonical_leading_gaussian {F : MetricFlow.{u} (Iio (0 : ℝ))}
    (e : SliceCoordinates M F)
    (he : IsGeometricPresentation e (fun _ => riemannianEDistOf g) (ContMDiff I₄ 𝓘(ℝ) ∞)
      (fun _ u x => laplacian (LeviCivita g) g u x +
        g.inner x (gradFun g f x) (gradientFun g u x)))
    {a b : ℝ} (hab : a < b) (hb : b < 0) :
    ∃ K : KernelFunction M, VolumeControlledKernel G (a-1) (b+1) K ∧
      ∀ T ∈ Ioc a b, ∀ p : M, ∀ R > (0 : ℝ), TendstoUniformlyOn
        (fun τ (v : TangentSpace I₄ p) =>
          normalizedTerminalDensity (Module.finrank ℝ (Euc 4)) K p T τ
          (expMap (G T) p (Real.sqrt τ • v)))
        (fun v => Real.exp (-(G T).inner p v v / 4))
        (𝓝[Ioc (0 : ℝ) (T-a)] 0) {v | (G T).inner p v v ≤ R^2} := by
  obtain ⟨p₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨C,hC,henergy⟩ := H.exists_positive_hamiltonEnergy
  let A := a-1
  let B := b+1
  have hAa : A < a := sub_lt_self _ zero_lt_one
  have hbB : b < B := lt_add_one b
  have hAB := hAa.trans (hab.trans hbB)
  let n := Module.finrank ℝ (Euc 4)
  let E := EuclideanSpace ℝ (Fin n)
  let L : (Fin n → ℝ) ≃L[ℝ] E := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm
  let J := 𝓘(ℝ, Fin n → ℝ).transContinuousLinearEquiv L
  let : J.Boundaryless := RicciFlow.Geometry.Metric.boundaryless_modelChange L
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Euc 4) M
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (Euc 4) M
  obtain ⟨W,_,hW,hw⟩ := RicciFlow.Topology.Manifold.exists_connected_compact_core_exhaustion p₀
  have hrate {c d : ℝ} (hcd : c < d) (t : ℝ) (ht : t ∈ Icc c d) (x : M) :
      |volumeRateWithin G c d t x| ≤ C := by
    rw [H.canonical_volumeRate hcd ht x,abs_neg,abs_of_nonneg (H.scalar_nonneg _)]
    rw [← henergy (canonicalFlowMap g (-f) 0 H.complete H.steady t x)]
    exact le_add_of_nonneg_right (metric_inner_self_nonneg g _ _)
  let core (c d : ℝ) (hcd : c < d) (i : ℕ) : ClosedKernelCore.{u} J G c d (W i) C :=
    Classical.choice (exists_closed_kernel_core_of_volumeRateBound p₀ (hW i).1
      (hW i).2.1.isPreconnected (hW i).2.2 (by simp) hcd G H.locallySmoothOn_steady_canonical
      hC.le (hrate hcd))
  obtain ⟨_,_,_,_,K,_,_,_,_,hn,_,hm,_,hs,heq,_,hweak,_,hdata⟩ :=
    exists_covered_kernel_limit_with_compact_data (by simp) hAB
      (H.locallySmoothOn_steady_canonical.mono (subset_univ _)) hC.le W (core A B hAB) hw
  let hK : VolumeControlledKernel G A B K :=
    ⟨hn,hs,hm,fun q hq => (heq q hq).1,fun q hq => (heq q hq).2,hdata⟩
  refine ⟨K,hK,?_⟩
  have hsub := kernelDomain_mono (M := M) hAa.le hbB.le
  have hsm : KernelSmoothOn (I := I₄) K a b := by
    let U := {q : (ℝ × M) × (ℝ × M) | A < q.2.1 ∧ q.2.1 < q.1.1 ∧ q.1.1 < B}
    have hU : IsOpen U := (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
      ((isOpen_lt (continuous_fst.comp continuous_snd) (continuous_fst.comp continuous_fst)).inter
        (isOpen_lt (continuous_fst.comp continuous_fst) continuous_const))
    intro q hq
    exact ⟨U,hU.mem_nhds ⟨hAa.trans_le hq.1,hq.2.1,hq.2.2.trans_lt hbB⟩,
      kernelUncurry K,hs.mono (fun _ h => ⟨h.1.le,h.2.1,h.2.2.le⟩),fun _ _ => rfl⟩
  have hcomp (r : ℝ) : RiemannianMetricComplete (G r) := by
    rw [steady_canonical_metric_pullback]
    exact RiemannianMetricComplete.pullbackCross _ _ H.complete
  have hloc := metricFamilyLocallySmoothOn_of_locallySmoothOn
    H.locallySmoothOn_steady_canonical (subset_univ (Icc a b))
  apply (complete_leading_gaussian_of_closed_cores (J := J) hab hloc (fun t _ => hcomp t)
    W (core a b hab) hw hsm ?_ ?_ ?_).1
  · intro q hq
    have hq' := hsub hq
    have hr : volumeRateWithin G a b q.2.1 q.2.2 = volumeRateWithin G A B q.2.1 q.2.2 := by
      rw [H.canonical_volumeRate hab ⟨hq.1,hq.2.1.le.trans hq.2.2⟩,
        H.canonical_volumeRate hAB ⟨hq'.1,hq'.2.1.le.trans hq'.2.2⟩]
    rw [hr]
    exact (hK.adjoint q hq').mono (Icc_subset_Icc_left hAa.le)
  · intro r t har hrt htb x
    have ht : t < 0 := htb.trans_lt hb
    have h' := hK.earlierMass r t (hAa.le.trans har) hrt (htb.trans hbB.le) x
    have hp (z : M) : 0 ≤ K x t z r := hK.nonneg ((t,x),(r,z))
      ⟨hAa.le.trans har,hrt,htb.trans hbB.le⟩
    refine ⟨h'.1,hp,?_⟩
    have hm' := map_transition_eq_canonical_density g f H.complete H.steady e he hK
      ⟨t,ht⟩ ⟨r,hrt⟩ (hAa.le.trans har) (htb.trans_lt hbB) x
    have hmass := congrArg (fun m : Measure M => m univ) hm'
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal h'.1 (Eventually.of_forall hp)] at hmass
    simpa only [ENNReal.toReal_one,ENNReal.toReal_ofReal (integral_nonneg hp)] using
      (congrArg ENNReal.toReal hmass.symm)
  · intro t ht htb x φ hφ hc
    have hh := ((hweak φ hφ hc).2.2 t (hAa.trans ht) (htb.trans hbB.le)).tendsto_at x
    exact hh.mono_left (nhdsWithin_mono _ (Ico_subset_Ico_left hAa.le))

end BryantBlueprint.SmoothCylindricalModel
